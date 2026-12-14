//
// thread_pool.h
//
// Simple global thread pool for CPU-bound parallelism.
// - C++20
// - Header-only
// - Supports enqueue() returning std::future
// - Supports parallel_for() helper
//

#ifndef METEOR_CPP_THREAD_POOL_H
#define METEOR_CPP_THREAD_POOL_H

#include <atomic>
#include <condition_variable>
#include <cstddef>
#include <exception>
#include <future>
#include <mutex>
#include <queue>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>
#include <functional>
#include <algorithm>
#include <memory>

namespace meteor {

class ThreadPool {
public:
    using Task = std::function<void()>;

    explicit ThreadPool(std::size_t threads = std::thread::hardware_concurrency()) {
        if (threads == 0) threads = 1;
        start_(threads);
    }

    ~ThreadPool() {
        shutdown();
    }

    ThreadPool(const ThreadPool&) = delete;
    ThreadPool& operator=(const ThreadPool&) = delete;

    std::size_t threadCount() const noexcept { return workers_.size(); }

    // Submit a task and get its future.
    template <class F, class... Args>
    auto enqueue(F&& f, Args&&... args)
        -> std::future<std::invoke_result_t<F, Args...>> {
        using R = std::invoke_result_t<F, Args...>;

        auto bound = std::bind(std::forward<F>(f), std::forward<Args>(args)...);
        auto task = std::make_shared<std::packaged_task<R()>>(std::move(bound));
        std::future<R> fut = task->get_future();

        {
            std::lock_guard<std::mutex> lk(mu_);
            if (stopping_.load(std::memory_order_acquire)) {
                throw std::runtime_error("ThreadPool is stopping");
            }
            tasks_.push([task]() { (*task)(); });
        }
        cv_.notify_one();
        return fut;
    }

    // Fire-and-forget submission.
    void enqueue(Task t) {
        {
            std::lock_guard<std::mutex> lk(mu_);
            if (stopping_.load(std::memory_order_acquire)) {
                throw std::runtime_error("ThreadPool is stopping");
            }
            tasks_.push(std::move(t));
        }
        cv_.notify_one();
    }

    // Wait until the queue is empty and all current tasks finished.
    void wait_idle() {
        std::unique_lock<std::mutex> lk(mu_);
        idleCv_.wait(lk, [&] {
            return tasks_.empty() && activeTasks_ == 0;
        });
    }

    // Stop accepting new work; finish queued work; join all threads.
    void shutdown() {
        bool expected = false;
        if (!shutdownOnce_.compare_exchange_strong(expected, true)) return;

        {
            std::lock_guard<std::mutex> lk(mu_);
            stopping_.store(true, std::memory_order_release);
        }
        cv_.notify_all();

        for (auto& w : workers_) {
            if (w.joinable()) w.join();
        }
        workers_.clear();

        // Drain tasks if any (should be empty).
        {
            std::lock_guard<std::mutex> lk(mu_);
            std::queue<Task> empty;
            tasks_.swap(empty);
        }
    }

private:
    void start_(std::size_t threads) {
        workers_.reserve(threads);
        for (std::size_t i = 0; i < threads; ++i) {
            workers_.emplace_back([this] {
                for (;;) {
                    Task task;
                    {
                        std::unique_lock<std::mutex> lk(mu_);
                        cv_.wait(lk, [&] {
                            return stopping_.load(std::memory_order_acquire) || !tasks_.empty();
                        });

                        if (stopping_.load(std::memory_order_acquire) && tasks_.empty()) {
                            return;
                        }

                        task = std::move(tasks_.front());
                        tasks_.pop();
                        ++activeTasks_;
                    }

                    try {
                        task();
                    } catch (...) {
                        // Swallow exceptions for fire-and-forget tasks.
                        // enqueue() with future will propagate through packaged_task.
                    }

                    {
                        std::lock_guard<std::mutex> lk(mu_);
                        --activeTasks_;
                        if (tasks_.empty() && activeTasks_ == 0) {
                            idleCv_.notify_all();
                        }
                    }
                }
            });
        }
    }

private:
    mutable std::mutex mu_;
    std::condition_variable cv_;
    std::condition_variable idleCv_;

    std::queue<Task> tasks_;
    std::vector<std::thread> workers_;

    std::atomic<bool> stopping_{false};
    std::atomic<bool> shutdownOnce_{false};

    std::size_t activeTasks_{0};
};

// Global singleton pool.
//
// Usage:
//   meteor::init_global_thread_pool(8);
//   auto& pool = meteor::global_thread_pool();
//   auto fut = pool.enqueue([&]{ ... });
//   fut.get();
inline std::unique_ptr<ThreadPool>& global_thread_pool_storage() {
    static std::unique_ptr<ThreadPool> pool;
    return pool;
}

inline std::mutex& global_thread_pool_mutex() {
    static std::mutex mu;
    return mu;
}

inline ThreadPool& global_thread_pool() {
    std::lock_guard<std::mutex> lk(global_thread_pool_mutex());
    auto& pool = global_thread_pool_storage();
    if (!pool) {
        pool = std::make_unique<ThreadPool>();
    }
    return *pool;
}

// Initialize the global pool once with a specific thread count.
inline void init_global_thread_pool(std::size_t threads) {
    std::lock_guard<std::mutex> lk(global_thread_pool_mutex());
    auto& pool = global_thread_pool_storage();
    if (!pool) {
        pool = std::make_unique<ThreadPool>(threads);
    }
}

// Helper: parallel_for [begin, end)
// Splits into chunks and schedules on global_thread_pool.
//
// Example:
//   meteor::parallel_for(0, n, [&](std::size_t i){ ... });
template <class Index, class F>
inline void parallel_for(Index begin, Index end, F&& fn, std::size_t grainsize = 0) {
    if (end <= begin) return;

    auto& pool = global_thread_pool();
    const std::size_t n = static_cast<std::size_t>(end - begin);

    if (grainsize == 0) {
        const std::size_t tc = pool.threadCount();
        grainsize = (tc == 0) ? n : std::max<std::size_t>(1, n / (tc * 4));
    }

    if (n <= grainsize) {
        for (Index i = begin; i < end; ++i) fn(i);
        return;
    }

    std::vector<std::future<void>> futs;
    for (Index chunkStart = begin; chunkStart < end; ) {
        Index chunkEnd = chunkStart + static_cast<Index>(grainsize);
        if (chunkEnd > end) chunkEnd = end;

        futs.emplace_back(pool.enqueue([chunkStart, chunkEnd, &fn] {
            for (Index i = chunkStart; i < chunkEnd; ++i) fn(i);
        }));

        chunkStart = chunkEnd;
    }

    for (auto& f : futs) f.get();
}

} // namespace meteor

#endif // METEOR_CPP_THREAD_POOL_H