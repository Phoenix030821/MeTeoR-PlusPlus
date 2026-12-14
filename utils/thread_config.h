#ifndef METEOR_CPP_THREAD_CONFIG_H
#define METEOR_CPP_THREAD_CONFIG_H

#include <atomic>
#include <cstddef>

namespace meteor {
inline std::atomic<std::size_t> configured_thread_count{1};

inline void set_configured_thread_count(std::size_t thread_count) {
    if (thread_count == 0) {
        thread_count = 1;
    }
    configured_thread_count.store(thread_count, std::memory_order_release);
}

inline std::size_t get_configured_thread_count() {
    return configured_thread_count.load(std::memory_order_acquire);
}
} // namespace meteor

#endif // METEOR_CPP_THREAD_CONFIG_H

