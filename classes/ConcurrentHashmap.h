//
// Created by Alex on 2026/1/22.
//

#ifndef METEOR_CPP_CONCURRENTHASHMAP_H
#define METEOR_CPP_CONCURRENTHASHMAP_H

#include <atomic>
#include <cassert>
#include <cstddef>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <thread>
#include <utility>
#include <vector>
#include <stdexcept>
#include <tuple>
#include <type_traits>
#include <cstdint>    // + for std::uint8_t
#include <iterator>   // + for std::forward_iterator_tag

namespace meteor {
    // Append-only concurrent hash map (no update, no erase).
    //
    // 这是一个“只添加、不修改、不删除”的并发 HashMap：
    // - 冲突解决：开散列表(open addressing) + 线性探测(linear probing)。
    // - 每个 bucket 有一个 atomic<bool> occupied 标志位，插入时用 CAS 抢占。
    // - 扩容时使用全局互斥锁；扩容期间禁止写入(插入会等待/重试)，但允许读取旧表。
    //
    // 对外接口语义：
    // - insert(k, v)：若 k 不存在则插入并返回 true；若已存在则返回 false，且绝不覆盖旧值。
    // - find(k)：查找并返回 value 的副本（std::optional<T>），不存在返回 nullopt。
    // - size()/capacity()：当前元素个数/当前表容量。
    //
    // 并发/内存序说明（关键点）：
    // - 写线程在 bucket 上 CAS 把 occupied 从 false 改为 true 来“占位”。
    // - 读线程通过 occupied.load(acquire) 观察是否占用。
    // - bucket 的 key/value 写入后用 release fence 确保读线程不会读到未初始化数据。
    //
    // 注意：
    // - 为了实现“扩容时允许读旧表”，本实现会把旧表保存在 oldTables_ 链中。
    // - Key/T 目前要求可默认构造（bucket 内联存放 key/value）。
    // - 本实现不支持 erase / update。
    //
    // Notes:
    // - This implementation keeps old tables alive during resize so readers can still find keys.
    // - Keys/Values are stored inline and require default construction.
    template<class Key,
        class T,
        class Hash = std::hash<Key>,
        class KeyEqual = std::equal_to<Key> >
    class ConcurrentHashMap {
    private:
        // Bucket：单个槽位。
        // 状态机：
        // - Empty(0)：空槽。
        // - Constructing(1)：某个线程已抢占槽位，正在写入 key/value（对读者不可见）。
        // - Full(2)：key/value 已写入并发布，读者可以安全读取。
        // 这样可以避免“occupied 先变 true、key/value 还没写完就被读到”的数据竞争。
        enum class BucketState : std::uint8_t { Empty = 0, Constructing = 1, Full = 2 };

        struct Bucket {
            std::atomic<std::uint8_t> state{static_cast<std::uint8_t>(BucketState::Empty)};
            // Key/T 可能没有默认构造函数；因此用 optional 延迟构造。
            std::optional<Key> key;
            std::optional<T> value;
        };

        // Table：一张哈希表（固定容量，容量为 2 的幂，方便用 & 掩码代替 %）。
        // 扩容时会创建新 Table 并重新散列旧表内容。
        struct Table {
            // cap：bucket 数量，要求为 2 的幂。
            explicit Table(std::size_t cap)
                : capacity(cap), buckets(std::make_unique<Bucket[]>(cap)) {
                assert((capacity & (capacity - 1)) == 0 && "capacity must be power of two");
            }

            const std::size_t capacity;
            std::unique_ptr<Bucket[]> buckets;
        };

    public:
        // 构造函数：
        // - initialCapacity：初始容量（会向上取整到 2 的幂，且至少为 8）。
        // - maxLoadFactor：最大装载因子，超过会触发扩容。
        explicit ConcurrentHashMap(std::size_t initialCapacity = 1024,
                                   float maxLoadFactor = 0.70f)
            : maxLoadFactor_(maxLoadFactor) {
            if (initialCapacity < 8) initialCapacity = 8;
            initialCapacity = roundUpPow2_(initialCapacity);
            table_.store(std::make_shared<Table>(initialCapacity), std::memory_order_release);
        }

        ConcurrentHashMap(const ConcurrentHashMap &) = delete;

        ConcurrentHashMap &operator=(const ConcurrentHashMap &) = delete;

        // move ctor：允许按值返回/容器移动。
        ConcurrentHashMap(ConcurrentHashMap &&other) noexcept
            : hasher_(std::move(other.hasher_)),
              eq_(std::move(other.eq_)),
              maxLoadFactor_(other.maxLoadFactor_) {
            resizing_.store(other.resizing_.load(std::memory_order_acquire), std::memory_order_release);
            table_.store(other.table_.load(std::memory_order_acquire), std::memory_order_release);
            oldTables_.store(other.oldTables_.load(std::memory_order_acquire), std::memory_order_release);
            size_.store(other.size_.load(std::memory_order_relaxed), std::memory_order_relaxed);

            // 将 other 置为可析构的空状态。
            other.resizing_.store(false, std::memory_order_release);
            other.table_.store(std::make_shared<Table>(8), std::memory_order_release);
            other.oldTables_.store(std::make_shared<std::vector<std::shared_ptr<Table> > >(),
                                   std::memory_order_release);
            other.size_.store(0, std::memory_order_relaxed);
        }

        // move assignment
        ConcurrentHashMap &operator=(ConcurrentHashMap &&other) noexcept {
            if (this == &other) return *this;

            // 注意：mutex 不能移动；这里用双锁避免并发下转移时出问题。
            std::scoped_lock lk(resizeMu_, other.resizeMu_);

            hasher_ = std::move(other.hasher_);
            eq_ = std::move(other.eq_);

            resizing_.store(other.resizing_.load(std::memory_order_acquire), std::memory_order_release);
            table_.store(other.table_.load(std::memory_order_acquire), std::memory_order_release);
            oldTables_.store(other.oldTables_.load(std::memory_order_acquire), std::memory_order_release);
            size_.store(other.size_.load(std::memory_order_relaxed), std::memory_order_relaxed);

            other.resizing_.store(false, std::memory_order_release);
            other.table_.store(std::make_shared<Table>(8), std::memory_order_release);
            other.oldTables_.store(std::make_shared<std::vector<std::shared_ptr<Table> > >(),
                                   std::memory_order_release);
            other.size_.store(0, std::memory_order_relaxed);

            return *this;
        }

        // insert：并发插入。
        // - 若 key 不存在：插入成功返回 true。
        // - 若 key 已存在：不修改旧值，返回 false。
        // 关键并发点：
        // - 扩容期间(resizing_==true) 不允许写入：当前线程 yield 后重试。
        // - 插入本身使用 bucket.state 的 CAS 抢占槽位。
        bool insert(const Key &key, const T &value) {
            // Fast path: optimistic insert into current table.
            for (;;) {
                auto tbl = table_.load(std::memory_order_acquire);

                // 扩容中：允许读，但禁止写。
                if (resizing_.load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                    continue;
                }

                // 装载因子接近上限则扩容。
                if (needResize_(tbl)) {
                    ensureCapacity_(tbl->capacity * 2);
                    continue;
                }

                // 尝试在当前表插入。
                if (insertIntoTable_(*tbl, key, value)) {
                    size_.fetch_add(1, std::memory_order_relaxed);
                    return true;
                }

                // 如果插入失败，可能是：
                // 1) key 已存在（当前表或旧表）；
                // 2) 线性探测扫描满了（高冲突/表快满/并发竞争），需要扩容。
                if (find(key).has_value()) return false;

                ensureCapacity_(tbl->capacity * 2);
            }
        }

        // contains：是否包含 key。
        bool contains(const Key &key) const {
            return find_ptr(key) != nullptr;
        }

        // find_ptr：无拷贝查找，返回内部 value 的只读指针；不存在返回 nullptr。
        // 指针在当前实现下会长期有效（因为扩容后旧表被保留在 oldTables_ 中直到析构）。
        const T *find_ptr(const Key &key) const {
            auto tbl = table_.load(std::memory_order_acquire);
            if (auto p = findPtrInTable_(*tbl, key)) return p;

            auto chain = oldTables_.load(std::memory_order_acquire);
            if (!chain) {
                return nullptr;
            } // + 防御式：避免空指针

            for (const auto &t: *chain) {
                if (auto p = findPtrInTable_(*t, key)) return p;
            }
            return nullptr;
        }

        // at：类似 unordered_map::at 的只读访问。
        // - key 存在：返回 const 引用
        // - key 不存在：抛出 std::out_of_range
        const T &at(const Key &key) const {
            if (const T *p = find_ptr(key)) return *p;
            throw std::out_of_range("ConcurrentHashMap::at: key not found");
        }

        // operator[]：unordered_map 风格访问。
        // - key 已存在：返回内部 value 的引用。
        // - key 不存在：插入一个默认构造的 T，并返回该 value 的引用。
        // 并发约束：你保证同一个 key 只会写入一次（不会修改/删除）。
        // 注意：内部存储是 const T* 暴露给读者，因此这里用 const_cast 返回 T&。
        // 只有第一个插入者线程应当通过返回引用进行初始化写入。
        T &operator[](const Key &key) {
            // 已存在：直接返回。
            if (const T *p = find_ptr(key)) {
                return const_cast<T &>(*p);
            }

            // 不存在：插入默认值。
            for (;;) {
                auto tbl = table_.load(std::memory_order_acquire);

                // 扩容中：允许读，但禁止写。
                if (resizing_.load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                    continue;
                }

                // 装载因子接近上限则扩容。
                if (needResize_(tbl)) {
                    ensureCapacity_(tbl->capacity * 2);
                    continue;
                }

                InsertResult r = insertIntoTableConstruct_(*tbl, key /* default construct */);
                if (r.kind == InsertResult::Kind::Inserted) {
                    size_.fetch_add(1, std::memory_order_relaxed);
                    return const_cast<T &>(*r.ptr);
                }
                if (r.kind == InsertResult::Kind::Exists) {
                    return const_cast<T &>(*r.ptr);
                }

                // Retry：高竞争/表太挤。先确认是否已被插入，否则扩容。
                if (const T *p = find_ptr(key)) {
                    return const_cast<T &>(*p);
                }
                ensureCapacity_(tbl->capacity * 2);
            }
        }

        // insert_or_get：若 key 不存在则插入并返回 {value指针,true}；存在则返回 {已有value指针,false}。
        // 这是并发场景下替代 operator[] 的推荐用法（不会返回可写引用）。
        template<class... Args>
        std::pair<const T *, bool> insert_or_get(const Key &key, Args &&... args) {
            // 先快路径查找，避免不必要的探测/扩容。
            if (const T *p = find_ptr(key)) return {p, false};

            for (;;) {
                auto tbl = table_.load(std::memory_order_acquire);

                if (resizing_.load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                    continue;
                }

                if (needResize_(tbl)) {
                    ensureCapacity_(tbl->capacity * 2);
                    continue;
                }

                InsertResult r = insertIntoTableConstruct_(*tbl, key, std::forward<Args>(args)...);
                if (r.kind == InsertResult::Kind::Inserted) {
                    size_.fetch_add(1, std::memory_order_relaxed);
                    return {r.ptr, true};
                }
                if (r.kind == InsertResult::Kind::Exists) {
                    return {r.ptr, false};
                }

                // Full / contention：要么别的线程正在插入，要么表太挤，做一次查找确认。
                if (const T *p = find_ptr(key)) return {p, false};
                ensureCapacity_(tbl->capacity * 2);
            }
        }

        // try_emplace：类似 unordered_map::try_emplace，但仅支持“插入一次”，不会覆盖。
        // 返回 true 表示插入成功，false 表示已存在。
        template<class... Args>
        bool try_emplace(const Key &key, Args &&... args) {
            auto [_, inserted] = insert_or_get(key, std::forward<Args>(args)...);
            return inserted;
        }

        // find：返回 value 的副本（兼容你原来的接口）。
        std::optional<T> find(const Key &key) const {
            if (const T *p = find_ptr(key)) return *p;
            return std::nullopt;
        }

        // --- Snapshot / iterator ---
        // 迭代器说明：
        // - 为了在扩容/并发插入下依然安全，迭代使用“快照语义”：snapshot() 捕获一次 tables 列表。
        // - 迭代时只遍历这些表中 state==Full 的 bucket。
        // - snapshot 之后的新插入不保证可见，但迭代过程不会因为扩容导致崩溃/数据竞争。
        class Snapshot {
        public:
            struct EntryRef {
                const Key *key;
                const T *value;
            };

            class const_iterator {
            public:
                using iterator_category = std::forward_iterator_tag;
                using value_type = EntryRef;
                using difference_type = std::ptrdiff_t;

                const_iterator() = default;

                value_type operator*() const {
                    return {curKey_, curVal_};
                }

                const_iterator &operator++() {
                    advance_();
                    return *this;
                }

                // 后置自增：满足 ranges 的 iterator 概念要求。
                const_iterator operator++(int) {
                    const_iterator tmp = *this;
                    ++(*this);
                    return tmp;
                }

                bool operator==(const const_iterator &other) const {
                    if (tables_.get() != other.tables_.get()) return false;
                    if (done_ || other.done_) return done_ && other.done_;
                    return tableIdx_ == other.tableIdx_ && bucketIdx_ == other.bucketIdx_;
                }

                bool operator!=(const const_iterator &other) const { return !(*this == other); }

            private:
                friend class Snapshot;

                explicit const_iterator(std::shared_ptr<const std::vector<std::shared_ptr<Table> >> tables, bool end)
                    : tables_(std::move(tables)), done_(end) {
                    if (!done_) {
                        tableIdx_ = 0;
                        bucketIdx_ = 0;
                        advance_();
                    } else {
                        tableIdx_ = 0;
                        bucketIdx_ = 0;
                    }
                }

                void advance_() {
                    curKey_ = nullptr;
                    curVal_ = nullptr;

                    if (!tables_ || done_) {
                        done_ = true;
                        tableIdx_ = 0;
                        bucketIdx_ = 0;
                        return;
                    }

                    while (tableIdx_ < tables_->size()) {
                        const auto &t = *(*tables_)[tableIdx_];
                        while (bucketIdx_ < t.capacity) {
                            const Bucket &b = t.buckets[bucketIdx_++];
                            const auto s = static_cast<BucketState>(b.state.load(std::memory_order_acquire));
                            if (s == BucketState::Full) {
                                // Full 时 key/value 必须存在。
                                curKey_ = &(*b.key);
                                curVal_ = &(*b.value);
                                return;
                            }
                        }
                        ++tableIdx_;
                        bucketIdx_ = 0;
                    }

                    done_ = true;
                    tableIdx_ = 0;
                    bucketIdx_ = 0;
                }

            private:
                std::shared_ptr<const std::vector<std::shared_ptr<Table> >> tables_{};
                std::size_t tableIdx_{0};
                std::size_t bucketIdx_{0};
                bool done_{true};

                const Key *curKey_{nullptr};
                const T *curVal_{nullptr};
            };

            Snapshot() = default;

            const_iterator begin() const { return const_iterator(tables_, false); }
            const_iterator end() const { return const_iterator(tables_, true); }

        private:
            friend class ConcurrentHashMap;

            explicit Snapshot(std::shared_ptr<const std::vector<std::shared_ptr<Table> >> tables)
                : tables_(std::move(tables)) {
            }

            std::shared_ptr<const std::vector<std::shared_ptr<Table> >> tables_{};
        };

        Snapshot snapshot() const {
            // 生成快照：oldTables_ + current table。
            auto cur = table_.load(std::memory_order_acquire);
            auto oldChain = oldTables_.load(std::memory_order_acquire);

            auto tables = std::make_shared<std::vector<std::shared_ptr<Table> > >(
                oldChain ? *oldChain : std::vector<std::shared_ptr<Table> >{}); // + 防御式
            tables->push_back(cur);
            return Snapshot(std::move(tables));
        }

    private:
        // InsertResult：insertIntoTableConstruct_ 的返回结果。
        // - Inserted：本线程完成插入
        // - Exists：发现 key 已存在
        // - Retry：遇到 Constructing/高竞争/扫描一圈未命中空槽，建议外层重试或触发扩容
        struct InsertResult {
            enum class Kind { Inserted, Exists, Retry } kind{Kind::Retry};

            const T *ptr{nullptr};
        };

        // findPtrInTable_：在指定 table 中查找 key，返回内部 value 指针。
        const T *findPtrInTable_(const Table &t, const Key &key) const {
            const std::size_t cap = t.capacity;
            const std::size_t start = indexFor_(hasher_(key), cap);

            for (std::size_t i = 0; i < cap; ++i) {
                const std::size_t idx = (start + i) & (cap - 1);
                const Bucket &b = t.buckets[idx];
                const auto s = static_cast<BucketState>(b.state.load(std::memory_order_acquire));

                if (s == BucketState::Empty) {
                    return nullptr;
                }
                if (s == BucketState::Constructing) continue;

                // Full
                if (b.key && eq_(*b.key, key)) {
                    return &(*b.value);
                }
            }
            return nullptr;
        }

        // insertIntoTableConstruct_：在指定 table 中尝试插入。
        // 说明：
        // - key 仍然按 const& 传入（要求 Key 可拷贝/可比较）。
        // - value 通过 Args... 原地构造到 optional<T>，避免要求 T 可拷贝。
        template<class... Args>
        InsertResult insertIntoTableConstruct_(Table &t, const Key &key, Args &&... args) {
            const std::size_t cap = t.capacity;
            const std::size_t start = indexFor_(hasher_(key), cap);

            for (std::size_t i = 0; i < cap; ++i) {
                const std::size_t idx = (start + i) & (cap - 1);
                Bucket &b = t.buckets[idx];

                const auto s = static_cast<BucketState>(b.state.load(std::memory_order_acquire));
                if (s == BucketState::Full) {
                    if (b.key && eq_(*b.key, key)) return {InsertResult::Kind::Exists, &(*b.value)};
                    continue;
                }
                if (s == BucketState::Constructing) continue;

                // Empty -> Constructing
                auto expected = static_cast<std::uint8_t>(BucketState::Empty);
                if (!b.state.compare_exchange_strong(expected,
                                                     static_cast<std::uint8_t>(BucketState::Constructing),
                                                     std::memory_order_acq_rel,
                                                     std::memory_order_acquire)) {
                    continue;
                }

                // 抢占成功：构造 key/value，然后发布 Full。
                try {
                    b.key.emplace(key);
                    b.value.emplace(std::forward<Args>(args)...);
                } catch (...) {
                    b.value.reset();
                    b.key.reset();
                    b.state.store(static_cast<std::uint8_t>(BucketState::Empty), std::memory_order_release);
                    throw;
                }

                b.state.store(static_cast<std::uint8_t>(BucketState::Full), std::memory_order_release);
                return {InsertResult::Kind::Inserted, &(*b.value)};
            }

            return {InsertResult::Kind::Retry, nullptr};
        }

        // findInTable_ 仍保留给 find() 返回副本使用，但内部改为依赖 state。
        std::optional<T> findInTable_(const Table &t, const Key &key) const {
            if (const T *p = findPtrInTable_(t, key)) return *p;
            return std::nullopt;
        }

        // insertIntoTable_：仅供插入当前表使用（不用于扩容迁移）。
        // 注意：T 可能不可拷贝（例如嵌套 ConcurrentHashMap），因此这里不再对 value 做拷贝。
        bool insertIntoTable_(Table &t, const Key &key, const T &value) {
            // 要求 T 可拷贝时才能走 const& 插入；否则请使用 operator[]/insert_or_get 等原地构造路径。
            if constexpr (std::is_copy_constructible_v<T>) {
                InsertResult r = insertIntoTableConstruct_(t, key, value);
                return r.kind == InsertResult::Kind::Inserted;
            } else {
                (void) t;
                (void) key;
                (void) value;
                throw std::logic_error(
                    "ConcurrentHashMap::insert(const T&): T is not copy-constructible; use operator[]/insert_or_get to construct in-place.");
            }
        }

        void ensureCapacity_(std::size_t newCapacity) {
            std::lock_guard<std::mutex> lk(resizeMu_);

            auto cur = table_.load(std::memory_order_acquire);
            if (cur->capacity >= newCapacity) return;

            resizing_.store(true, std::memory_order_release);

            newCapacity = roundUpPow2_(newCapacity);
            auto next = std::make_shared<Table>(newCapacity);

            {
                auto oldChain = oldTables_.load(std::memory_order_acquire);
                auto newChain = std::make_shared<std::vector<std::shared_ptr<Table> > >(*oldChain);
                newChain->push_back(cur);
                oldTables_.store(std::move(newChain), std::memory_order_release);
            }

            // 关键：不迁移旧表内容。
            // 原因：value(T) 可能不可拷贝/不可移动（例如嵌套 ConcurrentHashMap）。
            // 语义：扩容后读取仍可从 oldTables_ 中命中旧数据；新写入仅写入 next。

            table_.store(next, std::memory_order_release);
            resizing_.store(false, std::memory_order_release);
        }

    private:
        Hash hasher_{};
        KeyEqual eq_{};

        const float maxLoadFactor_;

        mutable std::mutex resizeMu_;
        std::atomic<bool> resizing_{false};

        std::atomic<std::shared_ptr<Table> > table_{nullptr};

        // Keep old tables to support reads during resize.
        std::atomic<std::shared_ptr<std::vector<std::shared_ptr<Table> > > > oldTables_{
            std::make_shared<std::vector<std::shared_ptr<Table> > >()
        };

        std::atomic<std::size_t> size_{0};

        // indexFor_：把 hash 值映射到 [0, cap) 的起始索引；cap 必须为 2 的幂。
        static std::size_t indexFor_(std::size_t h, std::size_t cap) noexcept {
            return h & (cap - 1);
        }

        // roundUpPow2_：向上取整到 2 的幂（最小 1）。用于容量对齐。
        static std::size_t roundUpPow2_(std::size_t n) noexcept {
            if (n <= 1) return 1;
            // 将 n-1 以上的最高位之后全部置 1，再 +1
            --n;
            n |= n >> 1;
            n |= n >> 2;
            n |= n >> 4;
            n |= n >> 8;
            n |= n >> 16;
            if constexpr (sizeof(std::size_t) >= 8) n |= n >> 32;
            return n + 1;
        }

        // needResize_：根据 maxLoadFactor 判断是否需要扩容。
        // 这里用一个近似：size_ / capacity > maxLoadFactor_。
        bool needResize_(const std::shared_ptr<Table> &tbl) const noexcept {
            const auto cap = tbl->capacity;
            const auto sz = size_.load(std::memory_order_relaxed);
            return static_cast<float>(sz + 1) > maxLoadFactor_ * static_cast<float>(cap);
        }

    public:
        // empty：是否为空（并发下近似，但 append-only 下只会从 true 变 false）。
        bool empty() const noexcept {
            return size_.load(std::memory_order_relaxed) == 0;
        }

        // --- range/iterator support (enables: range-for + structured bindings) ---
        // 说明：
        // - 这里必须保证“同一次遍历”里 begin() 和 end() 的比较规则一致。
        // - 之前 Snapshot::const_iterator 会比较 `tables_` 指针；如果 begin/end 来自不同 snapshot，
        //   就会导致遍历永远不结束。
        // - 为解决这个问题，迭代器现在共享一个控制块(Control)，控制块里持有同一个 Snapshot。
        //   end() 迭代器用空控制块表示，它只与“到达 end 的迭代器”相等。

        // EntryProxy：用于 structured binding 的“pair-like”代理。
        // 之所以需要代理：operator* 必须返回一个可绑定到 `auto&` 的左值。
        // 该代理内部只保存指针，不拥有数据；数据生命周期由 snapshot() 持有的 tables 保证。
        struct EntryProxy {
            const Key &first;
            T &second;
        };

        struct ConstEntryProxy {
            const Key &first;
            const T &second;
        };

        class iterator {
        public:
            using iterator_category = std::forward_iterator_tag;
            using difference_type = std::ptrdiff_t;
            using value_type = EntryProxy;
            using reference = EntryProxy &;

            iterator() = default;

            reference operator*() { return *proxy_; }
            reference operator*() const { return *proxy_; }

            iterator &operator++() {
                if (!ctrl_) return *this;
                ++it_;
                refresh_();
                return *this;
            }

            iterator operator++(int) {
                iterator tmp = *this;
                ++(*this);
                return tmp;
            }

            bool operator==(const iterator &other) const {
                if (!ctrl_ || !other.ctrl_) return !ctrl_ && !other.ctrl_;
                // Compare by current element address; keys live in buckets and are stable.
                return cur_.key == other.cur_.key;
            }

            bool operator!=(const iterator &other) const { return !(*this == other); }

        private:
            friend class ConcurrentHashMap;

            struct Control {
                explicit Control(Snapshot s) : snap(std::move(s)) {
                }

                Snapshot snap;
            };

            explicit iterator(std::shared_ptr<Control> c, Snapshot::const_iterator it)
                : ctrl_(std::move(c)), it_(it) {
                refresh_();
            }

            bool isEnd_() const {
                return !ctrl_ || it_ == ctrl_->snap.end();
            }

            void refresh_() {
                if (!ctrl_ || it_ == ctrl_->snap.end()) {
                    ctrl_.reset();
                    cur_ = {nullptr, nullptr};
                    proxy_.reset();
                } else {
                    cur_ = *it_;
                    proxy_.emplace(*cur_.key, *const_cast<T *>(cur_.value));
                }
            }

            std::shared_ptr<Control> ctrl_{};
            Snapshot::const_iterator it_{};
            Snapshot::EntryRef cur_{nullptr, nullptr};
            mutable std::optional<EntryProxy> proxy_{};
        };

        class const_iterator {
        public:
            using iterator_category = std::forward_iterator_tag;
            using difference_type = std::ptrdiff_t;
            using value_type = ConstEntryProxy;
            using reference = ConstEntryProxy &;

            const_iterator() = default;

            reference operator*() { return *proxy_; }
            reference operator*() const { return *proxy_; }

            const_iterator &operator++() {
                if (!ctrl_) return *this;
                ++it_;
                refresh_();
                return *this;
            }

            const_iterator operator++(int) {
                const_iterator tmp = *this;
                ++(*this);
                return tmp;
            }

            bool operator==(const const_iterator &other) const {
                if (!ctrl_ || !other.ctrl_) return !ctrl_ && !other.ctrl_;
                return cur_.key == other.cur_.key;
            }

            bool operator!=(const const_iterator &other) const { return !(*this == other); }

        private:
            friend class ConcurrentHashMap;
            using Control = iterator::Control;

            explicit const_iterator(std::shared_ptr<Control> c, Snapshot::const_iterator it)
                : ctrl_(std::move(c)), it_(it) {
                refresh_();
            }

            bool isEnd_() const {
                return !ctrl_ || it_ == ctrl_->snap.end();
            }

            void refresh_() {
                if (!ctrl_ || it_ == ctrl_->snap.end()) {
                    ctrl_.reset();
                    cur_ = {nullptr, nullptr};
                    proxy_.reset();
                } else {
                    cur_ = *it_;
                    proxy_.emplace(*cur_.key, *cur_.value);
                }
            }

            std::shared_ptr<Control> ctrl_{};
            Snapshot::const_iterator it_{};
            Snapshot::EntryRef cur_{nullptr, nullptr};
            mutable std::optional<ConstEntryProxy> proxy_{};
        };

        // begin/end：标准容器接口，支持 `for (const auto& [k,v] : map)`。
        // begin() 持有快照控制块；end() 是空迭代器。
        iterator begin() {
            auto c = std::make_shared<typename iterator::Control>(snapshot());
            return iterator(std::move(c), c->snap.begin());
        }

        iterator end() { return iterator(); }

        const_iterator begin() const {
            auto c = std::make_shared<typename iterator::Control>(snapshot());
            return const_iterator(std::move(c), c->snap.begin());
        }

        const_iterator end() const { return const_iterator(); }
    };
} // namespace meteor

#endif //METEOR_CPP_CONCURRENTHASHMAP_H
