//
// Created by Alex on 2026/3/3.
//

#ifndef METEOR_CPP_FACTSET_H
#define METEOR_CPP_FACTSET_H

#include <chrono>
#include <iostream>
#include <atomic>
#include <algorithm>
#include <mutex>

#include "Interval.h"
#include "Entity.h"
#include "Predicate.h"
#include "../utils/thread_config.h"
#include <tbb/concurrent_queue.h>
#include <tbb/concurrent_unordered_map.h>

#include "../materialization/coalesce.h"

class FactKey {
public:
    Predicate predicate;
    optional<Entity> entity;

    string to_string() const {
        return predicate.to_string() + "|" + (entity.has_value() ? entity->to_string() : "null");
    }

    bool operator==(const FactKey &other) const {
        return predicate == other.predicate && entity == other.entity;
    }
};

class FactValue {
public:
    atomic_bool used;
    atomic_bool occupied;
    vector<Interval> intervals;
};

namespace std {
    template<>
    struct hash<FactKey> {
        size_t operator()(const FactKey &a) const noexcept {
            return std::hash<std::string>{}(a.to_string());
        }
    };
}

struct PtrHash {
    size_t operator()(const FactKey *p) const noexcept {
        return std::hash<std::string>{}(p->to_string());
    }
};

struct PtrEqual {
    bool operator()(const FactKey *a, const FactKey *b) const noexcept {
        return *a == *b;
    }
};

enum FactSetRule {
    DataSet,ResultSet,TmpResultSet
};

class Factset {
private:
    atomic<FactSetRule> rule;
    tbb::concurrent_unordered_map<FactKey *, FactValue *, PtrHash, PtrEqual> fact_map; // 自定义哈希函数和判等
    tbb::concurrent_queue<FactKey *> fact_queue;
    std::atomic_flag clear_in_progress = ATOMIC_FLAG_INIT;
    mutable std::mutex factset_mutex;

    optional<tuple<Predicate, optional<Entity>, vector<Interval> > > get_next_fact() {
        if (fact_queue.empty()) {
            return std::nullopt;
        }
        FactKey *current_head = nullptr;
        auto pop_res = fact_queue.try_pop(current_head);
        if (!pop_res) {
            return std::nullopt;
        }

        auto it = fact_map.find(current_head);
        if (it != fact_map.end()) {
            auto &[K, V] = *it;
            V->occupied.store(true,std::memory_order_release);
            V->used.store(true, std::memory_order_release);
            auto res=make_tuple(K->predicate, K->entity, V->intervals);
            V->occupied.store(false,std::memory_order_release);
            return res;
        }
        return std::nullopt;
    }

public:
    Factset(FactSetRule r) : rule(r) {}

    ~Factset() {
        for (auto &entry: fact_map) {
            delete entry.first;
            delete entry.second;
        }
    }

    void set_factset_rule(const FactSetRule r) {
        rule.store(r, std::memory_order_release);
    }

    FactSetRule get_factset_rule() const {
        return rule.load(std::memory_order_acquire);
    }

    Dataset get_facts() {

        Dataset D;
        if (fact_map.empty()) {
            return D;
        }

        std::size_t thread_num = std::max<std::size_t>(2, meteor::get_configured_thread_count());

        size_t num = fact_map.size() / (thread_num);
        if (num <=1000) {
            num = fact_map.size();
        }

        for (size_t i = 0; i < num; i++) {
            auto fact_opt = get_next_fact();
            if (!fact_opt.has_value()) {
                break;
            }
            auto &[predicate, entity, intervals] = *fact_opt;
            D[predicate][entity].insert(D[predicate][entity].end(), intervals.begin(), intervals.end());
        }
        return D;
    }

    optional<vector<Interval>> get_intervals(const Predicate &predicate,const Entity &entity) {
        auto key = FactKey{predicate, entity};
        auto it = fact_map.find(&key);
        if (it != fact_map.end()) {
            return it->second->intervals;
        }
        return nullopt;
    }

    void insert(const Predicate &predicate, const optional<Entity> &entity, const vector<Interval> &intervals) {

        auto *new_key = new FactKey{predicate, entity};
        auto *new_value = new FactValue{false, false, intervals};

        auto inserted = fact_map.insert({new_key, new_value});
        if (!inserted.second) {
            auto existing_key = inserted.first->first;
            auto existing_value = inserted.first->second;
            delete new_key;
            delete new_value;

            bool bool_false = false;
            while (!existing_value->occupied.compare_exchange_weak(
                bool_false, true,std::memory_order_acq_rel, std::memory_order_acquire)) {
                bool_false = false;
                }
            existing_value->intervals = Interval::list_union(existing_value->intervals, intervals);
            if (existing_value->used.load(std::memory_order_acquire)) {
                fact_queue.push(existing_key);
            }
            existing_value->occupied.store(false,std::memory_order_release);
            return;
        }

        fact_queue.push(new_key);
    }

    void supplement(const Predicate &predicate, const optional<Entity> &entity, const vector<Interval> &intervals) {
        if (rule.load(memory_order::acquire)==DataSet)return;

        auto *new_key = new FactKey{predicate, entity};

        auto it = fact_map.find(new_key);
        if (it != fact_map.end()) {
            auto *inserted_key = it->first;
            auto *exist_value = it->second;
            bool bool_false = false;
            while (!exist_value->occupied.compare_exchange_weak(
                bool_false, true,std::memory_order_acq_rel, std::memory_order_acquire)) {
                bool_false = false;
                }
            bool inserted=false;
            for (const auto& interval1:intervals) {
                for (const auto& interval2:exist_value->intervals) {
                    auto interval = Interval::interval_union(interval1, interval2);
                    if (interval.has_value()) {
                        exist_value->intervals.push_back(*interval);
                        inserted=true;
                    }
                }
            }
            if (inserted&&exist_value->used.load(std::memory_order_acquire)) {
                exist_value->intervals=coalescing(exist_value->intervals);
                fact_queue.push(inserted_key);
            }
            exist_value->occupied.store(false,std::memory_order_release);
        }
        delete new_key;
    }

    void clear() {
        if (clear_in_progress.test_and_set(std::memory_order_acq_rel)) {
            return;
        }

        if (!fact_map.empty()) {
            for (auto &entry: fact_map) {
                delete entry.first;
                delete entry.second;
            }
            fact_map.clear();
            fact_queue.clear();
        }

        clear_in_progress.clear(std::memory_order_release);
    }

    size_t size() const {
        return fact_map.size();
    }

    vector<tuple<Predicate, optional<Entity>, vector<Interval> > > snapshot_facts() {
        vector<tuple<Predicate, optional<Entity>, vector<Interval> > > snapshot;
        snapshot.reserve(fact_map.size());
        for (auto &[key, value]: fact_map) {
            snapshot.emplace_back(key->predicate, key->entity, value->intervals);
        }
        return snapshot;
    }

    Dataset convert_to_dataset() {
        Dataset D;
        for (auto [key, value]: fact_map) {
            D[key->predicate][key->entity].insert(
                D[key->predicate][key->entity].end(), value->intervals.begin(), value->intervals.end());
        }
        return D;
    }
};

#endif // METEOR_CPP_FACTSET_H
