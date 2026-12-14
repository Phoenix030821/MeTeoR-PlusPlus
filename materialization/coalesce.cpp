//
// Created by Alex on 2025/12/30.
//
#include "coalesce.h"

#include <ranges>
#include <tbb/blocked_range.h>
#include <tbb/parallel_for.h>
#include <tbb/task_arena.h>

#include "../utils/concurrent_copier.h"

vector<Interval> coalescing(vector<Interval> &old_intervals) {
    if (old_intervals.empty()) {
        return old_intervals;
    }
    vector<Interval> new_intervals;

    sort(old_intervals.begin(), old_intervals.end(),
         [](const Interval &a, const Interval &b) {
             if (a.left_value != b.left_value) {
                 return a.left_value < b.left_value;
             }
             return a.left_open < b.left_open;
         });

    size_t i = 1;

    Interval mover = old_intervals[0];

    while (i < old_intervals.size()) {
        optional<Interval> tmp_interval = Interval::interval_union(mover, old_intervals[i]);
        if (!tmp_interval.has_value()) {
            // no intersection
            new_intervals.push_back(mover);
            mover = old_intervals[i];
        } else {
            mover = *tmp_interval;
        }
        i += 1;
    }
    new_intervals.push_back(mover);
    return new_intervals;
}

tbb::concurrent_vector<Interval> coalescing(tbb::concurrent_vector<Interval> &intervals) {
    if (intervals.empty()) {
        return intervals;
    }
    tbb::concurrent_vector<Interval> new_intervals;
    auto old_intervals = copy_concurrent_vector(intervals);

    ranges::sort(old_intervals,
                 [](const Interval &a, const Interval &b) {
                     if (a.left_value != b.left_value) {
                         return a.left_value < b.left_value;
                     }
                     return a.left_open < b.left_open;
                 });

    size_t i = 1;

    Interval mover = old_intervals[0];

    while (i < old_intervals.size()) {
        optional<Interval> tmp_interval = Interval::interval_union(mover, old_intervals[i]);
        if (!tmp_interval.has_value()) {
            // no intersection
            new_intervals.push_back(mover);
            mover = old_intervals[i];
        } else {
            mover = *tmp_interval;
        }
        i += 1;
    }
    new_intervals.push_back(mover);
    return new_intervals;
}

void coalescing_d(Dataset &D) {
    for (auto &entity_map: D | views::values) {
        for (auto &old_intervals: entity_map | views::values) {
            old_intervals = coalescing(old_intervals);
        }
    }
}

void coalescing_d(ConcurrentDataset &D) {
    coalescing_d(D, 1);
}

void coalescing_d(ConcurrentDataset &D, size_t thread_num) {
    vector<tbb::concurrent_vector<Interval> *> interval_lists;
    for (auto &entity_map: D | views::values) {
        for (auto &old_intervals: entity_map | views::values) {
            interval_lists.push_back(&old_intervals);
        }
    }

    if (interval_lists.empty()) {
        return;
    }

    const size_t concurrency = std::max<size_t>(1, std::min(thread_num, interval_lists.size()));
    tbb::task_arena arena(static_cast<int>(concurrency));
    arena.execute([&]() {
        tbb::parallel_for(tbb::blocked_range<size_t>(0, interval_lists.size()),
                          [&](const tbb::blocked_range<size_t> &range) {
                              for (size_t i = range.begin(); i != range.end(); ++i) {
                                  auto &intervals = *interval_lists[i];
                                  intervals = coalescing(intervals);
                              }
                          });
    });
}
