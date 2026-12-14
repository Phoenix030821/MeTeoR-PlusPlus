//
// Created by Alex on 2026/1/5.
//
#include "utils.h"

#include <utility>

#include "../classes/Factset.h"

// MSVC doesn't provide ssize_t by default.
#if defined(_MSC_VER)
#  include <BaseTsd.h>
typedef SSIZE_T ssize_t;
#endif

#include <iostream>
#include <chrono>
#include <condition_variable>
#include <fstream>
#include <map>
#include <memory>
#include <shared_mutex>
#include <thread>

#include "CommonFragment.h"
#include "../classes/Atom.h"
#include "../materialization/coalesce.h"
#include "../materialization/t_operator.h"
#include "../utils/concurrent_copier.h"
#include "../utils/operate_dataset.h"
#include "../utils/ruler_interval.h"
#include "../utils/thread_config.h"
#include <tbb/task_group.h>
#include <tbb/task_arena.h>

// pair<Interval,Interval> find_common_fragment(Dataset D1,Dataset D2,vector<Rule> rules,Interval varrho) {
//
// }

bool has_same_pattern(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2) {
    if (ruler_intervals_1.size() != ruler_intervals_2.size()) { return false; }

    if (ruler_intervals_1.front().left_open != ruler_intervals_2.front().left_open) {
        return false;
    }

    if (ruler_intervals_1.back().right_open != ruler_intervals_2.back().right_open) {
        return false;
    }

    for (size_t i = 0; i < ruler_intervals_1.size(); ++i) {
        const Interval &r1 = ruler_intervals_1[i];
        const Interval &r2 = ruler_intervals_2[i];

        Value len1 = abs(r1.right_value.get_value() - r1.left_value.get_value());
        Value len2 = abs(r2.right_value.get_value() - r2.left_value.get_value());

        if (len1 != len2) {
            return false;
        }
    }

    return true;
}

bool has_same_facts(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2,
                    const Dataset &D) {
    for (size_t i = 0; i < ruler_intervals_1.size(); ++i) {
        const Interval &ruler1 = ruler_intervals_1[i];
        const Interval &ruler2 = ruler_intervals_2[i];
        for (auto &[predicate, entity_map]: D) {
            for (auto &[entity, old_intervals]: entity_map) {
                const bool result_1 = interval_inclusion_intervallist(ruler1, old_intervals);
                const bool result_2 = interval_inclusion_intervallist(ruler2, old_intervals);
                if ((result_1 && !result_2) || (result_2 && !result_1)) {
                    return false;
                }
            }
        }
    }
    return true;
}

bool has_same_facts(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2,
                    const ConcurrentDataset &D) {
    for (size_t i = 0; i < ruler_intervals_1.size(); ++i) {
        const Interval &ruler1 = ruler_intervals_1[i];
        const Interval &ruler2 = ruler_intervals_2[i];
        for (auto &[predicate, entity_map]: D) {
            for (auto &[entity, old_intervals]: entity_map) {
                const auto result_1 = interval_inclusion_intervallist_sorted(ruler1, old_intervals);
                const auto result_2 = interval_inclusion_intervallist_sorted(ruler2, old_intervals);
                if ((result_1 && !result_2) || (result_2 && !result_1)) {
                    return false;
                }
            }
        }
    }
    return true;
}

struct RulerIntervalSignature {
    bool left_open = false;
    bool right_open = false;
    Value len = 0;
    uint64_t fact_sum_1 = 0;
    uint64_t fact_sum_2 = 0;
    uint64_t fact_xor = 0;
    size_t fact_count = 0;

    bool operator==(const RulerIntervalSignature &other) const {
        return left_open == other.left_open &&
               right_open == other.right_open &&
               len == other.len &&
               fact_sum_1 == other.fact_sum_1 &&
               fact_sum_2 == other.fact_sum_2 &&
               fact_xor == other.fact_xor &&
               fact_count == other.fact_count;
    }
};

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

vector<RulerIntervalSignature> build_ruler_interval_signatures(const vector<Interval> &rulers, const Dataset &D) {
    vector<RulerIntervalSignature> signatures(rulers.size());
    for (size_t i = 0; i < rulers.size(); ++i) {
        signatures[i].left_open = rulers[i].left_open;
        signatures[i].right_open = rulers[i].right_open;
        signatures[i].len = abs(rulers[i].right_value.get_value() - rulers[i].left_value.get_value());
    }

    uint64_t fact_id = 1;
    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, old_intervals]: entity_map) {
            const uint64_t mixed_1 = splitmix64(fact_id);
            const uint64_t mixed_2 = splitmix64(fact_id ^ 0x9e3779b97f4a7c15ULL);
            for (size_t i = 0; i < rulers.size(); ++i) {
                if (interval_inclusion_intervallist(rulers[i], old_intervals)) {
                    signatures[i].fact_sum_1 += mixed_1;
                    signatures[i].fact_sum_2 += mixed_2;
                    signatures[i].fact_xor ^= mixed_1;
                    signatures[i].fact_count += 1;
                }
            }
            ++fact_id;
        }
    }

    return signatures;
}


bool fact_entailment(
    const Dataset &D,
    const Atom &fact,
    const Interval &base_interval,
    const optional<unordered_map<string, vector<Interval> > > &left_period,
    const optional<Value> &left_len,
    const optional<unordered_map<string, vector<Interval> > > &right_period,
    const optional<Value> &right_len) {

    if (!fact.interval.has_value()) {
        return false;
    }

    auto predicate_it = D.find(fact.predicate);
    if (predicate_it == D.end()) {
        return false;
    }

    auto entity_it = predicate_it->second.find(fact.entity);
    if (entity_it == predicate_it->second.end()) {
        return false;
    }

    vector<Interval> intervals = entity_it->second;
    sort(intervals.begin(), intervals.end(), [](const Interval &a, const Interval &b) {
        return a.left_value < b.left_value;
    });

    const Interval &target_interval = *fact.interval;
    for (const auto &interval: intervals) {
        if (Interval::inclusion(target_interval, interval)) {
            return true;
        }
    }

    if (Interval::inclusion(target_interval, base_interval)) {
        return false;
    }

    if (target_interval.left_value < base_interval.left_value && !left_period.has_value()) {
        return false;
    }

    if (target_interval.right_value > base_interval.right_value && !right_period.has_value()) {
        return false;
    }

    auto atom_key = Atom(fact.predicate, fact.entity).to_string();

    auto find_repeated_intervals =
            [&](const optional<unordered_map<string, vector<Interval> > > &period_map)
            -> const vector<Interval> * {
        if (!period_map.has_value()) {
            return nullptr;
        }

        auto it = period_map->find(atom_key);
        if (it == period_map->end()) {
            return nullptr;
        }

        return &it->second;
    };

    auto is_infinite_range = [](const Interval &interval, const Value &period_len) {
        if (interval.left_value.is_infinite() || interval.right_value.is_infinite()) {
            return true;
        }
        return interval.right_value.get_value() - interval.left_value.get_value() == period_len;
    };

    auto shift_right_by_periods = [](const Interval &interval, const Value &period_len, const Value &steps) {
        Value delta = period_len * steps;
        return Interval(interval.left_value.get_value() + delta,
                        interval.right_value.get_value() + delta,
                        interval.left_open,
                        interval.right_open);
    };

    auto shift_left_by_periods = [](const Interval &interval, const Value &period_len, const Value &steps) {
        Value delta = period_len * steps;
        return Interval(interval.left_value.get_value() - delta,
                        interval.right_value.get_value() - delta,
                        interval.left_open,
                        interval.right_open);
    };

    auto ceil_div = [](const Value &numerator, const Value &denominator) {
        return boost::multiprecision::ceil(numerator / denominator);
    };

    if (target_interval.left_value >= base_interval.left_value) {
        if (!right_period.has_value() || !right_len.has_value()) {
            return false;
        }

        vector<Interval> remain_intervals = Interval::diff(target_interval, vector<Interval>{intervals.back()});
        if (remain_intervals.size() != 1) {
            return false;
        }

        const vector<Interval> *repeated_intervals = find_repeated_intervals(right_period);
        if (repeated_intervals == nullptr) {
            return false;
        }
        const Interval &remain_interval = remain_intervals[0];
        for (const auto &interval: *repeated_intervals) {
            if (is_infinite_range(interval, *right_len)) {
                return true;
            }

            Value steps = ceil_div(
                target_interval.right_value.get_value() - interval.right_value.get_value(),
                *right_len);
            Interval new_interval = shift_right_by_periods(interval, *right_len, steps);
            if (Interval::inclusion(remain_interval, new_interval)) {
                return true;
            }
        }
        return false;
    }

    if (target_interval.right_value <= base_interval.right_value) {
        if (!left_period.has_value() || !left_len.has_value()) {
            return false;
        }

        vector<Interval> remain_intervals = Interval::diff(target_interval, vector<Interval>{intervals.front()});
        if (remain_intervals.size() != 1) {
            return false;
        }

        const vector<Interval> *repeated_intervals = find_repeated_intervals(left_period);
        if (repeated_intervals == nullptr) {
            return false;
        }

        const Interval &remain_interval = remain_intervals[0];
        for (const auto &interval: *repeated_intervals) {
            if (is_infinite_range(interval, *left_len)) {
                return true;
            }

            Value steps = ceil_div(
                TimePoint::abs(target_interval.right_value - interval.left_value).get_value(),
                *left_len);
            Interval new_interval = shift_left_by_periods(interval, *left_len, steps);
            if (Interval::inclusion(remain_interval, new_interval)) {
                return true;
            }
        }
        return false;
    }

    if (!left_period.has_value() || !left_len.has_value() ||
        !right_period.has_value() || !right_len.has_value()) {
        return false;
    }

    vector<Interval> remain_intervals = Interval::diff(target_interval, vector<Interval>{intervals.front()});
    if (remain_intervals.size() != 1) {
        return false;
    }

    const vector<Interval> *left_repeated_intervals = find_repeated_intervals(left_period);
    if (left_repeated_intervals == nullptr) {
        return false;
    }

    const Interval &left_remain_interval = remain_intervals[0];
    bool left_covered = false;
    for (const auto &interval: *left_repeated_intervals) {
        if (is_infinite_range(interval, *left_len)) {
            left_covered = true;
            break;
        }

        Value steps = ceil_div(
            TimePoint::abs(target_interval.left_value - interval.left_value).get_value(),
            *left_len);
        Interval new_interval = shift_left_by_periods(interval, *left_len, steps);
        if (Interval::inclusion(left_remain_interval, new_interval)) {
            left_covered = true;
            break;
        }
    }
    if (!left_covered) {
        return false;
    }

    remain_intervals = Interval::diff(target_interval, vector<Interval>{intervals.back()});
    if (remain_intervals.size() != 1) {
        return false;
    }

    const vector<Interval> *right_repeated_intervals = find_repeated_intervals(right_period);
    if (right_repeated_intervals == nullptr) {
        return false;
    }

    const Interval &right_remain_interval = remain_intervals[0];
    for (const auto &interval: *right_repeated_intervals) {
        if (is_infinite_range(interval, *right_len)) {
            return true;
        }

        Value steps = ceil_div(
            target_interval.right_value.get_value() - interval.right_value.get_value(),
            *right_len);
        Interval new_interval = shift_right_by_periods(interval, *right_len, steps);
        if (Interval::inclusion(right_remain_interval, new_interval)) {
            return true;
        }
    }

    return false;
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > origin_find_left_period(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    auto find_point_interval_index = [&](const Value &target) -> optional<size_t> {
        Interval needle(target, target, false, false);
        for (size_t idx = 0; idx < len_big_ruler_intervals; ++idx) {
            if (big_ruler_intervals[idx] == needle) {
                return idx;
            }
        }
        return nullopt;
    };

    for (int i = static_cast<int>(len_big_ruler_intervals) - 1; i >= 0; --i) {
        auto first = big_ruler_intervals[i];
        if (first.left_open) continue;

        Value key = first.left_value.get_value() - CR.w;
        auto second_index_opt = find_point_interval_index(key);
        if (!second_index_opt.has_value()) break;

        size_t second_index = *second_index_opt;
        vector<Interval> first_interval(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + i + 1
        );

        for (int k = i - 1; k >= 0; --k) {
            auto first2 = big_ruler_intervals[k];
            if (first2.left_open) continue;

            Value key2 = first2.left_value.get_value() - CR.w;
            auto second_index2_opt = find_point_interval_index(key2);
            if (!second_index2_opt.has_value()) break;

            size_t second_index2 = *second_index2_opt;
            vector<Interval> second_interval(
                big_ruler_intervals.begin() + second_index2,
                big_ruler_intervals.begin() + k + 1
            );

            if (has_same_pattern(second_interval, first_interval)
                && has_same_facts(first_interval, second_interval, D)) {
                /* ------------------------------------------
                 * construct left_period
                 * ------------------------------------------ */
                Value start_index = second_interval.front().left_value.get_value();
                Value end_index = first_interval.front().left_value.get_value();

                Interval left_period(start_index, end_index, false, true);

                /* ------------------------------------------
                 * build varrho_left_dict
                 * ------------------------------------------ */
                unordered_map<Interval, vector<string> > varrho_left_dict;

                for (const auto &[predicate, entity_map]: D) {
                    for (const auto &[entity, rulers]: entity_map) {
                        for (const auto &ruler: rulers) {
                            auto intersection = Interval::intersection(ruler, left_period);
                            if (intersection.has_value()) {
                                varrho_left_dict[*intersection].push_back(Atom(predicate, entity).to_string());
                            }
                        }
                    }
                }
                return {left_period, varrho_left_dict};
            }
        }
    }

    return {nullopt, nullopt};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }

    for (int i = static_cast<int>(len_big_ruler_intervals) - 1; i >= 0; --i) {
        auto first = big_ruler_intervals[i];
        if (first.left_open) continue;

        Value key = first.left_value.get_value() - CR.w;
        auto it2 = index_map.find(key);
        if (it2 == index_map.end()) break;

        size_t second_index = it2->second;
        vector<Interval> first_interval(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + i + 1
        );

        for (int k = i - 1; k >= 0; --k) {
            auto first2 = big_ruler_intervals[k];
            if (first2.left_open) continue;

            Value key2 = first2.left_value.get_value() - CR.w;
            auto it3 = index_map.find(key2);
            if (it3 == index_map.end()) break;

            size_t second_index2 = it3->second;
            vector<Interval> second_interval(
                big_ruler_intervals.begin() + second_index2,
                big_ruler_intervals.begin() + k + 1
            );

            if (has_same_pattern(second_interval, first_interval)
                && has_same_facts(first_interval, second_interval, D)) {
                /* ------------------------------------------
                 * construct left_period
                 * ------------------------------------------ */
                Value start_index = second_interval.front().left_value.get_value();
                Value end_index = first_interval.front().left_value.get_value();

                Interval left_period(start_index, end_index, false, true);

                /* ------------------------------------------
                 * build varrho_left_dict
                 * ------------------------------------------ */
                unordered_map<Interval, vector<string> > varrho_left_dict;

                for (const auto &[predicate, entity_map]: D) {
                    for (const auto &[entity, rulers]: entity_map) {
                        for (const auto &ruler: rulers) {
                            auto intersection = Interval::intersection(ruler, left_period);
                            if (intersection.has_value()) {
                                varrho_left_dict[*intersection].push_back(Atom(predicate, entity).to_string());
                            }
                        }
                    }
                }
                return {left_period, varrho_left_dict};
            }
        }
    }

    return {nullopt, nullopt};
}

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period(
//     const ConcurrentDataset &D, const Interval &left_interval_range, ConcurrentCanonicalRepresentation &CR) {
//     auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);
//
//     size_t len_big_ruler_intervals = big_ruler_intervals.size();
//
//     unordered_map<Value, size_t> index_map;
//     for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
//         auto interval = big_ruler_intervals[i];
//         if (interval.left_value == interval.right_value) {
//             index_map[interval.left_value.get_value()] = i;
//         }
//     }
//
//     for (int i = static_cast<int>(len_big_ruler_intervals) - 1; i >= 0; --i) {
//         auto first = big_ruler_intervals[i];
//         if (first.left_open) continue;
//
//         Value key = first.left_value.get_value() - CR.w;
//         auto it2 = index_map.find(key);
//         if (it2 == index_map.end()) break;
//
//         size_t second_index = it2->second;
//         vector<Interval> first_interval(
//             big_ruler_intervals.begin() + second_index,
//             big_ruler_intervals.begin() + i + 1
//         );
//
//         for (int k = i - 1; k >= 0; --k) {
//             auto first2 = big_ruler_intervals[k];
//             if (first2.left_open) continue;
//
//             Value key2 = first2.left_value.get_value() - CR.w;
//             auto it3 = index_map.find(key2);
//             if (it3 == index_map.end()) break;
//
//             size_t second_index2 = it3->second;
//             vector<Interval> second_interval(
//                 big_ruler_intervals.begin() + second_index2,
//                 big_ruler_intervals.begin() + k + 1
//             );
//
//             if (has_same_pattern(second_interval, first_interval)
//                 && has_same_facts(first_interval, second_interval, D)) {
//                 /* ------------------------------------------
//                  * construct left_period
//                  * ------------------------------------------ */
//                 Value start_index = second_interval.front().left_value.get_value();
//                 Value end_index = first_interval.front().left_value.get_value();
//
//                 Interval left_period(start_index, end_index, false, true);
//
//                 /* ------------------------------------------
//                  * build varrho_left_dict
//                  * ------------------------------------------ */
//                 unordered_map<Interval, vector<string> > varrho_left_dict;
//
//                 for (const auto &[predicate, entity_map]: D) {
//                     for (const auto &[entity, rulers]: entity_map) {
//                         for (const auto &ruler: rulers) {
//                             auto intersection = Interval::intersection(ruler, left_period);
//                             if (intersection.has_value()) {
//                                 varrho_left_dict[*intersection].push_back(Atom(predicate, entity).to_string());
//                             }
//                         }
//                     }
//                 }
//                 return {left_period, varrho_left_dict};
//             }
//         }
//     }
//
//     return {nullopt, nullopt};
// }

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_simplified(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }
    vector<Interval> first_interval;
    size_t first_interval_end;
    size_t i = 0;

    for (i = 0; i < len_big_ruler_intervals; ++i) {
        if (big_ruler_intervals[i].left_open) {
            continue;
        }
        Interval first = big_ruler_intervals[i];

        auto it2 = index_map.find(first.left_value.get_value() + CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }
        size_t second_index = it2->second;
        first_interval.assign(
            big_ruler_intervals.begin() + i,
            big_ruler_intervals.begin() + second_index + 1
        );
        first_interval_end = second_index;
        break;
    }

    bool period_found = false;
    size_t tmp_first_interval_end = first_interval_end;
    optional<size_t> tmp_second_interval_end;
    size_t k = 0;

    for (k = i + 1; k < len_big_ruler_intervals; ++k) {
        if (big_ruler_intervals[k].left_open) continue;

        Interval first = big_ruler_intervals[k];
        auto it = index_map.find(first.left_value.get_value() + CR.w);
        if (it == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it->second;

        vector<Interval> second_interval(
            big_ruler_intervals.begin() + k,
            big_ruler_intervals.begin() + second_index + 1
        );

        if (has_same_pattern(second_interval, first_interval) &&
            has_same_facts(first_interval, second_interval, D)) {
            period_found = true;
            tmp_second_interval_end = second_index;
            break;
        }
    }

    i = tmp_first_interval_end;
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }
    k = *tmp_second_interval_end;

    while (period_found) {
        ++i;
        ++k;

        if (i == len_big_ruler_intervals || k == len_big_ruler_intervals) {
            break;
        }

        vector<Interval> first_step_interval{
            big_ruler_intervals[i]
        };
        vector<Interval> second_step_interval{
            big_ruler_intervals[k]
        };

        if (has_same_pattern(second_step_interval, first_step_interval) &&
            has_same_facts(first_step_interval, second_step_interval, D)) {
            period_found = true;

            if (big_ruler_intervals[i].left_open) continue;
            if (big_ruler_intervals[k].left_open) continue;

            tmp_first_interval_end = i;
            tmp_second_interval_end = k;
        } else {
            period_found = false;
        }
    }

    // ---------- 构造返回结果 ----------
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }

    unordered_map<Interval, vector<string> > varrho_left_dict;

    auto it1 = index_map.find(
        big_ruler_intervals[tmp_first_interval_end].left_value.get_value() - CR.w
    );
    auto it2 = index_map.find(
        big_ruler_intervals[*tmp_second_interval_end].left_value.get_value() - CR.w
    );

    if (it1 == index_map.end() || it2 == index_map.end()) {
        return {nullopt, nullopt};
    }

    Value start_index = big_ruler_intervals[it1->second].right_value.get_value();
    Value end_index = big_ruler_intervals[it2->second].right_value.get_value();

    Interval left_period(start_index, end_index, false, true);

    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, rulers]: entity_map) {
            for (const auto &ruler: rulers) {
                auto intersection = Interval::intersection(ruler, left_period);
                if (intersection.has_value()) {
                    varrho_left_dict[*intersection].push_back(
                        Atom(predicate, entity).to_string()
                    );
                }
            }
        }
    }

    return {left_period, varrho_left_dict};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_kmp(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);
    auto ruler_signatures = build_ruler_interval_signatures(big_ruler_intervals, D);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }
    optional<pair<size_t, size_t> > first_interval_indices;
    size_t first_interval_end = 0;
    size_t i = 0;

    for (i = 0; i + 1 < len_big_ruler_intervals; ++i) {
        if (big_ruler_intervals[i].left_open) continue;

        Interval first = big_ruler_intervals[i];
        auto it = index_map.find(first.left_value.get_value() + CR.w);
        if (it == index_map.end()) {
            return {nullopt, nullopt};
        }

        first_interval_end = it->second;
        first_interval_indices = {i, first_interval_end};
        break;
    }

    if (!first_interval_indices.has_value()) {
        return {nullopt, nullopt};
    }

    auto is_ruler_equal = [&](size_t idx1, size_t idx2) -> bool {
        return ruler_signatures[idx1] == ruler_signatures[idx2];
    };

    // ---------- KMP 预处理 ----------
    size_t pattern_start = first_interval_indices->first;
    size_t pattern_end = first_interval_indices->second;
    size_t pattern_len = pattern_end - pattern_start + 1;

    vector<size_t> lps(pattern_len, 0);
    size_t length = 0;
    size_t x = 1;

    while (x < pattern_len) {
        if (is_ruler_equal(pattern_start + x, pattern_start + length)) {
            ++length;
            lps[x] = length;
            ++x;
        } else {
            if (length != 0) {
                length = lps[length - 1];
            } else {
                lps[x] = 0;
                ++x;
            }
        }
    }

    // ---------- KMP 搜索 ----------
    bool period_found = false;
    size_t tmp_first_interval_end = first_interval_end;
    optional<size_t> tmp_second_interval_end;

    size_t text_idx = pattern_start + 1;
    size_t pattern_idx = 0;

    while (text_idx < len_big_ruler_intervals) {
        if (is_ruler_equal(text_idx, pattern_start + pattern_idx)) {
            ++text_idx;
            ++pattern_idx;
        } else {
            if (pattern_idx != 0) {
                pattern_idx = lps[pattern_idx - 1];
            } else {
                ++text_idx;
            }
        }

        if (pattern_idx == pattern_len) {
            size_t match_start_idx = text_idx - pattern_len;
            if (!big_ruler_intervals[match_start_idx].left_open) {
                tmp_second_interval_end = text_idx - 1;
                period_found = true;
                break;
            }
            pattern_idx = lps[pattern_idx - 1];
        }
    }

    // ---------- 延展周期 ----------
    if (!period_found || !tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }

    i = tmp_first_interval_end;
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }
    size_t k = *tmp_second_interval_end;

    while (period_found) {
        ++i;
        ++k;

        if (i == len_big_ruler_intervals || k == len_big_ruler_intervals) {
            break;
        }

        if (ruler_signatures[i] == ruler_signatures[k]) {
            period_found = true;

            if (big_ruler_intervals[i].left_open) continue;
            if (big_ruler_intervals[k].left_open) continue;

            tmp_first_interval_end = i;
            tmp_second_interval_end = k;
        } else {
            period_found = false;
        }
    }

    // ---------- 构造返回结果 ----------
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }

    unordered_map<Interval, vector<string> > varrho_left_dict;

    auto it1 = index_map.find(
        big_ruler_intervals[tmp_first_interval_end].left_value.get_value() - CR.w
    );
    auto it2 = index_map.find(
        big_ruler_intervals[*tmp_second_interval_end].left_value.get_value() - CR.w
    );

    if (it1 == index_map.end() || it2 == index_map.end()) {
        return {nullopt, nullopt};
    }

    Value start_index = big_ruler_intervals[it1->second].right_value.get_value();
    Value end_index = big_ruler_intervals[it2->second].right_value.get_value();

    Interval left_period(start_index, end_index, false, true);

    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, rulers]: entity_map) {
            for (const auto &ruler: rulers) {
                auto intersection = Interval::intersection(ruler, left_period);
                if (intersection.has_value()) {
                    varrho_left_dict[*intersection].push_back(
                        Atom(predicate, entity).to_string()
                    );
                }
            }
        }
    }

    return {left_period, varrho_left_dict};
}

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > parallel_find_left_period_kmp(
//     const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR) {
//     auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);
//
//     size_t len_big_ruler_intervals = big_ruler_intervals.size();
//
//     unordered_map<Value, size_t> index_map;
//     for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
//         auto interval = big_ruler_intervals[i];
//         if (interval.left_value == interval.right_value) {
//             index_map[interval.left_value.get_value()] = i;
//         }
//     }
//     optional<pair<size_t, size_t> > first_interval_indices;
//     size_t first_interval_end = 0;
//     size_t i = 0;
//
//     for (i = 0; i + 1 < len_big_ruler_intervals; ++i) {
//         if (big_ruler_intervals[i].left_open) continue;
//
//         Interval first = big_ruler_intervals[i];
//         auto it = index_map.find(first.left_value.get_value() + CR.w);
//         if (it == index_map.end()) {
//             return {nullopt, nullopt};
//         }
//
//         first_interval_end = it->second;
//         first_interval_indices = {i, first_interval_end};
//         break;
//     }
//
//     if (!first_interval_indices.has_value()) {
//         return {nullopt, nullopt};
//     }
//
//     // ---------- is_ruler_equal ----------
//     auto is_ruler_equal = [&](size_t idx1, size_t idx2) -> bool {
//         vector<Interval> r1{big_ruler_intervals[idx1]};
//         vector<Interval> r2{big_ruler_intervals[idx2]};
//         return has_same_pattern(r1, r2) && has_same_facts(r1, r2, D);
//     };
//
//     // ---------- KMP 预处理 ----------
//     size_t pattern_start = first_interval_indices->first;
//     size_t pattern_end = first_interval_indices->second;
//     size_t pattern_len = pattern_end - pattern_start + 1;
//
//     vector<size_t> lps(pattern_len, 0);
//     size_t length = 0;
//     size_t x = 1;
//
//     while (x < pattern_len) {
//         if (is_ruler_equal(pattern_start + x, pattern_start + length)) {
//             ++length;
//             lps[x] = length;
//             ++x;
//         } else {
//             if (length != 0) {
//                 length = lps[length - 1];
//             } else {
//                 lps[x] = 0;
//                 ++x;
//             }
//         }
//     }
//
//     // ---------- Parallel KMP 搜索 ----------
//     bool period_found = false;
//     size_t tmp_first_interval_end = first_interval_end;
//     optional<size_t> tmp_second_interval_end;
//
//     const size_t search_start = pattern_start + 1;
//     if (search_start < len_big_ruler_intervals) {
//         const size_t searchable_len = len_big_ruler_intervals - search_start;
//         const size_t configured_threads = std::max<size_t>(1, meteor::get_configured_thread_count());
//         const size_t worker_count = std::min(configured_threads, searchable_len);
//         const size_t chunk_size = (searchable_len + worker_count - 1) / worker_count;
//
//         vector<optional<pair<size_t, size_t> > > worker_best_match(worker_count);
//         tbb::task_group tg;
//
//         for (size_t worker_id = 0; worker_id < worker_count; ++worker_id) {
//             tg.run([&, worker_id] {
//                 const size_t core_left = search_start + worker_id * chunk_size;
//                 if (core_left >= len_big_ruler_intervals) {
//                     return;
//                 }
//
//                 const size_t core_right = std::min(len_big_ruler_intervals - 1, core_left + chunk_size - 1);
//                 const size_t overlap = pattern_len - 1;
//                 const size_t extended_left = (core_left > overlap) ? (core_left - overlap) : search_start;
//                 const size_t extended_right = std::min(len_big_ruler_intervals - 1, core_right + overlap);
//
//                 size_t text_idx = extended_left;
//                 size_t pattern_idx = 0;
//
//                 while (text_idx <= extended_right) {
//                     if (is_ruler_equal(text_idx, pattern_start + pattern_idx)) {
//                         ++text_idx;
//                         ++pattern_idx;
//                     } else {
//                         if (pattern_idx != 0) {
//                             pattern_idx = lps[pattern_idx - 1];
//                         } else {
//                             ++text_idx;
//                         }
//                     }
//
//                     if (pattern_idx == pattern_len) {
//                         const size_t match_start = text_idx - pattern_len;
//                         const size_t match_end = text_idx - 1;
//
//                         // Each worker only claims matches whose start index falls in its core range.
//                         if (match_start >= core_left && match_start <= core_right &&
//                             !big_ruler_intervals[match_start].left_open) {
//                             worker_best_match[worker_id] = make_pair(match_start, match_end);
//                             break;
//                         }
//                         pattern_idx = lps[pattern_idx - 1];
//                     }
//                 }
//             });
//         }
//         tg.wait();
//
//         optional<pair<size_t, size_t> > best_match;
//         for (const auto &candidate: worker_best_match) {
//             if (!candidate.has_value()) {
//                 continue;
//             }
//             if (!best_match.has_value() || candidate->first < best_match->first) {
//                 best_match = candidate;
//             }
//         }
//
//         if (best_match.has_value()) {
//             period_found = true;
//             tmp_second_interval_end = best_match->second;
//         }
//     }
//
//     // ---------- 延展周期 ----------
//     if (!period_found || !tmp_second_interval_end.has_value()) {
//         return {nullopt, nullopt};
//     }
//
//     i = tmp_first_interval_end;
//     if (!tmp_second_interval_end.has_value()) {
//         return {nullopt, nullopt};
//     }
//     size_t k = *tmp_second_interval_end;
//
//     while (period_found) {
//         ++i;
//         ++k;
//
//         if (i == len_big_ruler_intervals || k == len_big_ruler_intervals) {
//             break;
//         }
//
//         vector<Interval> first_step_interval{
//             big_ruler_intervals[i]
//         };
//         vector<Interval> second_step_interval{
//             big_ruler_intervals[k]
//         };
//
//         if (has_same_pattern(second_step_interval, first_step_interval) &&
//             has_same_facts(first_step_interval, second_step_interval, D)) {
//             period_found = true;
//
//             if (big_ruler_intervals[i].left_open) continue;
//             if (big_ruler_intervals[k].left_open) continue;
//
//             tmp_first_interval_end = i;
//             tmp_second_interval_end = k;
//         } else {
//             period_found = false;
//         }
//     }
//
//     // ---------- 构造返回结果 ----------
//     if (!tmp_second_interval_end.has_value()) {
//         return {nullopt, nullopt};
//     }
//
//     unordered_map<Interval, vector<string> > varrho_left_dict;
//
//     auto it1 = index_map.find(
//         big_ruler_intervals[tmp_first_interval_end].left_value.get_value() - CR.w
//     );
//     auto it2 = index_map.find(
//         big_ruler_intervals[*tmp_second_interval_end].left_value.get_value() - CR.w
//     );
//
//     if (it1 == index_map.end() || it2 == index_map.end()) {
//         return {nullopt, nullopt};
//     }
//
//     Value start_index = big_ruler_intervals[it1->second].right_value.get_value();
//     Value end_index = big_ruler_intervals[it2->second].right_value.get_value();
//
//     Interval left_period(start_index, end_index, false, true);
//
//     for (const auto &[predicate, entity_map]: D) {
//         for (const auto &[entity, rulers]: entity_map) {
//             for (const auto &ruler: rulers) {
//                 auto intersection = Interval::intersection(ruler, left_period);
//                 if (intersection.has_value()) {
//                     varrho_left_dict[*intersection].push_back(
//                         Atom(predicate, entity).to_string()
//                     );
//                 }
//             }
//         }
//     }
//
//     return {left_period, varrho_left_dict};
// }

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_kmp(
    const ConcurrentDataset &D, const Interval &left_interval_range, ConcurrentCanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_left_ruler_intervals(left_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }
    optional<pair<size_t, size_t> > first_interval_indices;
    size_t first_interval_end = 0;
    size_t i = 0;

    for (i = 0; i + 1 < len_big_ruler_intervals; ++i) {
        if (big_ruler_intervals[i].left_open) continue;

        Interval first = big_ruler_intervals[i];
        auto it = index_map.find(first.left_value.get_value() + CR.w);
        if (it == index_map.end()) {
            return {nullopt, nullopt};
        }

        first_interval_end = it->second;
        first_interval_indices = {i, first_interval_end};
        break;
    }

    if (!first_interval_indices.has_value()) {
        return {nullopt, nullopt};
    }

    // ---------- is_ruler_equal ----------
    auto is_ruler_equal = [&](size_t idx1, size_t idx2) -> bool {
        vector<Interval> r1{big_ruler_intervals[idx1]};
        vector<Interval> r2{big_ruler_intervals[idx2]};
        return has_same_pattern(r1, r2) && has_same_facts(r1, r2, D);
    };

    // ---------- KMP 预处理 ----------
    size_t pattern_start = first_interval_indices->first;
    size_t pattern_end = first_interval_indices->second;
    size_t pattern_len = pattern_end - pattern_start + 1;

    vector<size_t> lps(pattern_len, 0);
    size_t length = 0;
    size_t x = 1;

    while (x < pattern_len) {
        if (is_ruler_equal(pattern_start + x, pattern_start + length)) {
            ++length;
            lps[x] = length;
            ++x;
        } else {
            if (length != 0) {
                length = lps[length - 1];
            } else {
                lps[x] = 0;
                ++x;
            }
        }
    }

    // ---------- KMP 搜索 ----------
    bool period_found = false;
    size_t tmp_first_interval_end = first_interval_end;
    optional<size_t> tmp_second_interval_end;

    size_t text_idx = pattern_start + 1;
    size_t pattern_idx = 0;

    while (text_idx < len_big_ruler_intervals) {
        if (is_ruler_equal(text_idx, pattern_start + pattern_idx)) {
            ++text_idx;
            ++pattern_idx;
        } else {
            if (pattern_idx != 0) {
                pattern_idx = lps[pattern_idx - 1];
            } else {
                ++text_idx;
            }
        }

        if (pattern_idx == pattern_len) {
            size_t match_start_idx = text_idx - pattern_len;
            if (!big_ruler_intervals[match_start_idx].left_open) {
                tmp_second_interval_end = text_idx - 1;
                period_found = true;
                break;
            }
            pattern_idx = lps[pattern_idx - 1];
        }
    }

    // ---------- 延展周期 ----------
    if (!period_found || !tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }

    i = tmp_first_interval_end;
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }
    size_t k = *tmp_second_interval_end;

    while (period_found) {
        ++i;
        ++k;

        if (i == len_big_ruler_intervals || k == len_big_ruler_intervals) {
            break;
        }

        vector<Interval> first_step_interval{
            big_ruler_intervals[i]
        };
        vector<Interval> second_step_interval{
            big_ruler_intervals[k]
        };

        if (has_same_pattern(second_step_interval, first_step_interval) &&
            has_same_facts(first_step_interval, second_step_interval, D)) {
            period_found = true;

            if (big_ruler_intervals[i].left_open) continue;
            if (big_ruler_intervals[k].left_open) continue;

            tmp_first_interval_end = i;
            tmp_second_interval_end = k;
        } else {
            period_found = false;
        }
    }

    // ---------- 构造返回结果 ----------
    if (!tmp_second_interval_end.has_value()) {
        return {nullopt, nullopt};
    }

    unordered_map<Interval, vector<string> > varrho_left_dict;

    auto it1 = index_map.find(
        big_ruler_intervals[tmp_first_interval_end].left_value.get_value() - CR.w
    );
    auto it2 = index_map.find(
        big_ruler_intervals[*tmp_second_interval_end].left_value.get_value() - CR.w
    );

    if (it1 == index_map.end() || it2 == index_map.end()) {
        return {nullopt, nullopt};
    }

    Value start_index = big_ruler_intervals[it1->second].right_value.get_value();
    Value end_index = big_ruler_intervals[it2->second].right_value.get_value();

    Interval left_period(start_index, end_index, false, true);

    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, rulers]: entity_map) {
            for (const auto &ruler: rulers) {
                auto intersection = Interval::intersection(ruler, left_period);
                if (intersection.has_value()) {
                    varrho_left_dict[*intersection].push_back(
                        Atom(predicate, entity).to_string()
                    );
                }
            }
        }
    }

    return {left_period, varrho_left_dict};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > origin_find_right_period(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    auto find_point_interval_index = [&](const Value &target) -> optional<size_t> {
        Interval needle(target, target, false, false);
        for (size_t idx = 0; idx < len_big_ruler_intervals; ++idx) {
            if (big_ruler_intervals[idx] == needle) {
                return idx;
            }
        }
        return nullopt;
    };

    for (size_t i = 0; i + 1 < len_big_ruler_intervals; ++i) {
        if (big_ruler_intervals[i].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[i];
        auto second_index_opt = find_point_interval_index(first.left_value.get_value() + CR.w);
        if (!second_index_opt.has_value()) {
            break;
        }

        size_t second_index = *second_index_opt;

        // first_interval:[x,x]...[x+CR.w,x+CR.w]
        vector<Interval> first_interval(
            big_ruler_intervals.begin() + i,
            big_ruler_intervals.begin() + second_index + 1
        );

        for (size_t k = i + 1; k < len_big_ruler_intervals; ++k) {
            if (big_ruler_intervals[k].left_open) {
                continue;
            }

            Interval first_k = big_ruler_intervals[k];
            auto second_index_k_opt = find_point_interval_index(first_k.left_value.get_value() + CR.w);
            if (!second_index_k_opt.has_value()) {
                break;
            }

            size_t second_index_k = *second_index_k_opt;

            // second_interval:[y,y]...[y+CR.w,y+CR.w], y > x
            vector<Interval> second_interval(
                big_ruler_intervals.begin() + k,
                big_ruler_intervals.begin() + second_index_k + 1
            );

            if (has_same_pattern(second_interval, first_interval) &&
                has_same_facts(first_interval, second_interval, D)) {
                unordered_map<Interval, vector<string> > varrho_right_dict;

                Value start_index = first_interval.back().right_value.get_value();
                Value end_index = second_interval.back().right_value.get_value();
                Interval right_period(start_index, end_index, true, false);

                for (const auto &[predicate, entity_map]: D) {
                    for (const auto &[entity, rulers]: entity_map) {
                        for (const auto &ruler: rulers) {
                            auto intersection = Interval::intersection(ruler, right_period);
                            if (intersection.has_value()) {
                                varrho_right_dict[*intersection].push_back(
                                    Atom(predicate, entity).to_string()
                                );
                            }
                        }
                    }
                }
                return {right_period, varrho_right_dict};
            }
        }
    }

    return {nullopt, nullopt};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR) {
    // cout << "find_period_range" << right_interval_range.to_string() << endl;
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }

    for (size_t i = 0; i + 1 < len_big_ruler_intervals; ++i) {
        if (big_ruler_intervals[i].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[i];
        auto it_second = index_map.find(first.left_value.get_value() + CR.w);
        if (it_second == index_map.end()) {
            break;
        }

        size_t second_index = it_second->second;

        // first_interval = [x,x] ... [x+w,x+w]
        vector<Interval> first_interval(
            big_ruler_intervals.begin() + i,
            big_ruler_intervals.begin() + second_index + 1
        );

        // 从后续区间开始找
        for (size_t k = i + 1; k < len_big_ruler_intervals; ++k) {
            if (big_ruler_intervals[k].left_open) {
                continue;
            }

            Interval first_k = big_ruler_intervals[k];
            auto it_second_k = index_map.find(first_k.left_value.get_value() + CR.w);
            if (it_second_k == index_map.end()) {
                break;
            }

            size_t second_index_k = it_second_k->second;

            // second_interval = [y,y] ... [y+w,y+w]
            vector<Interval> second_interval(
                big_ruler_intervals.begin() + k,
                big_ruler_intervals.begin() + second_index_k + 1
            );

            if (has_same_pattern(second_interval, first_interval) &&
                has_same_facts(first_interval, second_interval, D)) {
                unordered_map<Interval, vector<string> > varrho_right_dict;

                Value start_index = first_interval.back().right_value.get_value();
                Value end_index = second_interval.back().right_value.get_value();
                Interval right_period(start_index, end_index, true, false);

                for (const auto &[predicate, entity_map]: D) {
                    for (const auto &[entity, rulers]: entity_map) {
                        for (const auto &ruler: rulers) {
                            auto intersection =
                                    Interval::intersection(ruler, right_period);
                            if (intersection.has_value()) {
                                varrho_right_dict[*intersection].push_back(
                                    Atom(predicate, entity).to_string()
                                );
                            }
                        }
                    }
                }
                return {right_period, varrho_right_dict};
            }
        }
    }

    return {nullopt, nullopt};
}

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period(
//     const ConcurrentDataset &D, const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR) {
//     auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);
//
//     size_t len_big_ruler_intervals = big_ruler_intervals.size();
//
//     unordered_map<Value, size_t> index_map;
//     for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
//         auto interval = big_ruler_intervals[i];
//         if (interval.left_value == interval.right_value) {
//             index_map[interval.left_value.get_value()] = i;
//         }
//     }
//
//     for (size_t i = 0; i + 1 < len_big_ruler_intervals; ++i) {
//         if (big_ruler_intervals[i].left_open) {
//             continue;
//         }
//
//         Interval first = big_ruler_intervals[i];
//         auto it_second = index_map.find(first.left_value.get_value() + CR.w);
//         if (it_second == index_map.end()) {
//             break;
//         }
//
//         size_t second_index = it_second->second;
//
//         // first_interval = [x,x] ... [x+w,x+w]
//         vector<Interval> first_interval(
//             big_ruler_intervals.begin() + i,
//             big_ruler_intervals.begin() + second_index + 1
//         );
//
//         // 从后续区间开始找
//         for (size_t k = i + 1; k < len_big_ruler_intervals; ++k) {
//             if (big_ruler_intervals[k].left_open) {
//                 continue;
//             }
//
//             Interval first_k = big_ruler_intervals[k];
//             auto it_second_k = index_map.find(first_k.left_value.get_value() + CR.w);
//             if (it_second_k == index_map.end()) {
//                 break;
//             }
//
//             size_t second_index_k = it_second_k->second;
//
//             // second_interval = [y,y] ... [y+w,y+w]
//             vector<Interval> second_interval(
//                 big_ruler_intervals.begin() + k,
//                 big_ruler_intervals.begin() + second_index_k + 1
//             );
//
//             if (has_same_pattern(second_interval, first_interval) &&
//                 has_same_facts(first_interval, second_interval, D)) {
//                 unordered_map<Interval, vector<string> > varrho_right_dict;
//
//                 Value start_index = first_interval.back().right_value.get_value();
//                 Value end_index = second_interval.back().right_value.get_value();
//                 Interval right_period(start_index, end_index, true, false);
//
//                 for (const auto &[predicate, entity_map]: D) {
//                     for (const auto &[entity, rulers]: entity_map) {
//                         for (const auto &ruler: rulers) {
//                             auto intersection =
//                                     Interval::intersection(ruler, right_period);
//                             if (intersection.has_value()) {
//                                 varrho_right_dict[*intersection].push_back(
//                                     Atom(predicate, entity).to_string()
//                                 );
//                             }
//                         }
//                     }
//                 }
//                 return {right_period, varrho_right_dict};
//             }
//         }
//     }
//
//     return {nullopt, nullopt};
// }

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_simplified(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }

    vector<Interval> first_interval;
    optional<size_t> first_interval_begin;

    ssize_t i = -1;
    ssize_t k = -1;

    // 从右向左找第一个完整窗口
    for (ssize_t idx = static_cast<ssize_t>(len_big_ruler_intervals) - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        first_interval.assign(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );
        first_interval_begin = second_index;
        i = idx;
        break;
    }

    if (!first_interval_begin.has_value()) {
        return {nullopt, nullopt};
    }

    bool period_found = false;
    size_t tmp_first_interval_begin = *first_interval_begin;
    optional<size_t> tmp_second_interval_begin;

    // 找第二个周期窗口
    for (ssize_t idx = i - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        vector<Interval> second_interval(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );

        if (has_same_pattern(second_interval, first_interval) &&
            has_same_facts(first_interval, second_interval, D)) {
            period_found = true;
            tmp_second_interval_begin = second_index;
            k = idx;
            break;
        }
    }

    // 向左逐步扩展
    i = static_cast<ssize_t>(tmp_first_interval_begin);
    k = tmp_second_interval_begin.has_value() ? static_cast<ssize_t>(*tmp_second_interval_begin) : -1;

    while (period_found) {
        --i;
        --k;
        if (i < 0 || k < 0) {
            break;
        }

        vector<Interval> first_step_interval{big_ruler_intervals[i]};
        vector<Interval> second_step_interval{big_ruler_intervals[k]};

        if (has_same_pattern(second_step_interval, first_step_interval) &&
            has_same_facts(first_step_interval, second_step_interval, D)) {
            period_found = true;

            if (big_ruler_intervals[i].left_open ||
                big_ruler_intervals[k].left_open) {
                continue;
            }

            tmp_first_interval_begin = static_cast<size_t>(i);
            tmp_second_interval_begin = static_cast<size_t>(k);
        } else {
            period_found = false;
        }
    }

    if (tmp_second_interval_begin.has_value()) {
        unordered_map<Interval, vector<string> > varrho_right_dict;

        auto it_end1 = index_map.find(
            big_ruler_intervals[tmp_first_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end1 == index_map.end()) {
            return {nullopt, nullopt};
        }

        auto it_end2 = index_map.find(
            big_ruler_intervals[*tmp_second_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        Value start_index = big_ruler_intervals[it_end2->second].left_value.get_value();
        Value end_index = big_ruler_intervals[it_end1->second].left_value.get_value();

        Interval right_period(start_index, end_index, true, false);

        for (const auto &[predicate, entity_map]: D) {
            for (const auto &[entity, rulers]: entity_map) {
                for (const auto &ruler: rulers) {
                    auto intersection =
                            Interval::intersection(ruler, right_period);
                    if (intersection.has_value()) {
                        varrho_right_dict[*intersection].push_back(
                            Atom(predicate, entity).to_string()
                        );
                    }
                }
            }
        }

        return {right_period, varrho_right_dict};
    }

    return {nullopt, nullopt};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_simplified(
    const ConcurrentDataset &D, const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR) {
    // cout << "find_period_range" << right_interval_range.to_string() << endl;
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }

    vector<Interval> first_interval;
    optional<size_t> first_interval_begin;

    ssize_t i = -1;
    ssize_t k = -1;

    // 从右向左找第一个完整窗口
    for (ssize_t idx = static_cast<ssize_t>(len_big_ruler_intervals) - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        first_interval.assign(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );
        first_interval_begin = second_index;
        i = idx;
        break;
    }

    if (!first_interval_begin.has_value()) {
        return {nullopt, nullopt};
    }

    bool period_found = false;
    size_t tmp_first_interval_begin = *first_interval_begin;
    optional<size_t> tmp_second_interval_begin;

    // 找第二个周期窗口
    for (ssize_t idx = i - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        vector<Interval> second_interval(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );

        if (has_same_pattern(second_interval, first_interval) &&
            has_same_facts(first_interval, second_interval, D)) {
            period_found = true;
            tmp_second_interval_begin = second_index;
            k = idx;
            break;
        }
    }

    // // 向左逐步扩展
    // i = static_cast<ssize_t>(tmp_first_interval_begin);
    // k = tmp_second_interval_begin.has_value() ? static_cast<ssize_t>(*tmp_second_interval_begin) : -1;
    //
    // while (period_found) {
    //     --i;
    //     --k;
    //     if (i < 0 || k < 0) {
    //         break;
    //     }
    //
    //     vector<Interval> first_step_interval{big_ruler_intervals[i]};
    //     vector<Interval> second_step_interval{big_ruler_intervals[k]};
    //
    //     if (has_same_pattern(second_step_interval, first_step_interval) &&
    //         has_same_facts(first_step_interval, second_step_interval, D)) {
    //         period_found = true;
    //
    //         if (big_ruler_intervals[i].left_open ||
    //             big_ruler_intervals[k].left_open) {
    //             continue;
    //         }
    //
    //         tmp_first_interval_begin = static_cast<size_t>(i);
    //         tmp_second_interval_begin = static_cast<size_t>(k);
    //     } else {
    //         period_found = false;
    //     }
    // }

    if (tmp_second_interval_begin.has_value()) {
        unordered_map<Interval, vector<string> > varrho_right_dict;

        auto it_end1 = index_map.find(
            big_ruler_intervals[tmp_first_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end1 == index_map.end()) {
            return {nullopt, nullopt};
        }

        auto it_end2 = index_map.find(
            big_ruler_intervals[*tmp_second_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        Value start_index = big_ruler_intervals[it_end2->second].left_value.get_value();
        Value end_index = big_ruler_intervals[it_end1->second].left_value.get_value();

        Interval right_period(start_index, end_index, true, false);

        for (const auto &[predicate, entity_map]: D) {
            for (const auto &[entity, rulers]: entity_map) {
                for (const auto &ruler: rulers) {
                    auto intersection =
                            Interval::intersection(ruler, right_period);
                    if (intersection.has_value()) {
                        varrho_right_dict[*intersection].push_back(
                            Atom(predicate, entity).to_string()
                        );
                    }
                }
            }
        }

        return {right_period, varrho_right_dict};
    }

    return {nullopt, nullopt};
}

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_kmp(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR) {
    using LocalClock = std::chrono::steady_clock;
    auto local_ns_to_ms = [](long long ns) -> double {
        return static_cast<double>(ns) / 1'000'000.0;
    };
    auto local_elapsed_ns = [](const LocalClock::time_point &start, const LocalClock::time_point &end) -> long long {
        return std::chrono::duration_cast<std::chrono::nanoseconds>(end - start).count();
    };

    // auto print_profile = [&](long long build_rulers_ns,
    //                          long long build_signatures_ns,
    //                          long long find_first_window_ns,
    //                          long long build_lps_ns,
    //                          long long kmp_search_ns,
    //                          long long extend_left_ns,
    //                          long long build_result_ns,
    //                          const LocalClock::time_point &total_start,
    //                          bool found) {
    //     long long total_ns = local_elapsed_ns(total_start, LocalClock::now());
    //     std::cout << "[find_right_period_kmp] "
    //               << "build_rulers_ms=" << local_ns_to_ms(build_rulers_ns)
    //               << " build_signatures_ms=" << local_ns_to_ms(build_signatures_ns)
    //               << " find_first_window_ms=" << local_ns_to_ms(find_first_window_ns)
    //               << " build_lps_ms=" << local_ns_to_ms(build_lps_ns)
    //               << " kmp_search_ms=" << local_ns_to_ms(kmp_search_ns)
    //               << " extend_left_ms=" << local_ns_to_ms(extend_left_ns)
    //               << " build_result_ms=" << local_ns_to_ms(build_result_ns)
    //               << " total_ms=" << local_ns_to_ms(total_ns)
    //               << " found=" << (found ? "true" : "false")
    //               << std::endl;
    // };

    long long build_rulers_ns = 0;
    long long build_signatures_ns = 0;
    long long find_first_window_ns = 0;
    long long build_lps_ns = 0;
    long long kmp_search_ns = 0;
    long long extend_left_ns = 0;
    long long build_result_ns = 0;
    LocalClock::time_point total_start = LocalClock::now();

    LocalClock::time_point build_rulers_start = LocalClock::now();
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }
    build_rulers_ns = local_elapsed_ns(build_rulers_start, LocalClock::now());
    LocalClock::time_point build_signatures_start = LocalClock::now();
    auto ruler_signatures = build_ruler_interval_signatures(big_ruler_intervals, D);
    build_signatures_ns = local_elapsed_ns(build_signatures_start, LocalClock::now());

    vector<Interval> first_interval;
    optional<pair<size_t, size_t> > first_interval_indices;
    optional<size_t> first_interval_begin;

    ssize_t i = -1;

    LocalClock::time_point find_first_window_start = LocalClock::now();
    for (ssize_t idx = static_cast<ssize_t>(len_big_ruler_intervals) - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            find_first_window_ns = local_elapsed_ns(find_first_window_start, LocalClock::now());
            // print_profile(build_rulers_ns, build_signatures_ns, find_first_window_ns, build_lps_ns, kmp_search_ns,
            //               extend_left_ns,
            //               build_result_ns, total_start, false);
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        first_interval.assign(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );
        first_interval_begin = second_index;
        first_interval_indices = {second_index, static_cast<size_t>(idx)};
        i = idx;
        break;
    }
    find_first_window_ns = local_elapsed_ns(find_first_window_start, LocalClock::now());

    if (!first_interval_indices.has_value()) {
        // print_profile(build_rulers_ns, build_signatures_ns, find_first_window_ns, build_lps_ns, kmp_search_ns,
        //               extend_left_ns,
        //               build_result_ns, total_start, false);
        return {nullopt, nullopt};
    }

    auto is_ruler_equal = [&](size_t idx1, size_t idx2) {
        return ruler_signatures[idx1] == ruler_signatures[idx2];
    };

    size_t pattern_end = first_interval_indices->first;
    size_t pattern_start = first_interval_indices->second;
    size_t pattern_len = pattern_start - pattern_end + 1;

    vector<size_t> lps(pattern_len, 0);
    size_t length = 0;
    size_t x = 1;

    LocalClock::time_point build_lps_start = LocalClock::now();
    while (x < pattern_len) {
        if (is_ruler_equal(pattern_start - x, pattern_start - length)) {
            ++length;
            lps[x] = length;
            ++x;
        } else {
            if (length != 0) {
                length = lps[length - 1];
            } else {
                lps[x] = 0;
                ++x;
            }
        }
    }
    build_lps_ns = local_elapsed_ns(build_lps_start, LocalClock::now());

    bool period_found = false;
    size_t tmp_first_interval_begin = *first_interval_begin;
    optional<size_t> tmp_second_interval_begin;

    ssize_t text_idx = static_cast<ssize_t>(pattern_start) - 1;
    size_t pattern_idx = 0;

    LocalClock::time_point kmp_search_start = LocalClock::now();
    while (text_idx >= 0) {
        if (is_ruler_equal(static_cast<size_t>(text_idx), pattern_start - pattern_idx)) {
            --text_idx;
            ++pattern_idx;
        } else {
            if (pattern_idx != 0) {
                pattern_idx = lps[pattern_idx - 1];
            } else {
                --text_idx;
            }
        }

        if (pattern_idx == pattern_len) {
            size_t match_start_idx = text_idx + pattern_len;
            tmp_second_interval_begin = static_cast<size_t>(text_idx + 1);

            if (!big_ruler_intervals[match_start_idx].left_open) {
                period_found = true;
                break;
            }
            pattern_idx = lps[pattern_idx - 1];
        }
    }
    kmp_search_ns = local_elapsed_ns(kmp_search_start, LocalClock::now());

    ssize_t ii = static_cast<ssize_t>(tmp_first_interval_begin);
    ssize_t kk = tmp_second_interval_begin.has_value()
                     ? static_cast<ssize_t>(*tmp_second_interval_begin)
                     : -1;

    LocalClock::time_point extend_left_start = LocalClock::now();
    while (period_found) {
        --ii;
        --kk;
        if (ii < 0 || kk < 0) {
            break;
        }

        if (ruler_signatures[ii] == ruler_signatures[kk]) {
            if (!big_ruler_intervals[ii].left_open &&
                !big_ruler_intervals[kk].left_open) {
                tmp_first_interval_begin = static_cast<size_t>(ii);
                tmp_second_interval_begin = static_cast<size_t>(kk);
            }
        } else {
            break;
        }
    }
    extend_left_ns = local_elapsed_ns(extend_left_start, LocalClock::now());

    LocalClock::time_point build_result_start = LocalClock::now();
    if (tmp_second_interval_begin.has_value()) {
        unordered_map<Interval, vector<string> > varrho_right_dict;

        auto it_end1 = index_map.find(
            big_ruler_intervals[tmp_first_interval_begin].right_value.get_value() + CR.w
        );
        auto it_end2 = index_map.find(
            big_ruler_intervals[*tmp_second_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end1 == index_map.end() || it_end2 == index_map.end()) {
            build_result_ns = local_elapsed_ns(build_result_start, LocalClock::now());
            // print_profile(build_rulers_ns, build_signatures_ns, find_first_window_ns, build_lps_ns, kmp_search_ns,
            //               extend_left_ns,
            //               build_result_ns, total_start, false);
            return {nullopt, nullopt};
        }

        Value start_index = big_ruler_intervals[it_end2->second].left_value.get_value();
        Value end_index = big_ruler_intervals[it_end1->second].left_value.get_value();
        Interval right_period(start_index, end_index, true, false);

        for (const auto &[predicate, entity_map]: D) {
            for (const auto &[entity, rulers]: entity_map) {
                for (const auto &ruler: rulers) {
                    auto inter = Interval::intersection(ruler, right_period);
                    if (inter.has_value()) {
                        varrho_right_dict[*inter].push_back(
                            Atom(predicate, entity).to_string()
                        );
                    }
                }
            }
        }
        build_result_ns = local_elapsed_ns(build_result_start, LocalClock::now());
        // print_profile(build_rulers_ns, build_signatures_ns, find_first_window_ns, build_lps_ns, kmp_search_ns,
        //               extend_left_ns,
        //               build_result_ns, total_start, true);
        return {right_period, varrho_right_dict};
    }

    build_result_ns = local_elapsed_ns(build_result_start, LocalClock::now());
    // print_profile(build_rulers_ns, build_signatures_ns, find_first_window_ns, build_lps_ns, kmp_search_ns,
    //               extend_left_ns,
    //               build_result_ns, total_start, false);
    return {nullopt, nullopt};
}

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > parallel_find_right_period_kmp(
//     const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR) {
//     auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);
//
//     size_t len_big_ruler_intervals = big_ruler_intervals.size();
//
//     unordered_map<Value, size_t> index_map;
//     for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
//         auto interval = big_ruler_intervals[i];
//         if (interval.left_value == interval.right_value) {
//             index_map[interval.left_value.get_value()] = i;
//         }
//     }
//
//     vector<Interval> first_interval;
//     optional<pair<size_t, size_t> > first_interval_indices;
//     optional<size_t> first_interval_begin;
//
//     ssize_t i = -1;
//
//     /* 找第一个完整窗口（从右向左） */
//     for (ssize_t idx = static_cast<ssize_t>(len_big_ruler_intervals) - 1; idx >= 0; --idx) {
//         if (big_ruler_intervals[idx].left_open) {
//             continue;
//         }
//
//         Interval first = big_ruler_intervals[idx];
//         auto it2 = index_map.find(first.left_value.get_value() - CR.w);
//         if (it2 == index_map.end()) {
//             return {nullopt, nullopt};
//         }
//
//         size_t second_index = it2->second;
//         first_interval.assign(
//             big_ruler_intervals.begin() + second_index,
//             big_ruler_intervals.begin() + idx + 1
//         );
//         first_interval_begin = second_index;
//         first_interval_indices = {second_index, static_cast<size_t>(idx)};
//         i = idx;
//         break;
//     }
//
//     if (!first_interval_indices.has_value()) {
//         return {nullopt, nullopt};
//     }
//
//     /* is_ruler_equal */
//     auto is_ruler_equal = [&](size_t idx1, size_t idx2) {
//         vector<Interval> r1{big_ruler_intervals[idx1]};
//         vector<Interval> r2{big_ruler_intervals[idx2]};
//         return has_same_pattern(r1, r2) &&
//                has_same_facts(r1, r2, D);
//     };
//
//     /* ---------- KMP LPS ---------- */
//     size_t pattern_end = first_interval_indices->first;
//     size_t pattern_start = first_interval_indices->second;
//     size_t pattern_len = pattern_start - pattern_end + 1;
//
//     vector<size_t> lps(pattern_len, 0);
//     size_t length = 0;
//     size_t x = 1;
//
//     while (x < pattern_len) {
//         if (is_ruler_equal(pattern_start - x, pattern_start - length)) {
//             ++length;
//             lps[x] = length;
//             ++x;
//         } else {
//             if (length != 0) {
//                 length = lps[length - 1];
//             } else {
//                 lps[x] = 0;
//                 ++x;
//             }
//         }
//     }
//
//     /* ---------- Parallel KMP Search ---------- */
//     bool period_found = false;
//     size_t tmp_first_interval_begin = *first_interval_begin;
//     optional<size_t> tmp_second_interval_begin;
//
//     if (pattern_start > 0) {
//         const size_t configured_threads = std::max<size_t>(1, meteor::get_configured_thread_count());
//         const size_t worker_count = std::min(configured_threads, pattern_start);
//         const size_t chunk_size = (pattern_start + worker_count - 1) / worker_count;
//
//         vector<optional<pair<size_t, size_t> > > worker_best_match(worker_count);
//         tbb::task_group tg;
//
//         for (size_t worker_id = 0; worker_id < worker_count; ++worker_id) {
//             tg.run([&, worker_id] {
//                 const size_t core_left = worker_id * chunk_size;
//                 if (core_left >= pattern_start) {
//                     return;
//                 }
//
//                 const size_t core_right = std::min(pattern_start - 1, core_left + chunk_size - 1);
//                 const size_t overlap = pattern_len - 1;
//                 const size_t extended_left = (core_left > overlap) ? (core_left - overlap) : 0;
//
//                 ssize_t text_idx = static_cast<ssize_t>(core_right);
//                 const ssize_t stop_idx = static_cast<ssize_t>(extended_left);
//                 size_t pattern_idx = 0;
//
//                 while (text_idx >= stop_idx) {
//                     if (is_ruler_equal(static_cast<size_t>(text_idx), pattern_start - pattern_idx)) {
//                         --text_idx;
//                         ++pattern_idx;
//                     } else {
//                         if (pattern_idx != 0) {
//                             pattern_idx = lps[pattern_idx - 1];
//                         } else {
//                             --text_idx;
//                         }
//                     }
//
//                     if (pattern_idx == pattern_len) {
//                         const size_t match_right = static_cast<size_t>(text_idx + pattern_len);
//                         const size_t match_left = static_cast<size_t>(text_idx + 1);
//
//                         // Each thread only accepts matches whose right boundary belongs to its core range.
//                         if (match_right >= core_left && match_right <= core_right &&
//                             !big_ruler_intervals[match_right].left_open) {
//                             worker_best_match[worker_id] = make_pair(match_right, match_left);
//                             break;
//                         }
//                         pattern_idx = lps[pattern_idx - 1];
//                     }
//                 }
//             });
//         }
//         tg.wait();
//
//         optional<pair<size_t, size_t> > best_match;
//         for (const auto &candidate: worker_best_match) {
//             if (!candidate.has_value()) {
//                 continue;
//             }
//             if (!best_match.has_value() || candidate->first > best_match->first) {
//                 best_match = candidate;
//             }
//         }
//
//         if (best_match.has_value()) {
//             period_found = true;
//             tmp_second_interval_begin = best_match->second;
//         }
//     }
//
//     /* ---------- 向左逐步扩展 ---------- */
//     ssize_t ii = static_cast<ssize_t>(tmp_first_interval_begin);
//     ssize_t kk = tmp_second_interval_begin.has_value()
//                      ? static_cast<ssize_t>(*tmp_second_interval_begin)
//                      : -1;
//
//     while (period_found) {
//         --ii;
//         --kk;
//         if (ii < 0 || kk < 0) {
//             break;
//         }
//
//         vector<Interval> first_step{big_ruler_intervals[ii]};
//         vector<Interval> second_step{big_ruler_intervals[kk]};
//
//         if (has_same_pattern(second_step, first_step) &&
//             has_same_facts(first_step, second_step, D)) {
//             if (!big_ruler_intervals[ii].left_open &&
//                 !big_ruler_intervals[kk].left_open) {
//                 tmp_first_interval_begin = static_cast<size_t>(ii);
//                 tmp_second_interval_begin = static_cast<size_t>(kk);
//             }
//         } else {
//             break;
//         }
//     }
//
//     /* ---------- 构造结果 ---------- */
//     if (tmp_second_interval_begin.has_value()) {
//         unordered_map<Interval, vector<string> > varrho_right_dict;
//
//         auto it_end1 = index_map.find(
//             big_ruler_intervals[tmp_first_interval_begin].right_value.get_value() + CR.w
//         );
//         auto it_end2 = index_map.find(
//             big_ruler_intervals[*tmp_second_interval_begin].right_value.get_value() + CR.w
//         );
//         if (it_end1 == index_map.end() || it_end2 == index_map.end()) {
//             return {nullopt, nullopt};
//         }
//
//         Value start_index = big_ruler_intervals[it_end2->second].left_value.get_value();
//         Value end_index = big_ruler_intervals[it_end1->second].left_value.get_value();
//         Interval right_period(start_index, end_index, true, false);
//
//         for (const auto &[predicate, entity_map]: D) {
//             for (const auto &[entity, rulers]: entity_map) {
//                 for (const auto &ruler: rulers) {
//                     auto inter = Interval::intersection(ruler, right_period);
//                     if (inter.has_value()) {
//                         varrho_right_dict[*inter].push_back(
//                             Atom(predicate, entity).to_string()
//                         );
//                     }
//                 }
//             }
//         }
//         return {right_period, varrho_right_dict};
//     }
//
//     return {nullopt, nullopt};
// }

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_kmp(
    const ConcurrentDataset &D, const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR) {
    auto big_ruler_intervals = build_right_ruler_intervals(right_interval_range, CR);

    size_t len_big_ruler_intervals = big_ruler_intervals.size();

    unordered_map<Value, size_t> index_map;
    for (size_t i = 0; i < len_big_ruler_intervals; ++i) {
        auto interval = big_ruler_intervals[i];
        if (interval.left_value == interval.right_value) {
            index_map[interval.left_value.get_value()] = i;
        }
    }

    vector<Interval> first_interval;
    optional<pair<size_t, size_t> > first_interval_indices;
    optional<size_t> first_interval_begin;

    ssize_t i = -1;

    /* 找第一个完整窗口（从右向左） */
    for (ssize_t idx = static_cast<ssize_t>(len_big_ruler_intervals) - 1; idx >= 0; --idx) {
        if (big_ruler_intervals[idx].left_open) {
            continue;
        }

        Interval first = big_ruler_intervals[idx];
        auto it2 = index_map.find(first.left_value.get_value() - CR.w);
        if (it2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        size_t second_index = it2->second;
        first_interval.assign(
            big_ruler_intervals.begin() + second_index,
            big_ruler_intervals.begin() + idx + 1
        );
        first_interval_begin = second_index;
        first_interval_indices = {second_index, static_cast<size_t>(idx)};
        i = idx;
        break;
    }

    if (!first_interval_indices.has_value()) {
        return {nullopt, nullopt};
    }

    /* is_ruler_equal */
    auto is_ruler_equal = [&](size_t idx1, size_t idx2) {
        vector<Interval> r1{big_ruler_intervals[idx1]};
        vector<Interval> r2{big_ruler_intervals[idx2]};
        return has_same_pattern(r1, r2) &&
               has_same_facts(r1, r2, D);
    };

    /* ---------- KMP LPS ---------- */
    size_t pattern_end = first_interval_indices->first;
    size_t pattern_start = first_interval_indices->second;
    size_t pattern_len = pattern_start - pattern_end + 1;

    vector<size_t> lps(pattern_len, 0);
    size_t length = 0;
    size_t x = 1;

    while (x < pattern_len) {
        if (is_ruler_equal(pattern_start - x, pattern_start - length)) {
            ++length;
            lps[x] = length;
            ++x;
        } else {
            if (length != 0) {
                length = lps[length - 1];
            } else {
                lps[x] = 0;
                ++x;
            }
        }
    }

    /* ---------- KMP Search ---------- */
    bool period_found = false;
    size_t tmp_first_interval_begin = *first_interval_begin;
    optional<size_t> tmp_second_interval_begin;

    ssize_t text_idx = static_cast<ssize_t>(pattern_start) - 1;
    size_t pattern_idx = 0;

    while (text_idx >= 0) {
        if (is_ruler_equal(
            static_cast<size_t>(text_idx),
            pattern_start - pattern_idx)) {
            --text_idx;
            ++pattern_idx;
        } else {
            if (pattern_idx != 0) {
                pattern_idx = lps[pattern_idx - 1];
            } else {
                --text_idx;
            }
        }

        if (pattern_idx == pattern_len) {
            size_t match_start_idx = text_idx + pattern_len;
            tmp_second_interval_begin = static_cast<size_t>(text_idx + 1);

            if (!big_ruler_intervals[match_start_idx].left_open) {
                period_found = true;
                break;
            }
            pattern_idx = lps[pattern_idx - 1];
        }
    }

    /* ---------- 向左逐步扩展 ---------- */
    ssize_t ii = static_cast<ssize_t>(tmp_first_interval_begin);
    ssize_t kk = tmp_second_interval_begin.has_value()
                     ? static_cast<ssize_t>(*tmp_second_interval_begin)
                     : -1;

    while (period_found) {
        --ii;
        --kk;
        if (ii < 0 || kk < 0) {
            break;
        }

        vector<Interval> first_step{big_ruler_intervals[ii]};
        vector<Interval> second_step{big_ruler_intervals[kk]};

        if (has_same_pattern(second_step, first_step) &&
            has_same_facts(first_step, second_step, D)) {
            if (!big_ruler_intervals[ii].left_open &&
                !big_ruler_intervals[kk].left_open) {
                tmp_first_interval_begin = static_cast<size_t>(ii);
                tmp_second_interval_begin = static_cast<size_t>(kk);
            }
        } else {
            break;
        }
    }

    /* ---------- 构造结果 ---------- */
    if (tmp_second_interval_begin.has_value()) {
        unordered_map<Interval, vector<string> > varrho_right_dict;

        auto it_end1 = index_map.find(
            big_ruler_intervals[tmp_first_interval_begin].right_value.get_value() + CR.w
        );
        auto it_end2 = index_map.find(
            big_ruler_intervals[*tmp_second_interval_begin].right_value.get_value() + CR.w
        );
        if (it_end1 == index_map.end() || it_end2 == index_map.end()) {
            return {nullopt, nullopt};
        }

        Value start_index = big_ruler_intervals[it_end2->second].left_value.get_value();
        Value end_index = big_ruler_intervals[it_end1->second].left_value.get_value();
        Interval right_period(start_index, end_index, true, false);

        for (const auto &[predicate, entity_map]: D) {
            for (const auto &[entity, rulers]: entity_map) {
                for (const auto &ruler: rulers) {
                    auto inter = Interval::intersection(ruler, right_period);
                    if (inter.has_value()) {
                        varrho_right_dict[*inter].push_back(
                            Atom(predicate, entity).to_string()
                        );
                    }
                }
            }
        }
        return {right_period, varrho_right_dict};
    }

    return {nullopt, nullopt};
}

vector<Interval> build_right_ruler_intervals(const Interval &right_interval_range, CanonicalRepresentation &CR) {
    vector<Interval> big_intervals = CR.right_initial_intervals;
    size_t i = 0;

    /* initial next_point */
    Value next_left = big_intervals.back().right_value.get_value();
    Value next_right = next_left + CR.pattern_len[i % CR.pattern_num];

    while (next_right < right_interval_range.right_value) {
        /* open interval */
        big_intervals.push_back(Interval(next_left, next_right, true, true));

        /* point interval */
        big_intervals.push_back(Interval(next_right, next_right, false, false));

        ++i;

        next_left = big_intervals.back().right_value.get_value();
        next_right = next_left + CR.pattern_len[i % CR.pattern_num];
    }

    return big_intervals;
}

vector<Interval> build_right_ruler_intervals(const Interval &right_interval_range,
                                             ConcurrentCanonicalRepresentation &CR) {
    vector<Interval> big_intervals = CR.right_initial_intervals;
    size_t i = 0;

    /* initial next_point */
    Value next_left = big_intervals.back().right_value.get_value();
    Value next_right = next_left + CR.pattern_len[i % CR.pattern_num];

    while (next_right < right_interval_range.right_value) {
        /* open interval */
        big_intervals.push_back(Interval(next_left, next_right, true, true));

        /* point interval */
        big_intervals.push_back(Interval(next_right, next_right, false, false));

        ++i;

        next_left = big_intervals.back().right_value.get_value();
        next_right = next_left + CR.pattern_len[i % CR.pattern_num];
    }

    return big_intervals;
}

vector<Interval> build_left_ruler_intervals(const Interval &left_interval_range, CanonicalRepresentation &CR) {
    vector<Interval> big_intervals = CR.left_initial_intervals;
    size_t i = 0;

    /* helper to access reversed pattern_len */
    auto rev_pattern = [&](size_t idx) -> const Value & {
        return CR.pattern_len[CR.pattern_num - 1 - (idx % CR.pattern_num)];
    };

    /* initial next_point */
    Value next_left = big_intervals.front().left_value.get_value();
    Value next_right = next_left - rev_pattern(i);

    while (next_right > left_interval_range.left_value) {
        /* open interval (insert at front) */
        big_intervals.insert(
            big_intervals.begin(),
            Interval(next_right, next_left, true, true)
        );

        /* point interval (insert at front) */
        big_intervals.insert(
            big_intervals.begin(),
            Interval(next_right, next_right, false, false)
        );

        ++i;

        next_left = big_intervals.front().left_value.get_value();
        next_right = next_left - rev_pattern(i);
    }

    return big_intervals;
}

vector<Interval>
build_left_ruler_intervals(const Interval &left_interval_range, ConcurrentCanonicalRepresentation &CR) {
    vector<Interval> big_intervals = CR.left_initial_intervals;
    size_t i = 0;

    /* helper to access reversed pattern_len */
    auto rev_pattern = [&](size_t idx) -> const Value & {
        return CR.pattern_len[CR.pattern_num - 1 - (idx % CR.pattern_num)];
    };

    /* initial next_point */
    Value next_left = big_intervals.front().left_value.get_value();
    Value next_right = next_left - rev_pattern(i);

    while (next_right > left_interval_range.left_value) {
        /* open interval (insert at front) */
        big_intervals.insert(
            big_intervals.begin(),
            Interval(next_right, next_left, true, true)
        );

        /* point interval (insert at front) */
        big_intervals.insert(
            big_intervals.begin(),
            Interval(next_right, next_right, false, false)
        );

        ++i;

        next_left = big_intervals.front().left_value.get_value();
        next_right = next_left - rev_pattern(i);
    }

    return big_intervals;
}

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
origin_naive_find_periods(CanonicalRepresentation &CR) {
    while (true) {
        // cout << "Iteration " << iter++ << endl;

        auto common_fragment = CommonFragment(CR.base_interval);
        common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);

        auto delta_new = naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);

        // print_dataset(delta_new);
        vector<Interval> diff_delta;
        bool terminate_flag = false;
        for (auto &[head_predicate, entity_map]: delta_new) {
            for (auto &[head_entity, T]: entity_map) {
                if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
                    diff_delta = T;
                } else {
                    for (const auto &interval1: T) {
                        vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
                        diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                    }
                }

                for (auto cr_interval: diff_delta) {
                    if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                        common_fragment.cr_flag = false;
                        common_fragment.common = nullopt;
                        terminate_flag = true;
                        break;
                    } else {
                        if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                            if (cr_interval.right_value >= common_fragment.common->left_value) {
                                common_fragment.common->left_value = cr_interval.right_value;
                                common_fragment.common->left_open = !cr_interval.right_open;
                            }
                        } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                            if (cr_interval.left_value <= common_fragment.common->right_value) {
                                common_fragment.common->right_value = cr_interval.left_value;
                                common_fragment.common->right_open = !cr_interval.left_open;
                            }
                        } else {
                            throw runtime_error("Error Happen");
                        }
                    }
                }
                if (terminate_flag) break;
            }
            if (terminate_flag) break;
        }
        if (diff_delta.empty()) {
            common_fragment.common->left_value = TimePoint::neg_inf();
            common_fragment.common->right_value = TimePoint::pos_inf();
            common_fragment.common->left_open = true;
            common_fragment.common->right_open = true;

            return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
        }
        if (!common_fragment.common.has_value() || TimePoint::abs(
                CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
            TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
            for (auto &tmp_predicate: delta_new | views::keys) {
                for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                    if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());

                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                                tmp_entity);
                        }
                        if (tmp_entity->size() > 2) {
                            for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                    CR.D_index[tmp_predicate.name][
                                        to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                        tmp_entity->items[j].name].push_back(tmp_entity);
                                }
                            }
                        }
                    } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());
                    }
                }
            }
            coalescing_d(CR.D);
            continue;
        }

        Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                   common_fragment.common->left_open, false);
        Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                    common_fragment.common->right_open);

        if (varrho_left_range.left_value.is_infinite()) {
            auto res = origin_find_right_period(CR.D, varrho_right_range, CR);
            if (res.first.has_value()) {
                Interval varrho_right = res.first.value();
                auto varrho_right_dict = *res.second;
                unordered_map<string, vector<Interval> > right_period;
                Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
                                  get_value();
                for (auto &[key,values]: varrho_right_dict) {
                    for (const auto &value: values) {
                        right_period[value].push_back(key);
                    }
                }
                for (auto &[key,values]: right_period) {
                    right_period[key] = coalescing(values);
                }
                return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
            }
        } else {
            auto res = origin_find_left_period(CR.D, varrho_left_range, CR);
            if (res.first.has_value()) {
                if (varrho_right_range.right_value.is_infinite()) {
                    Interval varrho_left = res.first.value();
                    unordered_map<string, vector<Interval> > left_period;
                    auto varrho_left_dict = *res.second;
                    Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
                                     get_value();
                    for (auto &[key,values]: varrho_left_dict) {
                        for (const auto &value: values) {
                            left_period[value].push_back(key);
                        }
                    }
                    for (auto &[key,values]: left_period) {
                        left_period[key] = coalescing(values);
                    }
                    return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
                } else {
                    Interval varrho_left = res.first.value();
                    auto varrho_left_dict = *res.second;
                    unordered_map<string, vector<Interval> > left_period;
                    res = origin_find_right_period(CR.D, varrho_right_range, CR);
                    if (res.first.has_value()) {
                        Interval varrho_right = res.first.value();
                        auto varrho_right_dict = *res.second;
                        unordered_map<string, vector<Interval> > right_period;

                        Value left_len =
                                varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                        for (auto &[key,values]: varrho_left_dict) {
                            for (const auto &value: values) {
                                left_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: left_period) {
                            left_period[key] = coalescing(values);
                        }

                        optional<Value> right_len =
                                varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                        for (auto &[key,values]: varrho_right_dict) {
                            for (const auto &value: values) {
                                right_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: right_period) {
                            right_period[key] = coalescing(values);
                        }
                        return {
                            *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
                            right_len
                        };
                    }
                }
            }
        }
        for (auto &tmp_predicate: delta_new | views::keys) {
            for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());

                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                        CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                            tmp_entity);
                    }
                    if (tmp_entity->size() > 2) {
                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                CR.D_index[tmp_predicate.name][
                                    to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                    tmp_entity->items[j].name].push_back(tmp_entity);
                            }
                        }
                    }
                } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());
                }
            }
        }
        coalescing_d(CR.D);
    }
}

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
naive_find_periods(CanonicalRepresentation &CR) {
    int iter = 0;
    while (true) {
        // cout << "Iteration " << iter++ << endl;

        auto common_fragment = CommonFragment(CR.base_interval);
        common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);

        auto delta_new = naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);

        // print_dataset(delta_new);
        bool terminate_flag = false;
        bool new_fact_flag = false;
        for (auto &[head_predicate, entity_map]: delta_new) {
            for (auto &[head_entity, T]: entity_map) {
                vector<Interval> diff_delta;
                if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
                    diff_delta = vector(T.begin(), T.end());
                    new_fact_flag = true;
                } else {
                    for (const auto &interval1: T) {
                        vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
                        if (!diff.empty()) {
                            diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                            new_fact_flag = true;
                        }
                    }
                }

                for (const auto &cr_interval: diff_delta) {
                    if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                        common_fragment.cr_flag = false;
                        common_fragment.common = nullopt;
                        terminate_flag = true;
                        break;
                    } else {
                        if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                            if (cr_interval.right_value >= common_fragment.common->left_value) {
                                common_fragment.common->left_value = cr_interval.right_value;
                                common_fragment.common->left_open = !cr_interval.right_open;
                            }
                        } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                            if (cr_interval.left_value <= common_fragment.common->right_value) {
                                common_fragment.common->right_value = cr_interval.left_value;
                                common_fragment.common->right_open = !cr_interval.left_open;
                            }
                        } else {
                            cout << "cr_interval:" << cr_interval.to_string() << endl;
                            cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
                            throw runtime_error("Error Happen");
                        }
                    }
                }
                if (terminate_flag) break;
            }
            if (terminate_flag) break;
        }
        if (!new_fact_flag) {
            common_fragment.common->left_value = TimePoint::neg_inf();
            common_fragment.common->right_value = TimePoint::pos_inf();
            common_fragment.common->left_open = true;
            common_fragment.common->right_open = true;

            return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
        }
        if (!common_fragment.common.has_value() || TimePoint::abs(
                CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
            TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
            for (auto &tmp_predicate: delta_new | views::keys) {
                for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                    if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());

                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                                tmp_entity);
                        }
                        if (tmp_entity->size() > 2) {
                            for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                    CR.D_index[tmp_predicate.name][
                                        to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                        tmp_entity->items[j].name].push_back(tmp_entity);
                                }
                            }
                        }
                    } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());
                    }
                }
            }
            coalescing_d(CR.D);
            continue;
        }

        Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                   common_fragment.common->left_open, false);
        Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                    common_fragment.common->right_open);

        if (varrho_left_range.left_value.is_infinite()) {
            auto res = find_right_period_kmp(CR.D, varrho_right_range, CR);
            if (res.first.has_value()) {
                Interval varrho_right = res.first.value();
                auto varrho_right_dict = *res.second;
                unordered_map<string, vector<Interval> > right_period;
                Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
                                  get_value();
                for (auto &[key,values]: varrho_right_dict) {
                    for (const auto &value: values) {
                        right_period[value].push_back(key);
                    }
                }
                for (auto &[key,values]: right_period) {
                    right_period[key] = coalescing(values);
                }
                return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
            }
        } else {
            auto res = find_left_period_kmp(CR.D, varrho_left_range, CR);
            if (res.first.has_value()) {
                if (varrho_right_range.right_value.is_infinite()) {
                    Interval varrho_left = res.first.value();
                    unordered_map<string, vector<Interval> > left_period;
                    auto varrho_left_dict = *res.second;
                    Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
                                     get_value();
                    for (auto &[key,values]: varrho_left_dict) {
                        for (const auto &value: values) {
                            left_period[value].push_back(key);
                        }
                    }
                    for (auto &[key,values]: left_period) {
                        left_period[key] = coalescing(values);
                    }
                    return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
                } else {
                    Interval varrho_left = res.first.value();
                    auto varrho_left_dict = *res.second;
                    unordered_map<string, vector<Interval> > left_period;
                    res = find_right_period_kmp(CR.D, varrho_right_range, CR);
                    if (res.first.has_value()) {
                        Interval varrho_right = res.first.value();
                        auto varrho_right_dict = *res.second;
                        unordered_map<string, vector<Interval> > right_period;

                        Value left_len =
                                varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                        for (auto &[key,values]: varrho_left_dict) {
                            for (const auto &value: values) {
                                left_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: left_period) {
                            left_period[key] = coalescing(values);
                        }

                        optional<Value> right_len =
                                varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                        for (auto &[key,values]: varrho_right_dict) {
                            for (const auto &value: values) {
                                right_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: right_period) {
                            right_period[key] = coalescing(values);
                        }
                        return {
                            *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
                            right_len
                        };
                    }
                }
            }
        }
        for (auto &tmp_predicate: delta_new | views::keys) {
            for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());

                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                        CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                            tmp_entity);
                    }
                    if (tmp_entity->size() > 2) {
                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                CR.D_index[tmp_predicate.name][
                                    to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                    tmp_entity->items[j].name].push_back(tmp_entity);
                            }
                        }
                    }
                } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());
                }
            }
        }
        coalescing_d(CR.D);
    }
}

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_naive_find_periods(CanonicalRepresentation &CR) {
    // int iter = 0;
    while (true) {
        // cout << "Iteration " << iter++ << endl;

        auto common_fragment = CommonFragment(CR.base_interval);
        common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);

        auto delta_new = parallel_naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);

        // print_dataset(delta_new);

        bool terminate_flag = false;
        bool new_fact_flag = false;
        for (auto &[head_predicate, entity_map]: delta_new) {
            for (auto &[head_entity, T]: entity_map) {
                vector<Interval> diff_delta;
                if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
                    diff_delta = vector(T.begin(), T.end());
                    new_fact_flag = true;
                } else {
                    for (const auto &interval1: T) {
                        vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
                        if (!diff.empty()) {
                            diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                            new_fact_flag = true;
                        }
                    }
                }

                for (const auto &cr_interval: diff_delta) {
                    if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                        common_fragment.cr_flag = false;
                        common_fragment.common = nullopt;
                        terminate_flag = true;
                        break;
                    } else {
                        if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                            if (cr_interval.right_value >= common_fragment.common->left_value) {
                                common_fragment.common->left_value = cr_interval.right_value;
                                common_fragment.common->left_open = !cr_interval.right_open;
                            }
                        } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                            if (cr_interval.left_value <= common_fragment.common->right_value) {
                                common_fragment.common->right_value = cr_interval.left_value;
                                common_fragment.common->right_open = !cr_interval.left_open;
                            }
                        } else {
                            cout << "cr_interval:" << cr_interval.to_string() << endl;
                            cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
                            throw runtime_error("Error Happen");
                        }
                    }
                }
                if (terminate_flag) break;
            }
            if (terminate_flag) break;
        }
        if (!new_fact_flag) {
            common_fragment.common->left_value = TimePoint::neg_inf();
            common_fragment.common->right_value = TimePoint::pos_inf();
            common_fragment.common->left_open = true;
            common_fragment.common->right_open = true;

            return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
        }
        if (!common_fragment.common.has_value() || TimePoint::abs(
                CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
            TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
            for (auto &[tmp_predicate,entity_map]: delta_new) {
                for (auto &[tmp_entity,T]: entity_map) {
                    if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());

                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                                tmp_entity);
                        }
                        if (tmp_entity->size() > 2) {
                            for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                    CR.D_index[tmp_predicate.name][
                                        to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                        tmp_entity->items[j].name].push_back(tmp_entity);
                                }
                            }
                        }
                    } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());
                    }
                }
            }
            coalescing_d(CR.D);
            continue;
        }

        Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                   common_fragment.common->left_open, false);
        Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                    common_fragment.common->right_open);

        if (varrho_left_range.left_value.is_infinite()) {
            auto res = find_right_period_kmp(CR.D, varrho_right_range, CR);
            if (res.first.has_value()) {
                Interval varrho_right = res.first.value();
                auto varrho_right_dict = *res.second;
                unordered_map<string, vector<Interval> > right_period;
                Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
                                  get_value();
                for (auto &[key,values]: varrho_right_dict) {
                    for (const auto &value: values) {
                        right_period[value].push_back(key);
                    }
                }
                for (auto &[key,values]: right_period) {
                    right_period[key] = coalescing(values);
                }
                return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
            }
        } else {
            auto res = find_left_period_kmp(CR.D, varrho_left_range, CR);
            if (res.first.has_value()) {
                if (varrho_right_range.right_value.is_infinite()) {
                    Interval varrho_left = res.first.value();
                    unordered_map<string, vector<Interval> > left_period;
                    auto varrho_left_dict = *res.second;
                    Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
                                     get_value();
                    for (auto &[key,values]: varrho_left_dict) {
                        for (const auto &value: values) {
                            left_period[value].push_back(key);
                        }
                    }
                    for (auto &[key,values]: left_period) {
                        left_period[key] = coalescing(values);
                    }
                    return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
                } else {
                    Interval varrho_left = res.first.value();
                    auto varrho_left_dict = *res.second;
                    unordered_map<string, vector<Interval> > left_period;
                    res = find_right_period_kmp(CR.D, varrho_right_range, CR);
                    if (res.first.has_value()) {
                        Interval varrho_right = res.first.value();
                        auto varrho_right_dict = *res.second;
                        unordered_map<string, vector<Interval> > right_period;

                        Value left_len =
                                varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                        for (auto &[key,values]: varrho_left_dict) {
                            for (const auto &value: values) {
                                left_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: left_period) {
                            left_period[key] = coalescing(values);
                        }

                        optional<Value> right_len =
                                varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                        for (auto &[key,values]: varrho_right_dict) {
                            for (const auto &value: values) {
                                right_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: right_period) {
                            right_period[key] = coalescing(values);
                        }
                        return {
                            *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
                            right_len
                        };
                    }
                }
            }
        }
        for (auto &[tmp_predicate,entity_map]: delta_new) {
            for (auto &[tmp_entity,T]: entity_map) {
                if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());

                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                        CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                            tmp_entity);
                    }
                    if (tmp_entity->size() > 2) {
                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                CR.D_index[tmp_predicate.name][
                                    to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                    tmp_entity->items[j].name].push_back(tmp_entity);
                            }
                        }
                    }
                } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());
                }
            }
        }
        coalescing_d(CR.D);
    }
}

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// naive_parallel_find_periods(CanonicalRepresentation &CR) {
//     // int iter = 0;
//     while (true) {
//         // cout << "Iteration " << iter++ << endl;
//
//         auto common_fragment = CommonFragment(CR.base_interval);
//         common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
//
//         auto delta_new = naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);
//
//         // print_dataset(delta_new);
//         vector<Interval> diff_delta;
//         bool terminate_flag = false;
//         bool new_fact_flag = false;
//         for (auto &[head_predicate, entity_map]: delta_new) {
//             for (auto &[head_entity, T]: entity_map) {
//                 vector<Interval> diff_delta;
//                 if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
//                     diff_delta = vector(T.begin(), T.end());
//                     new_fact_flag = true;
//                 } else {
//                     for (const auto &interval1: T) {
//                         vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
//                         diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
//                         new_fact_flag = true;
//                     }
//                 }
//
//                 for (const auto &cr_interval: diff_delta) {
//                     if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
//                         common_fragment.cr_flag = false;
//                         common_fragment.common = nullopt;
//                         terminate_flag = true;
//                         break;
//                     } else {
//                         if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
//                             if (cr_interval.right_value >= common_fragment.common->left_value) {
//                                 common_fragment.common->left_value = cr_interval.right_value;
//                                 common_fragment.common->left_open = !cr_interval.right_open;
//                             }
//                         } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
//                             if (cr_interval.left_value <= common_fragment.common->right_value) {
//                                 common_fragment.common->right_value = cr_interval.left_value;
//                                 common_fragment.common->right_open = !cr_interval.left_open;
//                             }
//                         } else {
//                             cout << "cr_interval:" << cr_interval.to_string() << endl;
//                             cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
//                             throw runtime_error("Error Happen");
//                         }
//                     }
//                 }
//                 if (terminate_flag) break;
//             }
//             if (terminate_flag) break;
//         }
//         if (!new_fact_flag) {
//             common_fragment.common->left_value = TimePoint::neg_inf();
//             common_fragment.common->right_value = TimePoint::pos_inf();
//             common_fragment.common->left_open = true;
//             common_fragment.common->right_open = true;
//
//             return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         }
//         if (!common_fragment.common.has_value() || TimePoint::abs(
//                 CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
//             TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
//             for (auto &tmp_predicate: delta_new | views::keys) {
//                 for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
//                     if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                                 tmp_entity);
//                         }
//                         if (tmp_entity->size() > 2) {
//                             for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                                 for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                     CR.D_index[tmp_predicate.name][
//                                         to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                         tmp_entity->items[j].name].push_back(tmp_entity);
//                                 }
//                             }
//                         }
//                     } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//                     }
//                 }
//             }
//             coalescing_d(CR.D);
//             continue;
//         }
//
//         Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
//                                    common_fragment.common->left_open, false);
//         Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
//                                     common_fragment.common->right_open);
//
//         if (varrho_left_range.left_value.is_infinite()) {
//             auto res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//             if (res.first.has_value()) {
//                 Interval varrho_right = res.first.value();
//                 auto varrho_right_dict = *res.second;
//                 unordered_map<string, vector<Interval> > right_period;
//                 Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
//                                   get_value();
//                 for (auto &[key,values]: varrho_right_dict) {
//                     for (const auto &value: values) {
//                         right_period[value].push_back(key);
//                     }
//                 }
//                 for (auto &[key,values]: right_period) {
//                     right_period[key] = coalescing(values);
//                 }
//                 return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
//             }
//         } else {
//             auto res = parallel_find_left_period_kmp(CR.D, varrho_left_range, CR);
//             if (res.first.has_value()) {
//                 if (varrho_right_range.right_value.is_infinite()) {
//                     Interval varrho_left = res.first.value();
//                     unordered_map<string, vector<Interval> > left_period;
//                     auto varrho_left_dict = *res.second;
//                     Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
//                                      get_value();
//                     for (auto &[key,values]: varrho_left_dict) {
//                         for (const auto &value: values) {
//                             left_period[value].push_back(key);
//                         }
//                     }
//                     for (auto &[key,values]: left_period) {
//                         left_period[key] = coalescing(values);
//                     }
//                     return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
//                 } else {
//                     Interval varrho_left = res.first.value();
//                     auto varrho_left_dict = *res.second;
//                     unordered_map<string, vector<Interval> > left_period;
//                     res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//                     if (res.first.has_value()) {
//                         Interval varrho_right = res.first.value();
//                         auto varrho_right_dict = *res.second;
//                         unordered_map<string, vector<Interval> > right_period;
//
//                         Value left_len =
//                                 varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
//                         for (auto &[key,values]: varrho_left_dict) {
//                             for (const auto &value: values) {
//                                 left_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: left_period) {
//                             left_period[key] = coalescing(values);
//                         }
//
//                         optional<Value> right_len =
//                                 varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
//                         for (auto &[key,values]: varrho_right_dict) {
//                             for (const auto &value: values) {
//                                 right_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: right_period) {
//                             right_period[key] = coalescing(values);
//                         }
//                         return {
//                             *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
//                             right_len
//                         };
//                     }
//                 }
//             }
//         }
//         for (auto &tmp_predicate: delta_new | views::keys) {
//             for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                             tmp_entity);
//                     }
//                     if (tmp_entity->size() > 2) {
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                 CR.D_index[tmp_predicate.name][
//                                     to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                     tmp_entity->items[j].name].push_back(tmp_entity);
//                             }
//                         }
//                     }
//                 } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//                 }
//             }
//         }
//         coalescing_d(CR.D);
//     }
// }

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// parallel_naive_parallel_find_periods(CanonicalRepresentation &CR) {
//     // int iter = 0;
//     while (true) {
//         // cout << "Iteration " << iter++ << endl;
//
//         auto common_fragment = CommonFragment(CR.base_interval);
//         common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
//
//         auto delta_new = parallel_naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);
//
//         // print_dataset(delta_new);
//
//         bool terminate_flag = false;
//         bool new_fact_flag = false;
//         for (auto &[head_predicate, entity_map]: delta_new) {
//             for (auto &[head_entity, T]: entity_map) {
//                 vector<Interval> diff_delta;
//                 if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
//                     diff_delta = vector(T.begin(), T.end());
//                     new_fact_flag = true;
//                 } else {
//                     for (const auto &interval1: T) {
//                         vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
//                         diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
//                         new_fact_flag = true;
//                     }
//                 }
//
//                 for (const auto &cr_interval: diff_delta) {
//                     if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
//                         common_fragment.cr_flag = false;
//                         common_fragment.common = nullopt;
//                         terminate_flag = true;
//                         break;
//                     } else {
//                         if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
//                             if (cr_interval.right_value >= common_fragment.common->left_value) {
//                                 common_fragment.common->left_value = cr_interval.right_value;
//                                 common_fragment.common->left_open = !cr_interval.right_open;
//                             }
//                         } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
//                             if (cr_interval.left_value <= common_fragment.common->right_value) {
//                                 common_fragment.common->right_value = cr_interval.left_value;
//                                 common_fragment.common->right_open = !cr_interval.left_open;
//                             }
//                         } else {
//                             cout << "cr_interval:" << cr_interval.to_string() << endl;
//                             cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
//                             throw runtime_error("Error Happen");
//                         }
//                     }
//                 }
//                 if (terminate_flag) break;
//             }
//             if (terminate_flag) break;
//         }
//         if (!new_fact_flag) {
//             common_fragment.common->left_value = TimePoint::neg_inf();
//             common_fragment.common->right_value = TimePoint::pos_inf();
//             common_fragment.common->left_open = true;
//             common_fragment.common->right_open = true;
//
//             return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         }
//         if (!common_fragment.common.has_value() || TimePoint::abs(
//                 CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
//             TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
//             for (auto &[tmp_predicate,entity_map]: delta_new) {
//                 for (auto &[tmp_entity,T]: entity_map) {
//                     if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                                 tmp_entity);
//                         }
//                         if (tmp_entity->size() > 2) {
//                             for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                                 for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                     CR.D_index[tmp_predicate.name][
//                                         to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                         tmp_entity->items[j].name].push_back(tmp_entity);
//                                 }
//                             }
//                         }
//                     } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//                     }
//                 }
//             }
//             coalescing_d(CR.D);
//             continue;
//         }
//
//         Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
//                                    common_fragment.common->left_open, false);
//         Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
//                                     common_fragment.common->right_open);
//
//         if (varrho_left_range.left_value.is_infinite()) {
//             auto res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//             if (res.first.has_value()) {
//                 Interval varrho_right = res.first.value();
//                 auto varrho_right_dict = *res.second;
//                 unordered_map<string, vector<Interval> > right_period;
//                 Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
//                                   get_value();
//                 for (auto &[key,values]: varrho_right_dict) {
//                     for (const auto &value: values) {
//                         right_period[value].push_back(key);
//                     }
//                 }
//                 for (auto &[key,values]: right_period) {
//                     right_period[key] = coalescing(values);
//                 }
//                 return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
//             }
//         } else {
//             auto res = parallel_find_left_period_kmp(CR.D, varrho_left_range, CR);
//             if (res.first.has_value()) {
//                 if (varrho_right_range.right_value.is_infinite()) {
//                     Interval varrho_left = res.first.value();
//                     unordered_map<string, vector<Interval> > left_period;
//                     auto varrho_left_dict = *res.second;
//                     Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
//                                      get_value();
//                     for (auto &[key,values]: varrho_left_dict) {
//                         for (const auto &value: values) {
//                             left_period[value].push_back(key);
//                         }
//                     }
//                     for (auto &[key,values]: left_period) {
//                         left_period[key] = coalescing(values);
//                     }
//                     return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
//                 } else {
//                     Interval varrho_left = res.first.value();
//                     auto varrho_left_dict = *res.second;
//                     unordered_map<string, vector<Interval> > left_period;
//                     res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//                     if (res.first.has_value()) {
//                         Interval varrho_right = res.first.value();
//                         auto varrho_right_dict = *res.second;
//                         unordered_map<string, vector<Interval> > right_period;
//
//                         Value left_len =
//                                 varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
//                         for (auto &[key,values]: varrho_left_dict) {
//                             for (const auto &value: values) {
//                                 left_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: left_period) {
//                             left_period[key] = coalescing(values);
//                         }
//
//                         optional<Value> right_len =
//                                 varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
//                         for (auto &[key,values]: varrho_right_dict) {
//                             for (const auto &value: values) {
//                                 right_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: right_period) {
//                             right_period[key] = coalescing(values);
//                         }
//                         return {
//                             *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
//                             right_len
//                         };
//                     }
//                 }
//             }
//         }
//         for (auto &[tmp_predicate,entity_map]: delta_new) {
//             for (auto &[tmp_entity,T]: entity_map) {
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                             tmp_entity);
//                     }
//                     if (tmp_entity->size() > 2) {
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                 CR.D_index[tmp_predicate.name][
//                                     to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                     tmp_entity->items[j].name].push_back(tmp_entity);
//                             }
//                         }
//                     }
//                 } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//                 }
//             }
//         }
//         coalescing_d(CR.D);
//     }
// }

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
seminaive_find_periods(CanonicalRepresentation &CR) {
    int iter = 0;
    Dataset delta_old;
    while (true) {
        auto common_fragment = CommonFragment(CR.base_interval);
        common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
        Dataset delta_new;
        if (iter == 0) {
            delta_new = naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);
        } else {
            delta_new = semi_naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
        }
        // cout << "iteration: " << iter << endl;
        iter++;
        // print_dataset(delta_new);

        bool terminate_flag = false;
        bool new_fact_flag = false;
        for (auto &[head_predicate, entity_map]: delta_new) {
            for (auto &[head_entity, T]: entity_map) {
                vector<Interval> diff_delta;
                if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
                    diff_delta = T;
                    new_fact_flag = true;
                } else {
                    for (const auto &interval1: T) {
                        vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
                        if (!diff.empty()) {
                            diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                            new_fact_flag = true;
                        }
                    }
                }

                for (const auto &cr_interval: diff_delta) {
                    if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                        common_fragment.cr_flag = false;
                        common_fragment.common = nullopt;
                        terminate_flag = true;
                        break;
                    } else {
                        if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                            if (cr_interval.right_value >= common_fragment.common->left_value) {
                                common_fragment.common->left_value = cr_interval.right_value;
                                common_fragment.common->left_open = !cr_interval.right_open;
                            }
                        } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                            if (cr_interval.left_value <= common_fragment.common->right_value) {
                                common_fragment.common->right_value = cr_interval.left_value;
                                common_fragment.common->right_open = !cr_interval.left_open;
                            }
                        } else {
                            cout << "cr_interval:" << cr_interval.to_string() << endl;
                            cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
                            throw runtime_error("Error Happen");
                        }
                    }
                }
                if (terminate_flag) break;
            }
            if (terminate_flag) break;
        }
        if (!new_fact_flag) {
            common_fragment.common->left_value = TimePoint::neg_inf();
            common_fragment.common->right_value = TimePoint::pos_inf();
            common_fragment.common->left_open = true;
            common_fragment.common->right_open = true;

            return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
        }
        if (!common_fragment.common.has_value() || TimePoint::abs(
                CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
            TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
            for (auto &tmp_predicate: delta_new | views::keys) {
                for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                    if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());

                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                                tmp_entity);
                        }
                        if (tmp_entity->size() > 2) {
                            for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                    CR.D_index[tmp_predicate.name][
                                        to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                        tmp_entity->items[j].name].push_back(tmp_entity);
                                }
                            }
                        }
                    } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                        CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                               delta_new[tmp_predicate][tmp_entity].begin(),
                                                               delta_new[tmp_predicate][tmp_entity].end());
                    }
                }
            }
            coalescing_d(CR.D);
            for (auto &[tmp_predicate, entity_map]: delta_new) {
                for (auto &[tmp_entity, intervals]: entity_map) {
                    if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                        std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
                        continue;
                    }

                    auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];

                    vector<Interval> to_add;
                    size_t original_size = intervals.size();

                    for (size_t i = 0; i < original_size; ++i) {
                        for (auto &existing_interval: existing_intervals) {
                            if (Interval::inclusion(intervals[i], existing_interval)) {
                                to_add.push_back(existing_interval);
                            }
                        }
                    }

                    intervals.insert(intervals.end(), to_add.begin(), to_add.end());
                }
            }
            coalescing_d(delta_new);
            // write_dataset_to_file(delta_new, "../tmp/delta_new" + to_string(iter - 2) + ".txt");
            delta_old = std::move(delta_new);
            continue;
        }

        Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                   common_fragment.common->left_open, false);
        Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                    common_fragment.common->right_open);

        if (varrho_left_range.left_value.is_infinite()) {
            auto res = find_right_period_kmp(CR.D, varrho_right_range, CR);
            if (res.first.has_value()) {
                Interval varrho_right = res.first.value();
                auto varrho_right_dict = *res.second;
                unordered_map<string, vector<Interval> > right_period;
                Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
                                  get_value();
                for (auto &[key,values]: varrho_right_dict) {
                    for (const auto &value: values) {
                        right_period[value].push_back(key);
                    }
                }
                for (auto &[key,values]: right_period) {
                    right_period[key] = coalescing(values);
                }
                return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
            }
        } else {
            auto res = find_left_period_kmp(CR.D, varrho_left_range, CR);
            if (res.first.has_value()) {
                if (varrho_right_range.right_value.is_infinite()) {
                    Interval varrho_left = res.first.value();
                    unordered_map<string, vector<Interval> > left_period;
                    auto varrho_left_dict = *res.second;
                    Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
                                     get_value();
                    for (auto &[key,values]: varrho_left_dict) {
                        for (const auto &value: values) {
                            left_period[value].push_back(key);
                        }
                    }
                    for (auto &[key,values]: left_period) {
                        left_period[key] = coalescing(values);
                    }
                    return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
                } else {
                    Interval varrho_left = res.first.value();
                    auto varrho_left_dict = *res.second;
                    unordered_map<string, vector<Interval> > left_period;
                    res = find_right_period_kmp(CR.D, varrho_right_range, CR);
                    if (res.first.has_value()) {
                        Interval varrho_right = res.first.value();
                        auto varrho_right_dict = *res.second;
                        unordered_map<string, vector<Interval> > right_period;

                        Value left_len =
                                varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                        for (auto &[key,values]: varrho_left_dict) {
                            for (const auto &value: values) {
                                left_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: left_period) {
                            left_period[key] = coalescing(values);
                        }

                        optional<Value> right_len =
                                varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                        for (auto &[key,values]: varrho_right_dict) {
                            for (const auto &value: values) {
                                right_period[value].push_back(key);
                            }
                        }
                        for (auto &[key,values]: right_period) {
                            right_period[key] = coalescing(values);
                        }
                        return {
                            *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
                            right_len
                        };
                    }
                }
            }
        }
        for (auto &tmp_predicate: delta_new | views::keys) {
            for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
                if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());

                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                        CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                            tmp_entity);
                    }
                    if (tmp_entity->size() > 2) {
                        for (size_t i = 0; i < tmp_entity->size(); ++i) {
                            for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                CR.D_index[tmp_predicate.name][
                                    to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                    tmp_entity->items[j].name].push_back(tmp_entity);
                            }
                        }
                    }
                } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                    CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
                                                           delta_new[tmp_predicate][tmp_entity].begin(),
                                                           delta_new[tmp_predicate][tmp_entity].end());
                }
            }
        }
        coalescing_d(CR.D);
        for (auto &[tmp_predicate, entity_map]: delta_new) {
            for (auto &[tmp_entity, intervals]: entity_map) {
                if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                    std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
                    continue;
                }

                auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];

                vector<Interval> to_add;
                size_t original_size = intervals.size();

                for (size_t i = 0; i < original_size; ++i) {
                    for (auto &existing_interval: existing_intervals) {
                        if (Interval::inclusion(intervals[i], existing_interval)) {
                            to_add.push_back(existing_interval);
                        }
                    }
                }

                intervals.insert(intervals.end(), to_add.begin(), to_add.end());
            }
        }
        coalescing_d(delta_new);
        write_dataset_to_file(delta_new, "../tmp/delta_new" + to_string(iter - 2) + ".txt");
        delta_old = std::move(delta_new);
    }
}


tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_seminaive_find_periods(ConcurrentCanonicalRepresentation &CR) {
    Factset set_0(DataSet), set_1(ResultSet), set_2(TmpResultSet);

    ConcurrentDataset delta_new;
    delta_new = parallel_naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);
    for (auto &[tmp_predicate,entity_map]: delta_new) {
        for (auto &[tmp_entity,T]: entity_map) {
            if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(),T.end());

                for (size_t i = 0; i < tmp_entity->size(); ++i) {
                    CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
                        tmp_entity);
                }
                if (tmp_entity->size() > 2) {
                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                        for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                            CR.D_index[tmp_predicate.name][
                                to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
                                tmp_entity->items[j].name].push_back(tmp_entity);
                        }
                    }
                }
            } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(),T.end());
            }
        }
    }
    coalescing_d(CR.D);
    for (auto &[tmp_predicate, entity_map]: delta_new) {
        for (auto &[tmp_entity, intervals]: entity_map) {
            if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
                continue;
            }

            auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];

            vector<Interval> to_add;
            size_t original_size = intervals.size();

            for (size_t i = 0; i < original_size; ++i) {
                for (auto &existing_interval: existing_intervals) {
                    if (Interval::inclusion(intervals[i], existing_interval)) {
                        to_add.push_back(existing_interval);
                    }
                }
            }

            intervals.grow_by(to_add.begin(), to_add.end());
        }
    }
    coalescing_d(delta_new);
    for (auto &[head_predicate, entity_map]: delta_new) {
        for (auto &[head_entity, T]: entity_map) {
            set_0.insert(head_predicate, head_entity, vector(T.begin(), T.end()));
        }
    }

    std::size_t thread_num = meteor::get_configured_thread_count();

    using WorkerResult = tuple<bool, Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >,
        optional<Value>, optional<Interval>, optional<unordered_map<string, vector<Interval> > >,
        optional<Value> >;
    std::vector<WorkerResult> worker_results(thread_num);

    vector<atomic<int> > thread_iter(thread_num);
    for (size_t i = 0; i < thread_num; ++i) {
        thread_iter[i].store(0);
    }
    atomic<int> iter = 0;
    atomic<bool> terminate_flag = false;

    tbb::task_group tg;
    for (size_t i = 0; i < thread_num; ++i) {
        tg.run([&, i] {
            try {
                auto local_result = seminaive_join_worker(set_0, set_1, set_2, static_cast<int>(i), iter, thread_iter,
                                                          terminate_flag, CR);
                if (std::get<0>(local_result)) {
                    terminate_flag.store(true, std::memory_order_release);
                }
                worker_results[i] = std::move(local_result);
            } catch (const std::exception &e) {
                cerr << "Worker " << i << " exception: " << e.what() << endl;
                terminate_flag.store(true, std::memory_order_release);
            } catch (...) {
                cerr << "Worker " << i << " unknown exception" << endl;
                terminate_flag.store(true, std::memory_order_release);
            }
        });
    }
    tg.wait();

    tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > result;
    for (auto &worker_result: worker_results) {
        auto [valid, common, varrho_left, left_period, left_len, varrho_right, right_period, right_len] = worker_result;
        if (valid) {
            terminate_flag.store(true, std::memory_order_release);
            result = {common, varrho_left, left_period, left_len, varrho_right, right_period, right_len};
            break;
        }
    }

    return result;
}

tuple<Factset *, Factset *, Factset *> get_factsets(Factset &set_0, Factset &set_1, Factset &set_2, int iter) {
    if (iter % 3 == 0) {
        return {&set_0, &set_1, &set_2};
    } else if (iter % 3 == 1) {
        return {&set_1, &set_2, &set_0};
    } else {
        return {&set_2, &set_0, &set_1};
    }
}

tuple<bool, Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
seminaive_join_worker(Factset &set_0, Factset &set_1, Factset &set_2, int thread_id, atomic<int> &iter,
                      vector<atomic<int> > &thread_iter, atomic<bool> &flag,
                      ConcurrentCanonicalRepresentation &CR) {
    while (!flag.load(memory_order::acquire)) {
        auto [dataset_ptr,result_ptr,tmp_result_ptr] = get_factsets(set_0, set_1, set_2, thread_iter[thread_id].load());
        auto facts = dataset_ptr->get_facts();
        if (facts.empty()) {
            // cout<<"thread"<<thread_id<<"iter:"<<thread_iter[thread_id].load()<<"iter:"<<iter.load()<<endl;
            // cout<<"thread"<<thread_id<<endl;
            if (thread_iter[thread_id].load(memory_order::acquire) == iter.load(memory_order::acquire)) {
                thread_iter[thread_id].store(thread_iter[thread_id] + 1, memory_order::release);

                bool all_finished = true;
                for (auto it = thread_iter.begin(); it != thread_iter.end(); ++it) {
                    if (*it < thread_iter[thread_id].load(memory_order::acquire)) {
                        all_finished = false;
                        break;
                    }
                }
                if (all_finished) {
                    // cout << "All threads finished iteration " << iter.load() << endl;
                    // auto time_1=chrono::high_resolution_clock::now();
                    dataset_ptr->clear();
                    //find period using result set
                    auto delta_new = result_ptr->snapshot_facts();
                    auto common_fragment = CommonFragment(CR.base_interval);
                    common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);

                    bool terminate_flag = false;
                    // auto time_2=chrono::high_resolution_clock::now();
                    // cout<<"duration1-2:"<<chrono::duration_cast<chrono::milliseconds>(time_2-time_1).count()<<endl;
                    bool new_fact_flag = false;
                    for (auto &[head_predicate, head_entity, T]: delta_new) {
                        vector<Interval> diff_delta;
                        if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
                            diff_delta = vector(T.begin(), T.end());
                            new_fact_flag = true;
                        } else {
                            for (const auto &interval1: T) {
                                vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
                                if (!diff.empty()) {
                                    diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                                    new_fact_flag = true;
                                }
                            }
                        }

                        for (const auto &cr_interval: diff_delta) {
                            if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                                common_fragment.cr_flag = false;
                                common_fragment.common = nullopt;
                                terminate_flag = true;
                                break;
                            } else {
                                if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                                    if (cr_interval.right_value >= common_fragment.common->left_value) {
                                        common_fragment.common->left_value = cr_interval.right_value;
                                        common_fragment.common->left_open = !cr_interval.right_open;
                                    }
                                } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                                    if (cr_interval.left_value <= common_fragment.common->right_value) {
                                        common_fragment.common->right_value = cr_interval.left_value;
                                        common_fragment.common->right_open = !cr_interval.left_open;
                                    }
                                } else {
                                    cout << "cr_interval:" << cr_interval.to_string() << endl;
                                    cout << "common_fragment.common:" << common_fragment.common->to_string() <<
                                            endl;
                                    throw runtime_error("Error Happen");
                                }
                            }
                        }
                        if (terminate_flag) break;
                    }
                    // auto time_3=chrono::high_resolution_clock::now();
                    // cout<<"duration2-3:"<<chrono::duration_cast<chrono::milliseconds>(time_3-time_2).count()<<endl;
                    if (!new_fact_flag) {
                        common_fragment.common->left_value = TimePoint::neg_inf();
                        common_fragment.common->right_value = TimePoint::pos_inf();
                        common_fragment.common->left_open = true;
                        common_fragment.common->right_open = true;
                        flag = true;
                        return {true, *common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
                    }

                    if (!common_fragment.common.has_value() || TimePoint::abs(
                            CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
                        TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
                        for (auto &[tmp_predicate, tmp_entity, T]: delta_new) {
                            if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                                CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(), T.end());
                                for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                    CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].
                                            push_back(
                                                tmp_entity);
                                }
                                if (tmp_entity->size() > 2) {
                                    for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                        for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                            CR.D_index[tmp_predicate.name][
                                                to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j)
                                                + "@" +
                                                tmp_entity->items[j].name].push_back(tmp_entity);
                                        }
                                    }
                                }
                            } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                                CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(), T.end());
                            }
                        }
                        coalescing_d(CR.D);
                        result_ptr->set_factset_rule(DataSet);
                        tmp_result_ptr->set_factset_rule(ResultSet);
                        dataset_ptr->set_factset_rule(TmpResultSet);
                        // write_dataset_to_file(delta_new, "../tmp/delta_new_parallel" + to_string(iter.load()) + ".txt");
                        iter.store(thread_iter[thread_id], std::memory_order_release);
                        // auto end_time = chrono::high_resolution_clock::now();
                        // auto duration=chrono::duration_cast<chrono::milliseconds>(end_time-time_1).count();
                        // cout<<"duration3-4:"<<chrono::duration_cast<chrono::milliseconds>(end_time-time_3).count()<<endl;
                        // cout<<"find period time_1:"<<duration<<"ms"<<endl;
                        // cout << "current iter:" << iter.load() << endl;
                        continue;
                    }
                    Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                               common_fragment.common->left_open, false);
                    Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                                common_fragment.common->right_open);
                    if (varrho_left_range.left_value.is_infinite()) {
                        auto res = find_right_period_kmp(CR.D, varrho_right_range, CR);
                        if (res.first.has_value()) {
                            Interval varrho_right = res.first.value();
                            auto varrho_right_dict = *res.second;
                            unordered_map<string, vector<Interval> > right_period;
                            Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
                                              get_value();
                            for (auto &[key,values]: varrho_right_dict) {
                                for (const auto &value: values) {
                                    right_period[value].push_back(key);
                                }
                            }
                            for (auto &[key,values]: right_period) {
                                right_period[key] = coalescing(values);
                            }
                            flag = true;
                            return {
                                true, *common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period,
                                right_len
                            };
                        }
                    } else {
                        auto res = find_left_period_kmp(CR.D, varrho_left_range, CR);
                        if (res.first.has_value()) {
                            if (varrho_right_range.right_value.is_infinite()) {
                                Interval varrho_left = res.first.value();
                                unordered_map<string, vector<Interval> > left_period;
                                auto varrho_left_dict = *res.second;
                                Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
                                                 get_value();
                                for (auto &[key,values]: varrho_left_dict) {
                                    for (const auto &value: values) {
                                        left_period[value].push_back(key);
                                    }
                                }
                                for (auto &[key,values]: left_period) {
                                    left_period[key] = coalescing(values);
                                }
                                flag = true;
                                return {
                                    true, *common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt,
                                    nullopt
                                };
                            } else {
                                Interval varrho_left = res.first.value();
                                auto varrho_left_dict = *res.second;
                                unordered_map<string, vector<Interval> > left_period;
                                res = find_right_period_kmp(CR.D, varrho_right_range, CR);
                                if (res.first.has_value()) {
                                    Interval varrho_right = res.first.value();
                                    auto varrho_right_dict = *res.second;
                                    unordered_map<string, vector<Interval> > right_period;

                                    Value left_len =
                                            varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                                    for (auto &[key,values]: varrho_left_dict) {
                                        for (const auto &value: values) {
                                            left_period[value].push_back(key);
                                        }
                                    }
                                    for (auto &[key,values]: left_period) {
                                        left_period[key] = coalescing(values);
                                    }

                                    optional<Value> right_len =
                                            varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                                    for (auto &[key,values]: varrho_right_dict) {
                                        for (const auto &value: values) {
                                            right_period[value].push_back(key);
                                        }
                                    }
                                    for (auto &[key,values]: right_period) {
                                        right_period[key] = coalescing(values);
                                    }
                                    flag = true;
                                    return {
                                        true, *common_fragment.common, varrho_left, left_period, left_len, varrho_right,
                                        right_period, right_len
                                    };
                                }
                            }
                        }
                    }
                    for (auto &[tmp_predicate, tmp_entity, T]: delta_new) {
                        if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
                            CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(), T.end());

                            for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].
                                        push_back(
                                            tmp_entity);
                            }
                            if (tmp_entity->size() > 2) {
                                for (size_t i = 0; i < tmp_entity->size(); ++i) {
                                    for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
                                        CR.D_index[tmp_predicate.name][
                                            to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) +
                                            "@" +
                                            tmp_entity->items[j].name].push_back(tmp_entity);
                                    }
                                }
                            }
                        } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
                            CR.D[tmp_predicate][tmp_entity].grow_by(T.begin(), T.end());
                        }
                    }
                    coalescing_d(CR.D);
                    result_ptr->set_factset_rule(DataSet);
                    tmp_result_ptr->set_factset_rule(ResultSet);
                    dataset_ptr->set_factset_rule(TmpResultSet);
                    // write_dataset_to_file(delta_new, "../tmp/delta_new_parallel" + to_string(iter.load()) + ".txt");
                    iter.store(thread_iter[thread_id], std::memory_order_release);
                    // auto end_time = chrono::high_resolution_clock::now();
                    // auto duration=chrono::duration_cast<chrono::milliseconds>(end_time-time_1).count();
                    // cout<<"find period time_2:"<<duration<<"ms"<<endl;
                    // cout << "current iter:" << iter.load() << endl;
                    continue;
                }
            } else {
                // cout << "waiting" << endl;
                // if (thread_id == 0) {
                //     cout << "current iteration: " << iter.load() << endl;
                //     for (auto &thread_iteration: thread_iter) {
                //         cout << thread_iteration.load() << " ";
                //     }
                //     cout << endl;
                // }
                this_thread::yield();
                continue;
            }
        } else {
            // cout<<"do seminaive"<<endl;
            // cout<<"facts:"<<endl;
            // print_dataset(facts);
            // auto start_time=chrono::high_resolution_clock::now();
            for (auto it = CR.program.begin(); it != CR.program.end(); ++it) {
                // cout<<it->to_string()<<endl;
                seminaive_join(*it, CR.D, facts, CR.D_index, *dataset_ptr, *result_ptr, *tmp_result_ptr);
            }
            // auto end_time=chrono::high_resolution_clock::now();
            // auto duration = chrono::duration_cast<chrono::milliseconds>(end_time - start_time).count();
            // if (thread_id==0) {
            //     cout <<"seminaive time:"<<duration <<"ms"<< endl;
            // }
        }
    }


    return {false, Interval(), nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
}

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// seminaive_parallel_find_periods(CanonicalRepresentation &CR) {
//     int iter = 0;
//     Dataset delta_old;
//     while (true) {
//         auto common_fragment = CommonFragment(CR.base_interval);
//         common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
//         Dataset delta_new;
//         if (iter == 0) {
//             delta_new = naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index);
//         } else {
//             delta_new = semi_naive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
//         }
//         cout << "iteration: " << iter << endl;
//         iter++;
//         // print_dataset(delta_new);
//
//         bool terminate_flag = false;
//         bool new_fact_flag = false;
//         for (auto &[head_predicate, entity_map]: delta_new) {
//             for (auto &[head_entity, T]: entity_map) {
//                 vector<Interval> diff_delta;
//                 if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
//                     diff_delta = T;
//                     new_fact_flag = true;
//                 } else {
//                     for (const auto &interval1: T) {
//                         vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
//                         diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
//                         new_fact_flag = true;
//                     }
//                 }
//
//                 for (const auto &cr_interval: diff_delta) {
//                     if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
//                         common_fragment.cr_flag = false;
//                         common_fragment.common = nullopt;
//                         terminate_flag = true;
//                         break;
//                     } else {
//                         if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
//                             if (cr_interval.right_value >= common_fragment.common->left_value) {
//                                 common_fragment.common->left_value = cr_interval.right_value;
//                                 common_fragment.common->left_open = !cr_interval.right_open;
//                             }
//                         } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
//                             if (cr_interval.left_value <= common_fragment.common->right_value) {
//                                 common_fragment.common->right_value = cr_interval.left_value;
//                                 common_fragment.common->right_open = !cr_interval.left_open;
//                             }
//                         } else {
//                             cout << "cr_interval:" << cr_interval.to_string() << endl;
//                             cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
//                             throw runtime_error("Error Happen");
//                         }
//                     }
//                 }
//                 if (terminate_flag) break;
//             }
//             if (terminate_flag) break;
//         }
//         if (!new_fact_flag) {
//             common_fragment.common->left_value = TimePoint::neg_inf();
//             common_fragment.common->right_value = TimePoint::pos_inf();
//             common_fragment.common->left_open = true;
//             common_fragment.common->right_open = true;
//
//             return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         }
//         if (!common_fragment.common.has_value() || TimePoint::abs(
//                 CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
//             TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
//             for (auto &tmp_predicate: delta_new | views::keys) {
//                 for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
//                     if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                                 tmp_entity);
//                         }
//                         if (tmp_entity->size() > 2) {
//                             for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                                 for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                     CR.D_index[tmp_predicate.name][
//                                         to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                         tmp_entity->items[j].name].push_back(tmp_entity);
//                                 }
//                             }
//                         }
//                     } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                         CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                                delta_new[tmp_predicate][tmp_entity].begin(),
//                                                                delta_new[tmp_predicate][tmp_entity].end());
//                     }
//                 }
//             }
//             coalescing_d(CR.D);
//             for (auto &[tmp_predicate, entity_map]: delta_new) {
//                 for (auto &[tmp_entity, intervals]: entity_map) {
//                     if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                         std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                         continue;
//                     }
//
//                     auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//                     vector<Interval> to_add;
//                     size_t original_size = intervals.size();
//
//                     for (size_t i = 0; i < original_size; ++i) {
//                         for (auto &existing_interval: existing_intervals) {
//                             if (Interval::inclusion(intervals[i], existing_interval)) {
//                                 to_add.push_back(existing_interval);
//                             }
//                         }
//                     }
//
//                     intervals.insert(intervals.end(), to_add.begin(), to_add.end());
//                 }
//             }
//             coalescing_d(delta_new);
//             // write_dataset_to_file(delta_new, "../tmp/delta_new" + to_string(iter - 2) + ".txt");
//             delta_old = std::move(delta_new);
//             continue;
//         }
//
//         Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
//                                    common_fragment.common->left_open, false);
//         Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
//                                     common_fragment.common->right_open);
//
//         if (varrho_left_range.left_value.is_infinite()) {
//             auto res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//             if (res.first.has_value()) {
//                 Interval varrho_right = res.first.value();
//                 auto varrho_right_dict = *res.second;
//                 unordered_map<string, vector<Interval> > right_period;
//                 Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
//                                   get_value();
//                 for (auto &[key,values]: varrho_right_dict) {
//                     for (const auto &value: values) {
//                         right_period[value].push_back(key);
//                     }
//                 }
//                 for (auto &[key,values]: right_period) {
//                     right_period[key] = coalescing(values);
//                 }
//                 return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
//             }
//         } else {
//             auto res = parallel_find_left_period_kmp(CR.D, varrho_left_range, CR);
//             if (res.first.has_value()) {
//                 if (varrho_right_range.right_value.is_infinite()) {
//                     Interval varrho_left = res.first.value();
//                     unordered_map<string, vector<Interval> > left_period;
//                     auto varrho_left_dict = *res.second;
//                     Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
//                                      get_value();
//                     for (auto &[key,values]: varrho_left_dict) {
//                         for (const auto &value: values) {
//                             left_period[value].push_back(key);
//                         }
//                     }
//                     for (auto &[key,values]: left_period) {
//                         left_period[key] = coalescing(values);
//                     }
//                     return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
//                 } else {
//                     Interval varrho_left = res.first.value();
//                     auto varrho_left_dict = *res.second;
//                     unordered_map<string, vector<Interval> > left_period;
//                     res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//                     if (res.first.has_value()) {
//                         Interval varrho_right = res.first.value();
//                         auto varrho_right_dict = *res.second;
//                         unordered_map<string, vector<Interval> > right_period;
//
//                         Value left_len =
//                                 varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
//                         for (auto &[key,values]: varrho_left_dict) {
//                             for (const auto &value: values) {
//                                 left_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: left_period) {
//                             left_period[key] = coalescing(values);
//                         }
//
//                         optional<Value> right_len =
//                                 varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
//                         for (auto &[key,values]: varrho_right_dict) {
//                             for (const auto &value: values) {
//                                 right_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: right_period) {
//                             right_period[key] = coalescing(values);
//                         }
//                         return {
//                             *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
//                             right_len
//                         };
//                     }
//                 }
//             }
//         }
//         for (auto &tmp_predicate: delta_new | views::keys) {
//             for (auto &tmp_entity: delta_new[tmp_predicate] | views::keys) {
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                             tmp_entity);
//                     }
//                     if (tmp_entity->size() > 2) {
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                 CR.D_index[tmp_predicate.name][
//                                     to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                     tmp_entity->items[j].name].push_back(tmp_entity);
//                             }
//                         }
//                     }
//                 } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            delta_new[tmp_predicate][tmp_entity].begin(),
//                                                            delta_new[tmp_predicate][tmp_entity].end());
//                 }
//             }
//         }
//         coalescing_d(CR.D);
//         for (auto &[tmp_predicate, entity_map]: delta_new) {
//             for (auto &[tmp_entity, intervals]: entity_map) {
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                     continue;
//                 }
//
//                 auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//                 vector<Interval> to_add;
//                 size_t original_size = intervals.size();
//
//                 for (size_t i = 0; i < original_size; ++i) {
//                     for (auto &existing_interval: existing_intervals) {
//                         if (Interval::inclusion(intervals[i], existing_interval)) {
//                             to_add.push_back(existing_interval);
//                         }
//                     }
//                 }
//
//                 intervals.insert(intervals.end(), to_add.begin(), to_add.end());
//             }
//         }
//         coalescing_d(delta_new);
//         write_dataset_to_file(delta_new, "../tmp/delta_new" + to_string(iter - 2) + ".txt");
//         delta_old = std::move(delta_new);
//     }
// }

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// parallel_seminaive_parallel_find_periods(CanonicalRepresentation &CR) {
//     int iter = 0;
//     tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_old;
//     while (true) {
//         cout << "Iteration " << iter << endl;
//         auto common_fragment = CommonFragment(CR.base_interval);
//         common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
//         tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_new;
//         if (iter == 0) {
//             delta_new = parallel_naive_immediate_consequence_operator_concurrent_unordered_map(
//                 CR.program, CR.D, CR.D_index);
//         } else {
//             delta_new = fact_parallel_seminaive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
//             // delta_new = rule_parallel_seminaive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
//         }
//         // if (iter==26){
//         //     return {Interval(), nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         // }
//         iter++;
//         // print_dataset(delta_new);
//
//         bool terminate_flag = false;
//         bool new_fact_flag = false;
//         for (auto &[K, T]: delta_new) {
//             vector<Interval> diff_delta;
//             auto &[head_predicate, head_entity] = K;
//             if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
//                 diff_delta = vector(T.begin(), T.end());
//                 new_fact_flag = true;
//             } else {
//                 for (const auto &interval1: T) {
//                     vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
//                     diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
//                     new_fact_flag = true;
//                 }
//             }
//
//             for (const auto &cr_interval: diff_delta) {
//                 if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
//                     common_fragment.cr_flag = false;
//                     common_fragment.common = nullopt;
//                     terminate_flag = true;
//                     break;
//                 } else {
//                     if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
//                         if (cr_interval.right_value >= common_fragment.common->left_value) {
//                             common_fragment.common->left_value = cr_interval.right_value;
//                             common_fragment.common->left_open = !cr_interval.right_open;
//                         }
//                     } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
//                         if (cr_interval.left_value <= common_fragment.common->right_value) {
//                             common_fragment.common->right_value = cr_interval.left_value;
//                             common_fragment.common->right_open = !cr_interval.left_open;
//                         }
//                     } else {
//                         cout << "cr_interval:" << cr_interval.to_string() << endl;
//                         cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
//                         throw runtime_error("Error Happen");
//                     }
//                 }
//             }
//             if (terminate_flag) break;
//         }
//         if (!new_fact_flag) {
//             common_fragment.common->left_value = TimePoint::neg_inf();
//             common_fragment.common->right_value = TimePoint::pos_inf();
//             common_fragment.common->left_open = true;
//             common_fragment.common->right_open = true;
//
//             return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         }
//         if (!common_fragment.common.has_value() || TimePoint::abs(
//                 CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
//             TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
//             for (auto &[K,T]: delta_new) {
//                 auto &[tmp_predicate, tmp_entity] = K;
//
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            T.begin(), T.end());
//
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                             tmp_entity);
//                     }
//                     if (tmp_entity->size() > 2) {
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                 CR.D_index[tmp_predicate.name][
//                                     to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                     tmp_entity->items[j].name].push_back(tmp_entity);
//                             }
//                         }
//                     }
//                 } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            T.begin(), T.end());
//                 }
//             }
//             coalescing_d(CR.D);
//             for (auto &[K, intervals]: delta_new) {
//                 auto &[tmp_predicate, tmp_entity] = K;
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                     continue;
//                 }
//
//                 auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//                 vector<Interval> to_add;
//                 size_t original_size = intervals.size();
//
//                 for (size_t i = 0; i < original_size; ++i) {
//                     for (auto &existing_interval: existing_intervals) {
//                         if (Interval::inclusion(intervals[i], existing_interval)) {
//                             to_add.push_back(existing_interval);
//                         }
//                     }
//                 }
//
//                 intervals.grow_by(to_add.begin(), to_add.end());
//             }
//
//             for (auto &[K,T]: delta_new) {
//                 T = coalescing(T);
//             }
//             delta_old = std::move(delta_new);
//             continue;
//         }
//
//         Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
//                                    common_fragment.common->left_open, false);
//         Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
//                                     common_fragment.common->right_open);
//
//         if (varrho_left_range.left_value.is_infinite()) {
//             auto res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//             if (res.first.has_value()) {
//                 Interval varrho_right = res.first.value();
//                 auto varrho_right_dict = *res.second;
//                 unordered_map<string, vector<Interval> > right_period;
//                 Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
//                                   get_value();
//                 for (auto &[key,values]: varrho_right_dict) {
//                     for (const auto &value: values) {
//                         right_period[value].push_back(key);
//                     }
//                 }
//                 for (auto &[key,values]: right_period) {
//                     right_period[key] = coalescing(values);
//                 }
//                 return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
//             }
//         } else {
//             auto res = parallel_find_left_period_kmp(CR.D, varrho_left_range, CR);
//             if (res.first.has_value()) {
//                 if (varrho_right_range.right_value.is_infinite()) {
//                     Interval varrho_left = res.first.value();
//                     unordered_map<string, vector<Interval> > left_period;
//                     auto varrho_left_dict = *res.second;
//                     Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
//                                      get_value();
//                     for (auto &[key,values]: varrho_left_dict) {
//                         for (const auto &value: values) {
//                             left_period[value].push_back(key);
//                         }
//                     }
//                     for (auto &[key,values]: left_period) {
//                         left_period[key] = coalescing(values);
//                     }
//                     return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
//                 } else {
//                     Interval varrho_left = res.first.value();
//                     auto varrho_left_dict = *res.second;
//                     unordered_map<string, vector<Interval> > left_period;
//                     res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//                     if (res.first.has_value()) {
//                         Interval varrho_right = res.first.value();
//                         auto varrho_right_dict = *res.second;
//                         unordered_map<string, vector<Interval> > right_period;
//
//                         Value left_len =
//                                 varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
//                         for (auto &[key,values]: varrho_left_dict) {
//                             for (const auto &value: values) {
//                                 left_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: left_period) {
//                             left_period[key] = coalescing(values);
//                         }
//
//                         optional<Value> right_len =
//                                 varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
//                         for (auto &[key,values]: varrho_right_dict) {
//                             for (const auto &value: values) {
//                                 right_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: right_period) {
//                             right_period[key] = coalescing(values);
//                         }
//                         return {
//                             *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
//                             right_len
//                         };
//                     }
//                 }
//             }
//         }
//         for (auto &[K,T]: delta_new) {
//             auto &[tmp_predicate, tmp_entity] = K;
//
//             if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                 CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                        T.begin(), T.end());
//
//                 for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                     CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                         tmp_entity);
//                 }
//                 if (tmp_entity->size() > 2) {
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                             CR.D_index[tmp_predicate.name][
//                                 to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                 tmp_entity->items[j].name].push_back(tmp_entity);
//                         }
//                     }
//                 }
//             } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                 CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                        T.begin(), T.end());
//             }
//         }
//         coalescing_d(CR.D);
//         for (auto &[K, intervals]: delta_new) {
//             auto &[tmp_predicate, tmp_entity] = K;
//             if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                 std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                 continue;
//             }
//
//             auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//             vector<Interval> to_add;
//             size_t original_size = intervals.size();
//
//             for (size_t i = 0; i < original_size; ++i) {
//                 for (auto &existing_interval: existing_intervals) {
//                     if (Interval::inclusion(intervals[i], existing_interval)) {
//                         to_add.push_back(existing_interval);
//                     }
//                 }
//             }
//
//             intervals.grow_by(to_add.begin(), to_add.end());
//         }
//
//         for (auto &[K,T]: delta_new) {
//             T = coalescing(T);
//         }
//         delta_old = std::move(delta_new);
//     }
// }

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// tbb_parallel_find_periods_seminaive(CanonicalRepresentation &CR) {
//     int iter = 0;
//     tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_old;
//     while (true) {
//         cout << "Iteration " << iter << endl;
//         auto common_fragment = CommonFragment(CR.base_interval);
//         common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
//         tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_new;
//         if (iter == 0) {
//             delta_new = parallel_naive_immediate_consequence_operator_concurrent_unordered_map(CR.program, CR.D, CR.D_index);
//         } else {
//             delta_new = tbb_fact_parallel_seminaive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
//             // delta_new = tbb_rule_parallel_seminaive_immediate_consequence_operator(CR.program, CR.D, CR.D_index, delta_old);
//         }
//         // if(iter==26){
//         //     return {Interval(),nullopt,nullopt,nullopt,nullopt,nullopt,nullopt};
//         // }
//         iter++;
//         // print_dataset(delta_new);
//
//         bool terminate_flag = false;
//         bool new_fact_flag = false;
//         for (auto &[K, T]: delta_new) {
//             vector<Interval> diff_delta;
//             auto &[head_predicate, head_entity] = K;
//             if (!CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity)) {
//                 diff_delta = vector(T.begin(), T.end());
//                 new_fact_flag = true;
//             } else {
//                 for (const auto &interval1: T) {
//                     vector<Interval> diff = Interval::diff(interval1, CR.D[head_predicate][head_entity]);
//                     diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
//                     new_fact_flag = true;
//                 }
//             }
//
//             for (const auto &cr_interval: diff_delta) {
//                 if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
//                     common_fragment.cr_flag = false;
//                     common_fragment.common = nullopt;
//                     terminate_flag = true;
//                     break;
//                 } else {
//                     if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
//                         if (cr_interval.right_value >= common_fragment.common->left_value) {
//                             common_fragment.common->left_value = cr_interval.right_value;
//                             common_fragment.common->left_open = !cr_interval.right_open;
//                         }
//                     } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
//                         if (cr_interval.left_value <= common_fragment.common->right_value) {
//                             common_fragment.common->right_value = cr_interval.left_value;
//                             common_fragment.common->right_open = !cr_interval.left_open;
//                         }
//                     } else {
//                         cout << "cr_interval:" << cr_interval.to_string() << endl;
//                         cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
//                         throw runtime_error("Error Happen");
//                     }
//                 }
//             }
//             if (terminate_flag) break;
//         }
//         if (!new_fact_flag) {
//             common_fragment.common->left_value = TimePoint::neg_inf();
//             common_fragment.common->right_value = TimePoint::pos_inf();
//             common_fragment.common->left_open = true;
//             common_fragment.common->right_open = true;
//
//             return {*common_fragment.common, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
//         }
//         if (!common_fragment.common.has_value() || TimePoint::abs(
//                 CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
//             TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
//             for (auto &[K,T]: delta_new) {
//                 auto &[tmp_predicate, tmp_entity] = K;
//
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            T.begin(), T.end());
//
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                             tmp_entity);
//                     }
//                     if (tmp_entity->size() > 2) {
//                         for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                             for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                                 CR.D_index[tmp_predicate.name][
//                                     to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                     tmp_entity->items[j].name].push_back(tmp_entity);
//                             }
//                         }
//                     }
//                 } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                     CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                            T.begin(), T.end());
//                 }
//             }
//             coalescing_d(CR.D);
//             for (auto &[K, intervals]: delta_new) {
//                 auto &[tmp_predicate, tmp_entity] = K;
//                 if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                     std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                     continue;
//                 }
//
//                 auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//                 vector<Interval> to_add;
//                 size_t original_size = intervals.size();
//
//                 for (size_t i = 0; i < original_size; ++i) {
//                     for (auto &existing_interval: existing_intervals) {
//                         if (Interval::inclusion(intervals[i], existing_interval)) {
//                             to_add.push_back(existing_interval);
//                         }
//                     }
//                 }
//
//                 intervals.grow_by(to_add.begin(), to_add.end());
//             }
//
//             for (auto &[K,T]: delta_new) {
//                 T = coalescing(T);
//             }
//             delta_old = std::move(delta_new);
//             continue;
//         }
//
//         Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
//                                    common_fragment.common->left_open, false);
//         Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
//                                     common_fragment.common->right_open);
//
//         if (varrho_left_range.left_value.is_infinite()) {
//             auto res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//             if (res.first.has_value()) {
//                 Interval varrho_right = res.first.value();
//                 auto varrho_right_dict = *res.second;
//                 unordered_map<string, vector<Interval> > right_period;
//                 Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.
//                                   get_value();
//                 for (auto &[key,values]: varrho_right_dict) {
//                     for (const auto &value: values) {
//                         right_period[value].push_back(key);
//                     }
//                 }
//                 for (auto &[key,values]: right_period) {
//                     right_period[key] = coalescing(values);
//                 }
//                 return {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len};
//             }
//         } else {
//             auto res = parallel_find_left_period_kmp(CR.D, varrho_left_range, CR);
//             if (res.first.has_value()) {
//                 if (varrho_right_range.right_value.is_infinite()) {
//                     Interval varrho_left = res.first.value();
//                     unordered_map<string, vector<Interval> > left_period;
//                     auto varrho_left_dict = *res.second;
//                     Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.
//                                      get_value();
//                     for (auto &[key,values]: varrho_left_dict) {
//                         for (const auto &value: values) {
//                             left_period[value].push_back(key);
//                         }
//                     }
//                     for (auto &[key,values]: left_period) {
//                         left_period[key] = coalescing(values);
//                     }
//                     return {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt};
//                 } else {
//                     Interval varrho_left = res.first.value();
//                     auto varrho_left_dict = *res.second;
//                     unordered_map<string, vector<Interval> > left_period;
//                     res = parallel_find_right_period_kmp(CR.D, varrho_right_range, CR);
//                     if (res.first.has_value()) {
//                         Interval varrho_right = res.first.value();
//                         auto varrho_right_dict = *res.second;
//                         unordered_map<string, vector<Interval> > right_period;
//
//                         Value left_len =
//                                 varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
//                         for (auto &[key,values]: varrho_left_dict) {
//                             for (const auto &value: values) {
//                                 left_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: left_period) {
//                             left_period[key] = coalescing(values);
//                         }
//
//                         optional<Value> right_len =
//                                 varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
//                         for (auto &[key,values]: varrho_right_dict) {
//                             for (const auto &value: values) {
//                                 right_period[value].push_back(key);
//                             }
//                         }
//                         for (auto &[key,values]: right_period) {
//                             right_period[key] = coalescing(values);
//                         }
//                         return {
//                             *common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
//                             right_len
//                         };
//                     }
//                 }
//             }
//         }
//         for (auto &[K,T]: delta_new) {
//             auto &[tmp_predicate, tmp_entity] = K;
//
//             if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                 CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                        T.begin(), T.end());
//
//                 for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                     CR.D_index[tmp_predicate.name][to_string(i) + "@" + tmp_entity->items[i].name].push_back(
//                         tmp_entity);
//                 }
//                 if (tmp_entity->size() > 2) {
//                     for (size_t i = 0; i < tmp_entity->size(); ++i) {
//                         for (size_t j = i + 1; j < tmp_entity->size(); ++j) {
//                             CR.D_index[tmp_predicate.name][
//                                 to_string(i) + "@" + tmp_entity->items[i].name + "||" + to_string(j) + "@" +
//                                 tmp_entity->items[j].name].push_back(tmp_entity);
//                         }
//                     }
//                 }
//             } else if (CR.D.contains(tmp_predicate) && CR.D[tmp_predicate].contains(tmp_entity)) {
//                 CR.D[tmp_predicate][tmp_entity].insert(CR.D[tmp_predicate][tmp_entity].end(),
//                                                        T.begin(), T.end());
//             }
//         }
//         coalescing_d(CR.D);
//         for (auto &[K, intervals]: delta_new) {
//             auto &[tmp_predicate, tmp_entity] = K;
//             if (!CR.D.contains(tmp_predicate) || !CR.D[tmp_predicate].contains(tmp_entity)) {
//                 std::cerr << "Error: delta_new not contained in CR.D!" << std::endl;
//                 continue;
//             }
//
//             auto &existing_intervals = CR.D[tmp_predicate][tmp_entity];
//
//             vector<Interval> to_add;
//             size_t original_size = intervals.size();
//
//             for (size_t i = 0; i < original_size; ++i) {
//                 for (auto &existing_interval: existing_intervals) {
//                     if (Interval::inclusion(intervals[i], existing_interval)) {
//                         to_add.push_back(existing_interval);
//                     }
//                 }
//             }
//
//             intervals.grow_by(to_add.begin(), to_add.end());
//         }
//
//         for (auto &[K,T]: delta_new) {
//             T = coalescing(T);
//         }
//         delta_old = std::move(delta_new);
//     }
// }

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_seminaive_find_periods_test(ConcurrentCanonicalRepresentation &CR) {
    using PeriodResult = tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >,
                               optional<Value>, optional<Interval>,
                               optional<unordered_map<string, vector<Interval> > >, optional<Value> >;
    using Clock = std::chrono::steady_clock;
    struct TaggedFact {
        FactKey key;
        vector<Interval> intervals;
        size_t level;
    };
    struct LevelSnapshot {
        Dataset dataset;
        Index index;
    };
    struct ProfilingStats {
        atomic<long long> local_state_init_ns{0};
        atomic<long long> initial_delta_ns{0};
        atomic<long long> initial_enqueue_ns{0};
        atomic<long long> initial_coalesce_ns{0};
        atomic<long long> final_coalesce_ns{0};
        atomic<long long> detector_thread_create_ns{0};
        atomic<long long> worker_thread_create_ns{0};
        atomic<long long> try_enqueue_new_fact_ns{0};
        atomic<long long> try_enqueue_existing_fact_ns{0};
        atomic<long long> try_enqueue_existing_fact_calls{0};
        atomic<long long> try_enqueue_diff_ns{0};
        atomic<long long> try_enqueue_coalesce_diff_ns{0};
        atomic<long long> try_enqueue_merge_existing_ns{0};
        atomic<long long> try_enqueue_coalesce_work_ns{0};
        atomic<long long> try_enqueue_append_existing_ns{0};
        atomic<long long> try_enqueue_index_update_ns{0};
        atomic<long long> try_enqueue_queue_batch_ns{0};
        atomic<long long> try_enqueue_detect_lock_wait_ns{0};
        atomic<long long> try_enqueue_detect_lock_hold_ns{0};
        atomic<long long> try_enqueue_detect_batch_push_ns{0};
        atomic<long long> try_enqueue_work_queue_push_ns{0};
        atomic<long long> try_enqueue_input_intervals_total{0};
        atomic<long long> try_enqueue_input_intervals_max{0};
        atomic<long long> try_enqueue_existing_intervals_total{0};
        atomic<long long> try_enqueue_existing_intervals_max{0};
        atomic<long long> try_enqueue_diff_delta_total{0};
        atomic<long long> try_enqueue_diff_delta_max{0};
        atomic<long long> try_enqueue_work_intervals_total{0};
        atomic<long long> try_enqueue_work_intervals_max{0};
        atomic<long long> worker_pop_wait_ns{0};
        atomic<long long> worker_empty_queue_polls{0};
        atomic<long long> worker_empty_queue_poll_ns{0};
        atomic<long long> worker_level_sync_ns{0};
        atomic<long long> worker_level_lock_wait_ns{0};
        atomic<long long> worker_level_lock_hold_ns{0};
        atomic<long long> worker_rule_eval_ns{0};
        atomic<long long> worker_enqueue_children_ns{0};
        atomic<long long> detector_wait_ns{0};
        atomic<long long> detector_batch_prep_ns{0};
        atomic<long long> detector_common_update_ns{0};
        atomic<long long> detector_snapshot_copy_ns{0};
        atomic<long long> detector_snapshot_coalesce_ns{0};
        atomic<long long> detector_period_search_ns{0};
        atomic<long long> join_workers_ns{0};
        atomic<long long> join_detector_ns{0};
        atomic<long long> total_try_enqueue_ns{0};
        atomic<long long> try_enqueue_calls{0};
        atomic<long long> worker_processed_facts{0};
        atomic<long long> detector_levels_checked{0};
    };

    auto elapsed_ns = [](const Clock::time_point &start, const Clock::time_point &end) -> long long {
        return chrono::duration_cast<chrono::nanoseconds>(end - start).count();
    };
    auto ns_to_ms = [](long long ns) -> double {
        return static_cast<double>(ns) / 1'000'000.0;
    };
    auto add_elapsed = [&](atomic<long long> &target, const Clock::time_point &start) {
        target.fetch_add(elapsed_ns(start, Clock::now()), memory_order_relaxed);
    };
    auto update_max = [&](atomic<long long> &target, long long value) {
        long long current = target.load(memory_order_relaxed);
        while (current < value &&
               !target.compare_exchange_weak(current, value, memory_order_relaxed, memory_order_relaxed)) {
        }
    };

    ProfilingStats profiling;
    Clock::time_point overall_start = Clock::now();
    Clock::time_point local_state_init_start = Clock::now();

    size_t worker_num = std::max<size_t>(1, meteor::get_configured_thread_count());
    tbb::concurrent_queue<TaggedFact> work_queue;
    std::mutex fact_lock_map_mutex;
    unordered_map<FactKey, shared_ptr<std::shared_mutex> > fact_locks;
    std::shared_mutex snapshot_barrier_mutex;
    std::shared_mutex index_mutex;
    std::mutex result_mutex;
    std::mutex detect_mutex;
    std::mutex snapshot_mutex;
    std::condition_variable detect_cv;
    std::atomic<bool> stop_flag = false;
    std::atomic<long long> pending_fact_count = 0;
    optional<PeriodResult> final_result;
    map<size_t, size_t> unfinished_tasks_by_level;
    map<size_t, vector<vector<Interval> > > detect_batches;
    size_t ready_detect_level = 0;
    size_t next_detect_level = 1;
    size_t max_enqueued_level = 0;
    bool workers_finished = false;
    map<size_t, shared_ptr<LevelSnapshot> > level_snapshots;
    add_elapsed(profiling.local_state_init_ns, local_state_init_start);

    auto build_full_result = [&]() -> PeriodResult {
        Interval full_interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);
        return {full_interval, nullopt, nullopt, nullopt, nullopt, nullopt, nullopt};
    };

    auto try_set_result = [&](PeriodResult result) {
        std::lock_guard<std::mutex> lock(result_mutex);
        if (!final_result.has_value()) {
            final_result = std::move(result);
            stop_flag.store(true, memory_order_release);
        }
    };

    auto normalize_period_dict =
            [](const unordered_map<Interval, vector<string> > &period_dict) -> unordered_map<string, vector<Interval> > {
        unordered_map<string, vector<Interval> > period;
        for (auto &[key, values]: period_dict) {
            for (const auto &value: values) {
                period[value].push_back(key);
            }
        }
        for (auto &[key, values]: period) {
            values = coalescing(values);
        }
        return period;
    };

    auto advance_ready_detect_level = [&]() {
        while (ready_detect_level < max_enqueued_level) {
            size_t next_level = ready_detect_level + 1;
            auto unfinished_it = unfinished_tasks_by_level.find(next_level);
            if (unfinished_it != unfinished_tasks_by_level.end() && unfinished_it->second > 0) {
                break;
            }
            ready_detect_level = next_level;
        }
    };

    auto get_fact_lock = [&](const FactKey &key) -> shared_ptr<std::shared_mutex> {
        std::lock_guard<std::mutex> lock(fact_lock_map_mutex);
        auto &fact_lock = fact_locks[key];
        if (!fact_lock) {
            fact_lock = make_shared<std::shared_mutex>();
        }
        return fact_lock;
    };

    auto get_level_snapshot = [&](size_t level) -> shared_ptr<LevelSnapshot> {
        std::lock_guard<std::mutex> lock(snapshot_mutex);
        auto existing = level_snapshots.find(level);
        if (existing != level_snapshots.end()) {
            return existing->second;
        }

        auto snapshot = make_shared<LevelSnapshot>();
        std::unique_lock<std::shared_mutex> snapshot_barrier_lock(snapshot_barrier_mutex);

        for (auto &[predicate, entity_map]: CR.D) {
            for (auto &[entity, intervals]: entity_map) {
                snapshot->dataset[predicate][entity] = vector<Interval>(intervals.begin(), intervals.end());
            }
        }
        for (auto &[predicate, value_map]: CR.D_index) {
            for (auto &[key, entities]: value_map) {
                snapshot->index[predicate][key] = vector<optional<Entity> >(entities.begin(), entities.end());
            }
        }

        level_snapshots[level] = snapshot;
        return snapshot;
    };

    auto try_enqueue_fact = [&](const FactKey &key, const vector<Interval> &intervals, size_t level) -> bool {
        Clock::time_point try_enqueue_start = Clock::now();
        profiling.try_enqueue_calls.fetch_add(1, memory_order_relaxed);
        profiling.try_enqueue_input_intervals_total.fetch_add(static_cast<long long>(intervals.size()),
                                                              memory_order_relaxed);
        update_max(profiling.try_enqueue_input_intervals_max, static_cast<long long>(intervals.size()));
        if (intervals.empty()) {
            add_elapsed(profiling.total_try_enqueue_ns, try_enqueue_start);
            return false;
        }

        vector<Interval> diff_delta;
        vector<Interval> work_intervals;
        {
            auto &[head_predicate, head_entity] = key;
            bool is_new_fact = !CR.D.contains(head_predicate) || !CR.D[head_predicate].contains(head_entity);

            if (is_new_fact) {
                Clock::time_point new_fact_start = Clock::now();
                diff_delta = intervals;
                Clock::time_point coalesce_diff_start = Clock::now();
                diff_delta = coalescing(diff_delta);
                add_elapsed(profiling.try_enqueue_coalesce_diff_ns, coalesce_diff_start);
                work_intervals = diff_delta;
                CR.D[head_predicate][head_entity].grow_by(diff_delta.begin(), diff_delta.end());

                if (head_entity.has_value()) {
                    Clock::time_point index_update_start = Clock::now();
                    for (size_t i = 0; i < head_entity->size(); ++i) {
                        CR.D_index[head_predicate.name][to_string(i) + "@" + head_entity->items[i].name].push_back(
                            head_entity);
                    }
                    if (head_entity->size() > 2) {
                        for (size_t i = 0; i < head_entity->size(); ++i) {
                            for (size_t j = i + 1; j < head_entity->size(); ++j) {
                                CR.D_index[head_predicate.name][
                                    to_string(i) + "@" + head_entity->items[i].name + "||" + to_string(j) + "@" +
                                    head_entity->items[j].name].push_back(head_entity);
                            }
                        }
                    }
                    add_elapsed(profiling.try_enqueue_index_update_ns, index_update_start);
                }
                add_elapsed(profiling.try_enqueue_new_fact_ns, new_fact_start);
            } else {
                Clock::time_point existing_fact_start = Clock::now();
                profiling.try_enqueue_existing_fact_calls.fetch_add(1, memory_order_relaxed);
                auto &existing_intervals = CR.D[head_predicate][head_entity];
                profiling.try_enqueue_existing_intervals_total.fetch_add(
                    static_cast<long long>(existing_intervals.size()), memory_order_relaxed);
                update_max(profiling.try_enqueue_existing_intervals_max,
                           static_cast<long long>(existing_intervals.size()));
                Clock::time_point diff_start = Clock::now();
                for (const auto &interval: intervals) {
                    vector<Interval> diff = Interval::diff(interval, existing_intervals);
                    if (!diff.empty()) {
                        diff_delta.insert(diff_delta.end(), diff.begin(), diff.end());
                        // diff_delta.push_back(interval);
                    }
                }
                add_elapsed(profiling.try_enqueue_diff_ns, diff_start);

                if (diff_delta.empty()) {
                    add_elapsed(profiling.try_enqueue_existing_fact_ns, existing_fact_start);
                    add_elapsed(profiling.total_try_enqueue_ns, try_enqueue_start);
                    return false;
                }

                Clock::time_point coalesce_diff_start = Clock::now();
                diff_delta = coalescing(diff_delta);
                add_elapsed(profiling.try_enqueue_coalesce_diff_ns, coalesce_diff_start);
                profiling.try_enqueue_diff_delta_total.fetch_add(static_cast<long long>(diff_delta.size()),
                                                                 memory_order_relaxed);
                update_max(profiling.try_enqueue_diff_delta_max, static_cast<long long>(diff_delta.size()));
                vector<Interval> merged_intervals = diff_delta;
                Clock::time_point merge_existing_start = Clock::now();
                for (auto &new_interval: merged_intervals) {
                    for (const auto &existing_interval: existing_intervals) {
                        if (Interval::interval_union(new_interval, existing_interval).has_value()) {
                            auto merged_interval = Interval::interval_union(new_interval, existing_interval);
                            if (merged_interval.has_value()) {
                                new_interval = *merged_interval;
                            }
                        }
                    }
                }
                add_elapsed(profiling.try_enqueue_merge_existing_ns, merge_existing_start);


                work_intervals = merged_intervals;
                Clock::time_point coalesce_work_start = Clock::now();
                work_intervals = coalescing(work_intervals);
                add_elapsed(profiling.try_enqueue_coalesce_work_ns, coalesce_work_start);
                profiling.try_enqueue_work_intervals_total.fetch_add(static_cast<long long>(work_intervals.size()),
                                                                     memory_order_relaxed);
                update_max(profiling.try_enqueue_work_intervals_max,
                           static_cast<long long>(work_intervals.size()));
                Clock::time_point append_existing_start = Clock::now();
                existing_intervals.grow_by(work_intervals.begin(), work_intervals.end());
                add_elapsed(profiling.try_enqueue_append_existing_ns, append_existing_start);
                add_elapsed(profiling.try_enqueue_existing_fact_ns, existing_fact_start);
            }
        }

        if (diff_delta.empty()) {
            return false;
        }
        if (work_intervals.empty()) {
            work_intervals = diff_delta;
        }

        Clock::time_point queue_batch_start = Clock::now();
        {
            Clock::time_point detect_lock_wait_start = Clock::now();
            std::unique_lock<std::mutex> lock(detect_mutex);
            add_elapsed(profiling.try_enqueue_detect_lock_wait_ns, detect_lock_wait_start);

            Clock::time_point detect_lock_hold_start = Clock::now();
            ++unfinished_tasks_by_level[level];
            pending_fact_count.fetch_add(1, memory_order_acq_rel);

            Clock::time_point detect_batch_push_start = Clock::now();
            detect_batches[level].push_back(diff_delta);
            add_elapsed(profiling.try_enqueue_detect_batch_push_ns, detect_batch_push_start);
            max_enqueued_level = std::max(max_enqueued_level, level);

            lock.unlock();
            profiling.try_enqueue_detect_lock_hold_ns.fetch_add(
                    elapsed_ns(detect_lock_hold_start, Clock::now()), memory_order_relaxed);
        }

        Clock::time_point work_queue_push_start = Clock::now();
        work_queue.push({key, work_intervals, level});
        add_elapsed(profiling.try_enqueue_work_queue_push_ns, work_queue_push_start);
        add_elapsed(profiling.try_enqueue_queue_batch_ns, queue_batch_start);
        add_elapsed(profiling.total_try_enqueue_ns, try_enqueue_start);
        return true;
    };

    auto update_common_fragment = [&](CommonFragment &common_fragment, const vector<Interval> &intervals) -> bool {
        for (const auto &cr_interval: intervals) {
            if (Interval::intersection(cr_interval, common_fragment.base_interval).has_value()) {
                common_fragment.cr_flag = false;
                common_fragment.common = nullopt;
                return true;
            }
            if (cr_interval.right_value <= common_fragment.base_interval.left_value) {
                if (cr_interval.right_value >= common_fragment.common->left_value) {
                    common_fragment.common->left_value = cr_interval.right_value;
                    common_fragment.common->left_open = !cr_interval.right_open;
                }
            } else if (cr_interval.left_value >= common_fragment.base_interval.right_value) {
                if (cr_interval.left_value <= common_fragment.common->right_value) {
                    common_fragment.common->right_value = cr_interval.left_value;
                    common_fragment.common->right_open = !cr_interval.left_open;
                }
            } else {
                cout << "cr_interval:" << cr_interval.to_string() << endl;
                cout << "common_fragment.common:" << common_fragment.common->to_string() << endl;
                throw runtime_error("Error Happen");
            }
        }
        return false;
    };

    auto detect_periods = [&]() {
        while (!stop_flag.load(memory_order_acquire)) {
            vector<vector<Interval> > current_level_facts;
            {
                std::unique_lock<std::mutex> lock(detect_mutex);
                Clock::time_point detector_wait_start = Clock::now();
                detect_cv.wait(lock, [&]() {
                    return stop_flag.load(memory_order_acquire) ||
                           ready_detect_level >= next_detect_level ||
                           workers_finished;
                });
                add_elapsed(profiling.detector_wait_ns, detector_wait_start);

                if (stop_flag.load(memory_order_acquire)) {
                    return;
                }

                if (workers_finished && next_detect_level > max_enqueued_level) {
                    try_set_result(build_full_result());
                    return;
                }

                if (workers_finished) {
                    ready_detect_level = std::max(ready_detect_level, max_enqueued_level);
                }

                if (ready_detect_level < next_detect_level) {
                    continue;
                }

                Clock::time_point batch_prep_start = Clock::now();
                auto batch_it = detect_batches.find(next_detect_level);
                if (batch_it != detect_batches.end()) {
                    current_level_facts = std::move(batch_it->second);
                    detect_batches.erase(batch_it);
                }
                add_elapsed(profiling.detector_batch_prep_ns, batch_prep_start);
            }
            // std::cout << "Detecting periods at level " << next_detect_level << " with " << current_level_facts.size()
            //           << " batches of facts." << std::endl;
            CommonFragment common_fragment(CR.base_interval);
            common_fragment.common = Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true);

            bool new_fact_flag = false;
            bool terminate_flag = false;
            Clock::time_point common_update_start = Clock::now();
            for (auto &intervals: current_level_facts) {
                new_fact_flag = true;
                terminate_flag = update_common_fragment(common_fragment, intervals);
                if (terminate_flag) {
                    break;
                }
            }
            add_elapsed(profiling.detector_common_update_ns, common_update_start);
            profiling.detector_levels_checked.fetch_add(1, memory_order_relaxed);
            ++next_detect_level;

            if (!new_fact_flag) {
                if (workers_finished && next_detect_level > max_enqueued_level + 1) {
                    try_set_result(build_full_result());
                    return;
                }
                continue;
            }

            if (!common_fragment.common.has_value() ||
                TimePoint::abs(CR.min_x - common_fragment.common->left_value) <= TimePoint(2 * CR.w) ||
                TimePoint::abs(common_fragment.common->right_value - CR.max_x) <= TimePoint(2 * CR.w)) {
                continue;
            }

            Interval varrho_left_range(common_fragment.common->left_value, CR.min_x,
                                       common_fragment.common->left_open, false);
            Interval varrho_right_range(CR.max_x, common_fragment.common->right_value, false,
                                        common_fragment.common->right_open);

            Clock::time_point period_search_start = Clock::now();
            Dataset snapshot_dataset;
            Clock::time_point snapshot_copy_start = Clock::now();
            for (auto &[predicate, entity_map]: CR.D) {
                for (auto &[entity, intervals]: entity_map) {
                    snapshot_dataset[predicate][entity] = vector<Interval>(intervals.begin(), intervals.end());
                }
            }
            add_elapsed(profiling.detector_snapshot_copy_ns, snapshot_copy_start);
            long long snapshot_copy_ns = elapsed_ns(snapshot_copy_start, Clock::now());
            Clock::time_point snapshot_coalesce_start = Clock::now();
            coalescing_d(snapshot_dataset);
            add_elapsed(profiling.detector_snapshot_coalesce_ns, snapshot_coalesce_start);
            long long snapshot_coalesce_ns = elapsed_ns(snapshot_coalesce_start, Clock::now());
            CanonicalRepresentation snapshot_cr(snapshot_dataset, CR.program);
            snapshot_cr.w = CR.w;
            snapshot_cr.z = CR.z;
            snapshot_cr.gcd = CR.gcd;
            snapshot_cr.points = CR.points;
            snapshot_cr.min_x = CR.min_x;
            snapshot_cr.max_x = CR.max_x;
            snapshot_cr.base_interval = CR.base_interval;
            snapshot_cr.left_initial_intervals = CR.left_initial_intervals;
            snapshot_cr.right_initial_intervals = CR.right_initial_intervals;
            snapshot_cr.pattern_num = CR.pattern_num;
            snapshot_cr.pattern_len = CR.pattern_len;
            snapshot_cr.left_dict = CR.left_dict;
            snapshot_cr.right_dict = CR.right_dict;
            bool period_found = false;
            if (varrho_left_range.left_value.is_infinite()) {
                auto res = find_right_period_kmp(snapshot_cr.D, varrho_right_range, snapshot_cr);
                if (res.first.has_value()) {
                    Interval varrho_right = res.first.value();
                    auto right_period = normalize_period_dict(*res.second);
                    Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                    add_elapsed(profiling.detector_period_search_ns, period_search_start);
                    period_found = true;
                    // long long period_search_ns = elapsed_ns(period_search_start, Clock::now());
                    // std::cout << "[detector iteration] level=" << (next_detect_level - 1)
                    //           << " found=true"
                    //           << " snapshot_copy_ms=" << ns_to_ms(snapshot_copy_ns)
                    //           << " snapshot_coalesce_ms=" << ns_to_ms(snapshot_coalesce_ns)
                    //           << " period_search_ms=" << ns_to_ms(period_search_ns)
                    //           << " total_ms=" << ns_to_ms(snapshot_copy_ns + snapshot_coalesce_ns + period_search_ns)
                    //           << std::endl;
                    try_set_result(
                        {*common_fragment.common, nullopt, nullopt, nullopt, varrho_right, right_period, right_len});
                    return;
                }
            } else {
                auto left_res = find_left_period_kmp(snapshot_cr.D, varrho_left_range, snapshot_cr);
                if (left_res.first.has_value()) {
                    Interval varrho_left = left_res.first.value();
                    auto left_period = normalize_period_dict(*left_res.second);
                    Value left_len = varrho_left.right_value.get_value() - varrho_left.left_value.get_value();
                    if (varrho_right_range.right_value.is_infinite()) {
                        add_elapsed(profiling.detector_period_search_ns, period_search_start);
                        period_found = true;
                        // long long period_search_ns = elapsed_ns(period_search_start, Clock::now());
                        // std::cout << "[detector iteration] level=" << (next_detect_level - 1)
                        //           << " found=true"
                        //           << " snapshot_copy_ms=" << ns_to_ms(snapshot_copy_ns)
                        //           << " snapshot_coalesce_ms=" << ns_to_ms(snapshot_coalesce_ns)
                        //           << " period_search_ms=" << ns_to_ms(period_search_ns)
                        //           << " total_ms=" << ns_to_ms(snapshot_copy_ns + snapshot_coalesce_ns + period_search_ns)
                        //           << std::endl;
                        try_set_result(
                            {*common_fragment.common, varrho_left, left_period, left_len, nullopt, nullopt, nullopt});
                        return;
                    }

                    auto right_res = find_right_period_kmp(snapshot_cr.D, varrho_right_range, snapshot_cr);
                    if (right_res.first.has_value()) {
                        Interval varrho_right = right_res.first.value();
                        auto right_period = normalize_period_dict(*right_res.second);
                        Value right_len = varrho_right.right_value.get_value() - varrho_right.left_value.get_value();
                        add_elapsed(profiling.detector_period_search_ns, period_search_start);
                        period_found = true;
                        // long long period_search_ns = elapsed_ns(period_search_start, Clock::now());
                        // std::cout << "[detector iteration] level=" << (next_detect_level - 1)
                        //           << " found=true"
                        //           << " snapshot_copy_ms=" << ns_to_ms(snapshot_copy_ns)
                        //           << " snapshot_coalesce_ms=" << ns_to_ms(snapshot_coalesce_ns)
                        //           << " period_search_ms=" << ns_to_ms(period_search_ns)
                        //           << " total_ms=" << ns_to_ms(snapshot_copy_ns + snapshot_coalesce_ns + period_search_ns)
                        //           << std::endl;
                        try_set_result(
                            {*common_fragment.common, varrho_left, left_period, left_len, varrho_right, right_period,
                             right_len});
                        return;
                    }
                }
            }
            add_elapsed(profiling.detector_period_search_ns, period_search_start);
            if (!period_found) {
                // long long period_search_ns = elapsed_ns(period_search_start, Clock::now());
                // std::cout << "[detector iteration] level=" << (next_detect_level - 1)
                //           << " found=false"
                //           << " snapshot_copy_ms=" << ns_to_ms(snapshot_copy_ns)
                //           << " snapshot_coalesce_ms=" << ns_to_ms(snapshot_coalesce_ns)
                //           << " period_search_ms=" << ns_to_ms(period_search_ns)
                //           << " total_ms=" << ns_to_ms(snapshot_copy_ns + snapshot_coalesce_ns + period_search_ns)
                //           << std::endl;
            }
        }
    };

    auto worker = [&](size_t /*thread_id*/) {
        while (!stop_flag.load(memory_order_acquire)) {
            TaggedFact current_fact;
            Clock::time_point pop_wait_start = Clock::now();
            if (!work_queue.try_pop(current_fact)) {
                add_elapsed(profiling.worker_pop_wait_ns, pop_wait_start);
                profiling.worker_empty_queue_polls.fetch_add(1, memory_order_relaxed);
                add_elapsed(profiling.worker_empty_queue_poll_ns, pop_wait_start);
                if (pending_fact_count.load(memory_order_acquire) == 0) {
                    return;
                }
                this_thread::yield();
                continue;
            }
            add_elapsed(profiling.worker_pop_wait_ns, pop_wait_start);
            profiling.worker_processed_facts.fetch_add(1, memory_order_relaxed);

            Dataset delta_old;
            delta_old[current_fact.key.predicate][current_fact.key.entity] = current_fact.intervals;
            tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > local_delta_new;

            {
                Clock::time_point rule_eval_start = Clock::now();
                for (auto &rule: CR.program) {
                    tbb_concurrent_seminaive_join_single_fact(
                        rule, CR.D, delta_old, local_delta_new, CR.D_index);
                }
                add_elapsed(profiling.worker_rule_eval_ns, rule_eval_start);
            }

            Clock::time_point enqueue_children_start = Clock::now();
            for (auto &[new_key, new_intervals]: local_delta_new) {
                vector<Interval> intervals(new_intervals.begin(), new_intervals.end());
                if (!intervals.empty()) {
                    try_enqueue_fact(new_key, intervals, current_fact.level + 1);
                }
            }
            add_elapsed(profiling.worker_enqueue_children_ns, enqueue_children_start);

            Clock::time_point level_sync_start = Clock::now();
            {
                Clock::time_point level_lock_wait_start = Clock::now();
                std::unique_lock<std::mutex> lock(detect_mutex);
                add_elapsed(profiling.worker_level_lock_wait_ns, level_lock_wait_start);

                Clock::time_point level_lock_hold_start = Clock::now();
                auto unfinished_it = unfinished_tasks_by_level.find(current_fact.level);
                if (unfinished_it != unfinished_tasks_by_level.end() && unfinished_it->second > 0) {
                    --unfinished_it->second;
                }
                pending_fact_count.fetch_sub(1, memory_order_acq_rel);
                advance_ready_detect_level();

                lock.unlock();
                profiling.worker_level_lock_hold_ns.fetch_add(
                        elapsed_ns(level_lock_hold_start, Clock::now()), memory_order_relaxed);
            }
            add_elapsed(profiling.worker_level_sync_ns, level_sync_start);
            detect_cv.notify_one();
        }
    };

    Clock::time_point initial_enqueue_start = Clock::now();
    Clock::time_point initial_coalesce_start = Clock::now();
    coalescing_d(CR.D, worker_num);
    add_elapsed(profiling.initial_coalesce_ns, initial_coalesce_start);
    for (auto &[predicate, entity_map]: CR.D) {
        for (auto &[entity, intervals]: entity_map) {
            vector<Interval> seed_intervals(intervals.begin(), intervals.end());
            if (seed_intervals.empty()) {
                continue;
            }
            {
                std::lock_guard<std::mutex> lock(detect_mutex);
                ++unfinished_tasks_by_level[1];
                pending_fact_count.fetch_add(1, memory_order_acq_rel);
                max_enqueued_level = std::max(max_enqueued_level, static_cast<size_t>(1));
            }
            work_queue.push({FactKey{predicate, entity}, std::move(seed_intervals), 1});
        }
    }
    add_elapsed(profiling.initial_enqueue_ns, initial_enqueue_start);

    Clock::time_point detector_thread_create_start = Clock::now();
    std::thread detector_thread(detect_periods);
    add_elapsed(profiling.detector_thread_create_ns, detector_thread_create_start);
    vector<std::thread> workers;
    workers.reserve(worker_num);
    Clock::time_point worker_thread_create_start = Clock::now();
    for (size_t i = 0; i < worker_num; ++i) {
        workers.emplace_back(worker, i);
    }
    add_elapsed(profiling.worker_thread_create_ns, worker_thread_create_start);

    Clock::time_point join_workers_start = Clock::now();
    for (auto &thread: workers) {
        if (thread.joinable()) {
            thread.join();
        }
    }
    add_elapsed(profiling.join_workers_ns, join_workers_start);

    {
        std::lock_guard<std::mutex> lock(detect_mutex);
        workers_finished = true;
        ready_detect_level = std::max(ready_detect_level, max_enqueued_level);
    }
    detect_cv.notify_one();
    Clock::time_point join_detector_start = Clock::now();
    if (detector_thread.joinable()) {
        detector_thread.join();
    }
    add_elapsed(profiling.join_detector_ns, join_detector_start);
    Clock::time_point final_coalesce_start = Clock::now();
    coalescing_d(CR.D, worker_num);
    add_elapsed(profiling.final_coalesce_ns, final_coalesce_start);
    std::cout << "[coalescing_d profiling] parallel_seminaive_find_periods_test" << std::endl;
    std::cout << "  [initial_coalescing_d] ms: "
              << ns_to_ms(profiling.initial_coalesce_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "  [final_coalescing_d] ms: "
              << ns_to_ms(profiling.final_coalesce_ns.load(memory_order_relaxed)) << std::endl;
    long long total_wall_ns = elapsed_ns(overall_start, Clock::now());
    long long startup_total_ns = profiling.local_state_init_ns.load(memory_order_relaxed) +
                                 profiling.initial_delta_ns.load(memory_order_relaxed) +
                                 profiling.initial_enqueue_ns.load(memory_order_relaxed) +
                                 profiling.detector_thread_create_ns.load(memory_order_relaxed) +
                                 profiling.worker_thread_create_ns.load(memory_order_relaxed);
    long long try_enqueue_total_ns = profiling.total_try_enqueue_ns.load(memory_order_relaxed);
    long long try_enqueue_calls = profiling.try_enqueue_calls.load(memory_order_relaxed);
    long long try_enqueue_existing_fact_calls =
            profiling.try_enqueue_existing_fact_calls.load(memory_order_relaxed);
    long long worker_total_ns = profiling.worker_pop_wait_ns.load(memory_order_relaxed) +
                                profiling.worker_level_sync_ns.load(memory_order_relaxed) +
                                profiling.worker_rule_eval_ns.load(memory_order_relaxed) +
                                profiling.worker_enqueue_children_ns.load(memory_order_relaxed);
    long long detector_total_ns = profiling.detector_wait_ns.load(memory_order_relaxed) +
                                  profiling.detector_batch_prep_ns.load(memory_order_relaxed) +
                                  profiling.detector_common_update_ns.load(memory_order_relaxed) +
                                  profiling.detector_snapshot_copy_ns.load(memory_order_relaxed) +
                                  profiling.detector_snapshot_coalesce_ns.load(memory_order_relaxed) +
                                  profiling.detector_period_search_ns.load(memory_order_relaxed);
    long long join_total_ns = profiling.join_workers_ns.load(memory_order_relaxed) +
                              profiling.join_detector_ns.load(memory_order_relaxed);

    std::cout << "[profiling] parallel_seminaive_find_periods_test" << std::endl;
    std::cout << "  total_wall_ms: " << ns_to_ms(total_wall_ns) << std::endl;
    
    std::cout << "  [Startup] total_ms: " << ns_to_ms(startup_total_ns) << std::endl;
    std::cout << "    [local_state_init] ms: "
              << ns_to_ms(profiling.local_state_init_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [parallel_naive_immediate_consequence_operator] initial_delta_ms: "
              << ns_to_ms(profiling.initial_delta_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [try_enqueue_fact] initial_enqueue_ms: "
              << ns_to_ms(profiling.initial_enqueue_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [create_detector_thread] ms: "
              << ns_to_ms(profiling.detector_thread_create_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [create_worker_threads] ms: "
              << ns_to_ms(profiling.worker_thread_create_ns.load(memory_order_relaxed)) << std::endl;
    
    std::cout << "  [try_enqueue_fact] total_ms: " << ns_to_ms(try_enqueue_total_ns)
              << " (calls=" << try_enqueue_calls << ")" << std::endl;
    std::cout << "    [new_fact_branch] ms: "
              << ns_to_ms(profiling.try_enqueue_new_fact_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [existing_fact_branch] ms: "
              << ns_to_ms(profiling.try_enqueue_existing_fact_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [diff_against_existing] ms: "
              << ns_to_ms(profiling.try_enqueue_diff_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [coalesce_diff_delta] ms: "
              << ns_to_ms(profiling.try_enqueue_coalesce_diff_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [merge_with_existing] ms: "
              << ns_to_ms(profiling.try_enqueue_merge_existing_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [coalesce_work_intervals] ms: "
              << ns_to_ms(profiling.try_enqueue_coalesce_work_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [append_to_existing] ms: "
              << ns_to_ms(profiling.try_enqueue_append_existing_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [index_update] ms: "
              << ns_to_ms(profiling.try_enqueue_index_update_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [queue_and_detect_batch] ms: "
              << ns_to_ms(profiling.try_enqueue_queue_batch_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [detect_mutex_wait] ms: "
              << ns_to_ms(profiling.try_enqueue_detect_lock_wait_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [detect_mutex_hold] ms: "
              << ns_to_ms(profiling.try_enqueue_detect_lock_hold_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [detect_batch_push] ms: "
              << ns_to_ms(profiling.try_enqueue_detect_batch_push_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [work_queue_push] ms: "
              << ns_to_ms(profiling.try_enqueue_work_queue_push_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [input_intervals] avg/max: "
              << (try_enqueue_calls > 0
                      ? static_cast<double>(profiling.try_enqueue_input_intervals_total.load(memory_order_relaxed)) /
                            static_cast<double>(try_enqueue_calls)
                      : 0.0)
              << "/" << profiling.try_enqueue_input_intervals_max.load(memory_order_relaxed) << std::endl;
    std::cout << "    [existing_intervals] avg/max: "
              << (try_enqueue_existing_fact_calls > 0
                      ? static_cast<double>(profiling.try_enqueue_existing_intervals_total.load(memory_order_relaxed)) /
                            static_cast<double>(try_enqueue_existing_fact_calls)
                      : 0.0)
              << "/" << profiling.try_enqueue_existing_intervals_max.load(memory_order_relaxed) << std::endl;
    std::cout << "    [diff_delta_size] avg/max: "
              << (try_enqueue_existing_fact_calls > 0
                      ? static_cast<double>(profiling.try_enqueue_diff_delta_total.load(memory_order_relaxed)) /
                            static_cast<double>(try_enqueue_existing_fact_calls)
                      : 0.0)
              << "/" << profiling.try_enqueue_diff_delta_max.load(memory_order_relaxed) << std::endl;
    std::cout << "    [work_intervals] avg/max: "
              << (try_enqueue_existing_fact_calls > 0
                      ? static_cast<double>(profiling.try_enqueue_work_intervals_total.load(memory_order_relaxed)) /
                            static_cast<double>(try_enqueue_existing_fact_calls)
                      : 0.0)
              << "/" << profiling.try_enqueue_work_intervals_max.load(memory_order_relaxed) << std::endl;
    
    std::cout << "  [worker] total_ms: " << ns_to_ms(worker_total_ns) << std::endl;
    std::cout << "    [queue_pop] wait_ms: "
              << ns_to_ms(profiling.worker_pop_wait_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [empty_queue_polls]: "
              << profiling.worker_empty_queue_polls.load(memory_order_relaxed) << std::endl;
    std::cout << "      [empty_queue_poll_ms]: "
              << ns_to_ms(profiling.worker_empty_queue_poll_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [level_sync] ms: "
              << ns_to_ms(profiling.worker_level_sync_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [level_sync_mutex_wait] ms: "
              << ns_to_ms(profiling.worker_level_lock_wait_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "      [level_sync_mutex_hold] ms: "
              << ns_to_ms(profiling.worker_level_lock_hold_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [rule_eval] ms: "
              << ns_to_ms(profiling.worker_rule_eval_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [enqueue_children] ms: "
              << ns_to_ms(profiling.worker_enqueue_children_ns.load(memory_order_relaxed)) << std::endl;
    
    std::cout << "  [detector] total_ms: " << ns_to_ms(detector_total_ns) << std::endl;
    std::cout << "    [wait] ms: "
              << ns_to_ms(profiling.detector_wait_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [batch_prep] ms: "
              << ns_to_ms(profiling.detector_batch_prep_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [common_update] ms: "
              << ns_to_ms(profiling.detector_common_update_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [snapshot_copy] ms: "
              << ns_to_ms(profiling.detector_snapshot_copy_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [snapshot_coalesce] ms: "
              << ns_to_ms(profiling.detector_snapshot_coalesce_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [period_search] ms: "
              << ns_to_ms(profiling.detector_period_search_ns.load(memory_order_relaxed)) << std::endl;
    
    std::cout << "  [join] total_ms: " << ns_to_ms(join_total_ns) << std::endl;
    std::cout << "    [worker_threads] ms: "
              << ns_to_ms(profiling.join_workers_ns.load(memory_order_relaxed)) << std::endl;
    std::cout << "    [detector_thread] ms: "
              << ns_to_ms(profiling.join_detector_ns.load(memory_order_relaxed)) << std::endl;
    
    std::cout << "  worker_processed_facts: " << profiling.worker_processed_facts.load(memory_order_relaxed) << std::endl;
    std::cout << "  detector_levels_checked: " << profiling.detector_levels_checked.load(memory_order_relaxed) << std::endl;

    if (final_result.has_value()) {
        return std::move(*final_result);
    }
    return build_full_result();
}
