//
// Created by Alex on 2025/12/31.
//

#ifndef METEOR_CPP_RULER_INTERVAL_H
#define METEOR_CPP_RULER_INTERVAL_H
#include <numeric>
#include <set>
#include <cmath>
#include <algorithm>
#include <sstream>

#include "../type.h"
#include "../classes/TimePoint.h"
#include "../classes/Entity.h"
#include "../classes/Predicate.h"
#include "../classes/Interval.h"
#include "../classes/Literal.h"

using boost::multiprecision::round;


inline long long gcd_ll(long long a, long long b) {
    return std::gcd(a, b);
}

inline int decimal_precision(Value x) {
    std::ostringstream oss;
    oss << std::fixed << x;
    std::string s = oss.str();
    auto pos = s.find('.');
    if (pos == std::string::npos) return 0;
    return s.size() - pos - 1;
}

inline void construct_left_right_pattern(
    set<TimePoint> &points_set,
    Value gcd,
    unordered_map<string, Value> &left_interval_search_dict,
    unordered_map<string, Value> &right_interval_search_dict
) {
    /* ---------- points ---------- */
    vector<Value> points;
    for (auto tp: points_set) {
        if (tp.is_finite()) {
            points.push_back(tp.get_value());
        }
    }
    if (points.empty()) return;

    sort(points.begin(), points.end());

    /* ---------- build pattern ---------- */
    Value left_end_point = points.front();
    Value right_end_point = points.front() + gcd;

    set<Value> pattern;
    pattern.insert(left_end_point);
    pattern.insert(right_end_point);

    for (const auto &item: points) {
        Value diff = item - left_end_point;

        // divmod(diff, gcd)
        Value a = floor(diff / gcd);
        Value b = diff - a * gcd;

        if (a == Value(0)) {
            continue;
        } else {
            pattern.insert(b);
        }
    }

    vector<Value> pattern_vec(pattern.begin(), pattern.end());
    sort(pattern_vec.begin(), pattern_vec.end());

    /* ---------- intervals ---------- */
    vector<Value> intervals;
    for (size_t i = 0; i + 1 < pattern_vec.size(); ++i) {
        intervals.push_back(pattern_vec[i + 1] - pattern_vec[i]);
    }

    /* ============================================================
     * right_interval_search_dict
     * ============================================================ */
    right_interval_search_dict.clear();
    vector<string> pattern_str;

    for (size_t i = 0; i < intervals.size(); ++i) {
        pattern_str.push_back(intervals[i].convert_to<string>());

        string key;
        for (size_t k = 0; k < pattern_str.size(); ++k) {
            if (k) key += "#";
            key += pattern_str[k];
        }

        if (i == intervals.size() - 1) {
            right_interval_search_dict[key] = intervals[0];
        } else {
            right_interval_search_dict[key] = intervals[i + 1];
        }
    }

    /* ============================================================
     * left_interval_search_dict
     * ============================================================ */
    left_interval_search_dict.clear();
    pattern_str.clear();

    for (int i = static_cast<int>(intervals.size()) - 1; i >= 0; --i) {
        pattern_str.insert(
            pattern_str.begin(),
            intervals[i].convert_to<string>()
        );

        string key;
        for (size_t k = 0; k < pattern_str.size(); ++k) {
            if (k) key += "#";
            key += pattern_str[k];
        }

        if (i == 0) {
            left_interval_search_dict[key] = intervals.back();
        } else {
            left_interval_search_dict[key] = intervals[i - 1];
        }
    }

    /* ---------- empty fallback ---------- */
    if (left_interval_search_dict.empty()) {
        left_interval_search_dict["1.0"] = Value(1);
    }
    if (right_interval_search_dict.empty()) {
        right_interval_search_dict["1.0"] = Value(1);
    }
}

inline bool interval_intesection_intervallist(Interval target, vector<Interval> interval_list) {
    for (auto interval: interval_list) {
        optional<Interval> inter = Interval::intersection(target, interval);
        if (inter.has_value()) {
            return true;
        }
    }
    return false;
}

inline bool interval_inclusion_intervallist(const Interval& target, const vector<Interval>& interval_list) {
    for (const auto& interval: interval_list) {
        if (Interval::inclusion(target, interval)) {
            return true;
        }
    }
    return false;
}

inline bool interval_inclusion_intervallist_sorted(const Interval& target, const vector<Interval>& interval_list) {
    if (interval_list.empty()) {
        return false;
    }

    // interval_list is sorted by left endpoint; binary-search the last left <= target.left.
    size_t lo = 0;
    size_t hi = interval_list.size();
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (interval_list[mid].left_value <= target.left_value) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    if (lo == 0) {
        return false;
    }

    const Interval& candidate = interval_list[lo - 1];
    return Interval::inclusion(target, candidate);
}

inline bool interval_inclusion_intervallist(const Interval& target, const tbb::concurrent_vector<Interval>& interval_list) {
    for (const auto& interval: interval_list) {
        if (Interval::inclusion(target, interval)) {
            return true;
        }
    }
    return false;
}

inline bool interval_inclusion_intervallist_sorted(const Interval& target, const tbb::concurrent_vector<Interval>& interval_list) {
    if (interval_list.empty()) {
        return false;
    }

    // interval_list is sorted by left endpoint; binary-search the last left <= target.left.
    size_t lo = 0;
    size_t hi = interval_list.size();
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (interval_list[mid].left_value <= target.left_value) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    if (lo == 0) {
        return false;
    }

    const Interval& candidate = interval_list[lo - 1];
    return Interval::inclusion(target, candidate);
}

inline void get_initial_ruler_intervals(set<TimePoint> &points_set, Value gcd,
                                        vector<Interval> &left_initial_intervals,
                                        vector<Interval> &right_initial_intervals,
                                        size_t &pattern_num,
                                        vector<Value> &pattern_len) {
    vector<Value> points;
    for (auto tp: points_set) {
        if (tp.is_finite()) {
            points.push_back(tp.get_value());
        }
    }
    sort(points.begin(), points.end());
    Value left_end_point = points[0];
    Value right_end_point = points[0] - gcd;
    set<Value> pattern;
    pattern.insert(left_end_point);
    pattern.insert(right_end_point);

    for (const auto &item: points) {
        Value diff = item - left_end_point;

        // divmod(diff, gcd)
        Value a = floor(diff / gcd);
        Value b = diff - a * gcd;

        if (b == Value(0)) {
            continue;
        } else {
            pattern.insert(item - gcd * (a + Value(1)));
        }
    }

    vector<Value> pattern_vec(pattern.begin(), pattern.end());
    sort(pattern_vec.begin(), pattern_vec.end());

    for (size_t i = 0; i < pattern_vec.size(); ++i) {
        if (i == pattern_vec.size() - 1) {
            left_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i], false, false);
        } else {
            left_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i], false, false);
            left_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i + 1], true, true);
        }
    }

    /* ============================================================
     * 右侧 initial intervals
     * ============================================================ */

    left_end_point = points.back();
    right_end_point = points.back() + gcd;

    pattern.clear();
    pattern.insert(left_end_point);
    pattern.insert(right_end_point);

    for (const auto &item: points) {
        Value diff = right_end_point - item;

        // divmod(diff, gcd)
        Value a = floor(diff / gcd);
        Value b = diff - a * gcd;

        if (b == Value(0)) {
            continue;
        } else {
            pattern.insert(item + gcd * a);
        }
    }

    pattern_vec.assign(pattern.begin(), pattern.end());
    sort(pattern_vec.begin(), pattern_vec.end());

    pattern_len.clear();
    for (size_t i = 1; i < pattern_vec.size(); ++i) {
        pattern_len.push_back(pattern_vec[i] - pattern_vec[i - 1]);
    }
    pattern_num = pattern_len.size();

    for (size_t i = 0; i < pattern_vec.size(); ++i) {
        if (i == pattern_vec.size() - 1) {
            right_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i], false, false);
        } else {
            right_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i], false, false);
            right_initial_intervals.emplace_back(
                pattern_vec[i], pattern_vec[i + 1], true, true);
        }
    }
}

inline void get_dataset_points_x(const Dataset &D, set<TimePoint> &points, TimePoint &min_x, TimePoint &max_x) {
    max_x = TimePoint::neg_inf();
    min_x = TimePoint::pos_inf();
    points.clear();
    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (auto interval: intervals) {
                if (interval.left_value.is_finite()) {
                    points.insert(interval.left_value);
                    max_x = max_x > interval.left_value ? max_x : interval.left_value;
                    min_x = min_x < interval.left_value ? min_x : interval.left_value;
                }
                if (interval.right_value.is_finite()) {
                    points.insert(interval.right_value);
                    max_x = max_x > interval.right_value ? max_x : interval.right_value;
                    min_x = min_x < interval.right_value ? min_x : interval.right_value;
                }
            }
        }
    }
}

inline void get_dataset_points_x(const ConcurrentDataset &D, set<TimePoint> &points, TimePoint &min_x, TimePoint &max_x) {
    max_x = TimePoint::neg_inf();
    min_x = TimePoint::pos_inf();
    points.clear();
    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (auto interval: intervals) {
                if (interval.left_value.is_finite()) {
                    points.insert(interval.left_value);
                    max_x = max_x > interval.left_value ? max_x : interval.left_value;
                    min_x = min_x < interval.left_value ? min_x : interval.left_value;
                }
                if (interval.right_value.is_finite()) {
                    points.insert(interval.right_value);
                    max_x = max_x > interval.right_value ? max_x : interval.right_value;
                    min_x = min_x < interval.right_value ? min_x : interval.right_value;
                }
            }
        }
    }
}

inline void collect_literal_numbers(Literal &literal, set<Value> &numbers) {
    if (literal.type == SINGLE) {
        auto single = dynamic_cast<SingleLiteral *>(&literal);
        for (auto op: single->operators) {
            if (op.interval.left_value.is_finite())
                numbers.insert(op.interval.left_value.get_value().convert_to<Value>());
            if (op.interval.right_value.is_finite())
                numbers.insert(op.interval.right_value.get_value().convert_to<Value>());
        }
    } else if (literal.type == BINARY) {
        auto binary = dynamic_cast<BinaryLiteral *>(&literal);
        if (binary->opt.interval.left_value.is_finite())
            numbers.insert(binary->opt.interval.left_value.get_value().convert_to<Value>());
        if (binary->opt.interval.right_value.is_finite())
            numbers.insert(binary->opt.interval.right_value.get_value().convert_to<Value>());
    }
}

inline void get_gcd(vector<Rule> program, Value &z, Value &gcd) {
    set<Value> numbers;
    /* 1. 收集所有数值 */
    for (auto &rule: program) {
        collect_literal_numbers(rule.head, numbers);
        for (auto &lit: rule.body) {
            collect_literal_numbers(*lit, numbers);
        }
    }

    /* 2. numbers 为空 */
    if (numbers.empty()) {
        z = 1;
        gcd = 1;
        return;
    }

    /* 3. 计算最大值 */
    z = *numbers.rbegin();

    /* 4. 判断是否有小数 */
    int max_precision = 0;
    for (auto v: numbers) {
        max_precision = std::max(max_precision, decimal_precision(v));
    }

    /* 5. 无小数：直接 gcd */
    if (max_precision == 0) {
        auto it = numbers.begin();
        long long g = static_cast<long long>(*it);
        ++it;
        for (; it != numbers.end(); ++it) {
            g = gcd_ll(g, static_cast<long long>(*it));
        }
        gcd = static_cast<Value>(g);
        return;
    }

    /* 6. 有小数：放大 → gcd → 缩小 */
    long long aug = static_cast<long long>(std::pow(10, max_precision));

    auto it = numbers.begin();
    long long g = round((*it) * aug).convert_to<long long>();
    ++it;
    for (; it != numbers.end(); ++it) {
        g = gcd_ll(g, round((*it) * aug).convert_to<long long>());
    }

    gcd = static_cast<Value>(g) / aug;
}

#endif //METEOR_CPP_RULER_INTERVAL_H
