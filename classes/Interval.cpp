//
// Created by Alex on 2025/12/19.
//

#include "Interval.h"

#include <utility>

/*
    Return the union of two interval lists
        Args:
            intervals1 (a list of Interval instances):
            intervals2 (a list of Interval instances):

        Returns:
            a list of Interval instances
 */
vector<Interval> Interval::list_union(const vector<Interval>& intervals1,const vector<Interval>& intervals2) {
    // if one of the interval lists is empty, return the other one
    if (intervals1.empty()) return intervals2;
    if (intervals2.empty()) return intervals1;

    // Combine intervals
    vector<Interval> all_intervals;
    all_intervals.reserve(intervals1.size() + intervals2.size());
    all_intervals.insert(all_intervals.end(), intervals1.begin(), intervals1.end());
    all_intervals.insert(all_intervals.end(), intervals2.begin(), intervals2.end());

    // Sort by left_value
    std::sort(all_intervals.begin(), all_intervals.end(),
              [](const Interval &a, const Interval &b) {
                  return a.left_value < b.left_value;
              });

    if (all_intervals.empty()) {
        return {};
    }

    // Initialize result with first interval
    vector<Interval> result;
    result.push_back(all_intervals[0]);

    for (size_t i = 1; i < all_intervals.size(); ++i) {
        const Interval &current = all_intervals[i];
        Interval &last = result.back();

        // Check overlap or adjacency
        bool overlap_or_adjacent =
                (current.left_value < last.right_value) ||
                (current.left_value == last.right_value &&
                 !(current.left_open && last.right_open));

        if (overlap_or_adjacent) {
            // new bounds
            TimePoint new_left =
                    (last.left_value < current.left_value) ? last.left_value : current.left_value;
            TimePoint new_right =
                    (last.right_value > current.right_value) ? last.right_value : current.right_value;

            // Handle left_open
            bool left_open;
            if (last.left_value < current.left_value)
                left_open = last.left_open;
            else if (last.left_value > current.left_value)
                left_open = current.left_open;
            else
                left_open = last.left_open && current.left_open;

            // Handle right_open
            bool right_open;
            if (last.right_value < current.right_value)
                right_open = current.right_open;
            else if (last.right_value > current.right_value)
                right_open = last.right_open;
            else
                right_open = last.right_open && current.right_open;

            // Replace last interval
            last = Interval(new_left, new_right, left_open, right_open);
        } else {
            result.push_back(current);
        }
    }

    // Second pass: merge adjacent intervals
    if (result.size() > 1) {
        vector<Interval> final_result;
        final_result.push_back(result[0]);

        for (size_t i = 1; i < result.size(); ++i) {
            const Interval &current = result[i];
            Interval &last = final_result.back();

            bool can_merge =
                    (last.right_value == current.left_value) &&
                    !(last.right_open && current.left_open);

            if (can_merge) {
                final_result.back() = Interval(
                    last.left_value,
                    current.right_value,
                    last.left_open,
                    current.right_open
                );
            } else {
                final_result.push_back(current);
            }
        }
        return final_result;
    }

    return result;
}

/*
    Return the intersection of two interval lists
        Args:
            intervals1 (a list of Interval instances):
            intervals2 (a list of Interval instances):

        Returns:
            a list of Interval instances
*/
vector<Interval> Interval::list_intersection(vector<Interval> intervals1,
                                             vector<Interval> intervals2) {
    // Sort by left_value
    std::sort(intervals1.begin(), intervals1.end(),
              [](const Interval &a, const Interval &b) {
                  return a.left_value < b.left_value;
              });

    std::sort(intervals2.begin(), intervals2.end(),
              [](const Interval &a, const Interval &b) {
                  return a.left_value < b.left_value;
              });

    vector<Interval> new_interval_list;

    size_t i = 0, j = 0;
    while (i < intervals1.size() && j < intervals2.size()) {
        // Compute intersection of two intervals
        // intersection(...) should return an invalid/empty indicator if no intersection
        Interval inter = *Interval::intersection(intervals1[i], intervals2[j]);

        // Python: if intersection is not None
        if (inter.left_value <= inter.right_value) {
            new_interval_list.push_back(inter);
        }

        // Advance pointer
        bool advance_i =
                (intervals1[i].right_value < intervals2[j].right_value) ||
                (intervals1[i].right_value == intervals2[j].right_value &&
                 intervals1[i].right_open && !intervals2[j].right_open);

        if (advance_i) {
            ++i;
        } else {
            ++j;
        }
    }

    return new_interval_list;
}

/*
    Judge whether the list of intervals(intervals1) is included by the list of intervals (intervals2)
        Args:
            intervals1: the list of intervals
            intervals2: the list of intervals

        Returns: boolean
 */
bool Interval::list_inclusion(const vector<Interval>& intervals1,
                              const vector<Interval>& intervals2) {
    for (const auto &interval1: intervals1) {
        bool included = false;

        for (const auto &interval2: intervals2) {
            if (Interval::inclusion(interval1, interval2)) {
                included = true;
                break;
            }
        }

        // Python for-else: if no break happened
        if (!included) {
            return false;
        }
    }

    return true;
}

bool Interval::list_inclusion(const tbb::concurrent_vector<Interval> &intervals1, const tbb::concurrent_vector<Interval> &intervals2) {
    for (const auto &interval1: intervals1) {
        bool included = false;

        for (size_t j = 0; j < intervals2.size(); ++j) {
            try {
                auto &interval2 = intervals2[j];
                if (Interval::inclusion(interval1, interval2)) {
                included = true;
                break;
            }
            }catch (...) {
                break;
            }
        }

        // Python for-else: if no break happened
        if (!included) {
            return false;
        }
    }
    return true;
}

bool Interval::list_inclusion(const vector<Interval>& intervals1, const tbb::concurrent_vector<Interval>& intervals2) {
    for (const auto &interval1: intervals1) {
        bool included = false;

        for (const auto &interval2: intervals2) {
            if (Interval::inclusion(interval1, interval2)) {
                included = true;
                break;
            }
        }

        // Python for-else: if no break happened
        if (!included) {
            return false;
        }
    }
    return true;
}

bool Interval::list_inclusion(const tbb::concurrent_vector<Interval>& intervals1, const vector<Interval>& intervals2) {
    return list_inclusion(intervals2,intervals1);
}

/*
    Compare two interval lists to see whether they are equal
        Args:
            intervals1 (list of Interval instances):
            intervals2 (list of Intervals instances):

        Returns:
            True or False
 */
bool Interval::compare(vector<Interval> intervals1, vector<Interval> intervals2) {
    // Sort by left_value
    std::sort(intervals1.begin(), intervals1.end(),
              [](const Interval &a, const Interval &b) {
                  return a.left_value < b.left_value;
              });

    std::sort(intervals2.begin(), intervals2.end(),
              [](const Interval &a, const Interval &b) {
                  return a.left_value < b.left_value;
              });

    if (intervals1.size() != intervals2.size()) {
        return false;
    }

    // Element-wise comparison
    for (size_t i = 0; i < intervals1.size(); ++i) {
        if (!(intervals1[i] == intervals2[i])) {
            return false;
        }
    }

    return true;
}

/*
    Return intervals in 1 but not in 2
 */
vector<Interval> Interval::union_sub(const Interval& interval1, const Interval& interval2) {
    vector<Interval> result;

    // if Interval.intersection(interval1, interval2):
    if (Interval::intersection(interval1, interval2)) {
        // if Interval.inclusion(interval1, interval2):
        if (Interval::inclusion(interval1, interval2)) {
            // interval1 completely covered by interval2
            return result; // empty
        }

        // Case 1:
        // interval1 left >= interval2 left
        // AND interval1 right > interval2 right
        // → keep right tail
        if (
            (interval1.left_value > interval2.left_value ||
             (interval1.left_value == interval2.left_value &&
              !(interval1.left_open == false && interval2.left_open == true)))
            &&
            (interval1.right_value > interval2.right_value ||
             (interval1.right_value == interval2.right_value &&
              !(interval1.right_open == true && interval2.right_open == false)))
        ) {
            result.emplace_back(
                interval2.right_value,
                interval1.right_value,
                !interval2.right_open,
                interval1.right_open
            );
            return result;
        }

        // Case 2:
        // interval1 right <= interval2 right
        // AND interval1 left < interval2 left
        // → keep left head
        if (
            (interval1.right_value < interval2.right_value ||
             (interval1.right_value == interval2.right_value &&
              !(interval1.right_open == false && interval2.right_open == true)))
            &&
            (interval1.left_value < interval2.left_value ||
             (interval1.left_value == interval2.left_value &&
              !(interval1.left_open == true && interval2.left_open == false)))
        ) {
            result.emplace_back(
                interval1.left_value,
                interval2.left_value,
                interval1.left_open,
                !interval2.left_open
            );
            return result;
        }

        // Case 3:
        // interval2 strictly inside interval1 → split into two parts
        result.emplace_back(
            interval1.left_value,
            interval2.left_value,
            interval1.left_open,
            !interval2.left_open
        );
        result.emplace_back(
            interval2.right_value,
            interval1.right_value,
            !interval2.right_open,
            interval1.right_open
        );
        return result;
    } else {
        // No intersection → keep interval1 as is
        result.push_back(interval1);
        return result;
    }
}

/*
 *return intervals in src but not in list
 */
vector<Interval> Interval::diff(Interval interval_src, const vector<Interval>& interval_list) {
    vector<Interval> interval_src_list = {std::move(interval_src)};

    for (const auto &interval2: interval_list) {
        vector<Interval> new_src_list;

        // For each interval currently in the source list
        for (const auto &interval1: interval_src_list) {
            // Compute union_sub (interval1 - interval2)
            vector<Interval> sub_result = Interval::union_sub(interval1, interval2);

            // Append the result to new_src_list
            new_src_list.insert(new_src_list.end(),
                                sub_result.begin(),
                                sub_result.end());
        }

        // Update the source list for next iteration
        interval_src_list = std::move(new_src_list);

        // Early exit if empty
        if (interval_src_list.empty()) {
            return {};
        }
    }

    return interval_src_list;
}

vector<Interval> Interval::diff(Interval interval_src, const tbb::concurrent_vector<Interval>& interval_list) {
    vector<Interval> interval_src_list = {std::move(interval_src)};

    for (size_t i = 0; i < interval_list.size(); ++i) {
        try {
            auto &interval2 = interval_list[i];
            vector<Interval> new_src_list;

            // For each interval currently in the source list
            for (const auto &interval1: interval_src_list) {
                // Compute union_sub (interval1 - interval2)
                vector<Interval> sub_result = Interval::union_sub(interval1, interval2);

                // Append the result to new_src_list
                new_src_list.insert(new_src_list.end(),
                                    sub_result.begin(),
                                    sub_result.end());
            }

            // Update the source list for next iteration
            interval_src_list = std::move(new_src_list);

            // Early exit if empty
            if (interval_src_list.empty()) {
                return {};
            }
        } catch (...) {
            break;
        }


    }

    return interval_src_list;
}

/*
    Return the different part of two interval lists (intervals1 - intervals2)
        Args:
            intervals1: a list of Intervals
            intervals2: a list of Intervals

        Returns: a list of Intervals
 */
vector<Interval> Interval::diff_list(vector<Interval> intervals1,
                                     const vector<Interval>& intervals2) {
    if (intervals2.empty()) {
        return intervals1; // 没有被减的列表，直接返回
    }

    // 初始化结果为 intervals1 的副本
    vector<Interval> result = intervals1;

    // 对 intervals2 中每个区间逐个差集
    for (const auto &t2: intervals2) {
        vector<Interval> new_result;

        for (const auto &t1: result) {
            // 调用 diff(t1, [t2])
            vector<Interval> diff_intervals = Interval::diff(t1, vector({t2}));

            // 合并到新结果
            new_result.insert(new_result.end(),
                              diff_intervals.begin(),
                              diff_intervals.end());
        }

        // 更新结果列表
        result = std::move(new_result);
    }

    return result;
}

/*
    Return the different part of two interval lists (intervals1 - intervals2) in linear time.
        Both input lists must be sorted by left_value.

        Args:
            intervals1: a list of sorted Intervals
            intervals2: a list of sorted Intervals

        Returns: a list of Intervals representing intervals1 - intervals2
 */
vector<Interval> Interval::diff_list_sorted(vector<Interval> intervals1,
                                            const vector<Interval> &intervals2) {
    if (intervals2.empty()) {
        return intervals1; // 没有被减的列表，直接返回
    }

    vector<Interval> result;
    size_t i = 0, j = 0;
    size_t n = intervals1.size();
    size_t m = intervals2.size();

    while (i < n && j < m) {
        Interval t1 = intervals1[i];
        const Interval &t2 = intervals2[j];

        // t1 完全在 t2 前面 → 加入结果
        if (t1.right_value < t2.left_value ||
            (t1.right_value == t2.left_value && (t1.right_open || t2.left_open))) {
            result.push_back(t1);
            i++;
        }
        // t2 完全在 t1 前面 → 跳过 t2
        else if (t2.right_value < t1.left_value ||
                 (t2.right_value == t1.left_value && (t2.right_open || t1.left_open))) {
            j++;
        } else {
            // 有重叠，计算差集
            vector<Interval> diff = Interval::diff(t1, vector({t2}));

            if (diff.empty()) {
                i++; // t1 被完全减掉
            } else {
                // 更新 intervals1[i] 为第一个差集部分
                intervals1[i] = diff[0];

                // 如果有剩余部分，插入到 i 后
                if (diff.size() > 1) {
                    intervals1.insert(intervals1.begin() + i + 1, diff.begin() + 1, diff.end());
                    n += diff.size() - 1;
                }

                // 检查新的 t1 是否仍然在 t2 前面
                if (intervals1[i].right_value < t2.left_value ||
                    (intervals1[i].right_value == t2.left_value &&
                     (intervals1[i].right_open || t2.left_open))) {
                    result.push_back(intervals1[i]);
                    i++;
                }
            }
        }
    }

    // 添加剩余的 intervals1
    while (i < n) {
        result.push_back(intervals1[i++]);
    }

    return result;
}

/*
    Check whether the given four values can form a valid Interval.
        Args:
            left_value (float):
            right_value (float):
            left_open (boolean):
            right_open (boolean):

        Returns:
            boolean
 */
bool Interval::is_valid_interval(const TimePoint& left_value,
                                 const TimePoint& right_value,
                                 bool left_open,
                                 bool right_open) {
    if (left_value == right_value && left_open && right_open) {
        return false;
    }

    // 左端大于右端 → 无效
    if (left_value > right_value) {
        return false;
    }

    // ±∞ 必须是开区间
    if (left_value.is_infinite() && !left_open) {
        return false;
    }

    if (right_value.is_infinite() && !right_open) {
        return false;
    }

    // 左右端点相等但开闭不同 → 无效
    if (left_value == right_value && left_open != right_open) {
        return false;
    }

    return true;
}

bool Interval::is_valid_interval(const Interval& interval) {
    return is_valid_interval(interval.left_value,interval.right_value,interval.left_open,interval.right_open);
}

/*
    Return the union of v1 and v2 if v1 and v2 have an intersection part, else return None.
        Args:
            v1 (an Interval instance):
            v2 (an Interval instance):

        Returns:
            None or a newly-created interval instance
*/
optional<Interval> Interval::interval_union(const Interval& v1, const Interval& v2) {
    // 保证 v1.left_value <= v2.left_value
    const Interval *first = &v1;
    const Interval *second = &v2;
    if (v1.left_value > v2.left_value) {
        first = &v2;
        second = &v1;
    }

    // v1.left_value == v2.left_value
    if (first->left_value == second->left_value) {
        auto left_value = first->left_value;
        bool left_open = (first->left_open != second->left_open) ? false : first->left_open;

        auto right_value = std::max(first->right_value, second->right_value);
        bool right_open;

        if (first->right_value == second->right_value && first->right_open != second->right_open) {
            right_open = false;
        } else {
            right_open = (first->right_value == right_value) ? first->right_open : second->right_open;
        }

        return Interval(left_value, right_value, left_open, right_open);
    }

    // 相邻且都开区间 → 无法合并
    if (second->left_value == first->right_value && second->left_open && first->right_open) {
        return std::nullopt;
    }

    // 有交集
    if (second->left_value <= first->right_value) {
        auto left_value = first->left_value;
        bool left_open = first->left_open;
        auto right_value = std::max(first->right_value, second->right_value);
        bool right_open;

        if (first->right_value == second->right_value && first->right_open != second->right_open) {
            right_open = false;
        } else {
            right_open = (first->right_value == right_value) ? first->right_open : second->right_open;
        }

        return Interval(left_value, right_value, left_open, right_open);
    }

    // 无交集
    return std::nullopt;
}

/*
    Judge whether v1 is included by v2 (v1 is a subset of v2)
        Args:
            v1 (an Interval instance):
            v2 (an Interval instance):

        Returns:
            boolean
 */
bool Interval::inclusion(const Interval& v1, const Interval& v2) {
    // 左端或右端超出 v2 范围 → 不包含
    if (v1.left_value < v2.left_value || v1.right_value > v2.right_value) {
        return false;
    }

    // 左端相等且 v2 开区间，而 v1 非开 → 不包含
    if (v1.left_value == v2.left_value && v2.left_open && !v1.left_open) {
        return false;
    }

    // 右端相等且 v2 开区间，而 v1 非开 → 不包含
    if (v1.right_value == v2.right_value && v2.right_open && !v1.right_open) {
        return false;
    }

    // 其他情况 → 包含
    return true;
}

/*
    Return the intersection of v1 and v2
        Args:
            v1 (an Interval instance):
            v2 (an Interval instance):

        Returns:
            None or a newly-created interval instance
*/
optional<Interval> Interval::intersection(const Interval& v1, const Interval &v2) {
    TimePoint left_value;
    bool left_open;
    TimePoint right_value;
    bool right_open;

    // 计算左端点
    if (v1.left_value > v2.left_value) {
        left_value = v1.left_value;
        left_open = v1.left_open;
    } else if (v1.left_value < v2.left_value) {
        left_value = v2.left_value;
        left_open = v2.left_open;
    } else {
        left_value = v2.left_value;
        left_open = (v1.left_open != v2.left_open) ? true : v2.left_open;
    }

    // 计算右端点
    if (v1.right_value < v2.right_value) {
        right_value = v1.right_value;
        right_open = v1.right_open;
    } else if (v1.right_value > v2.right_value) {
        right_value = v2.right_value;
        right_open = v2.right_open;
    } else {
        right_value = v2.right_value;
        right_open = (v1.right_open != v2.right_open) ? true : v2.right_open;
    }

    // 检查交集是否合法
    if (!Interval::is_valid_interval(left_value, right_value, left_open, right_open)) {
        return std::nullopt; // 对应 Python 的 None
    }

    // 返回新的区间
    return Interval(left_value, right_value, left_open, right_open);
}

/*
    Implement v1- sub v2+, and v1+ sub v2-, where v- represents the left value of the Interval instance and v+
    denotes the right value of the Interval instance.
        Args:
            v1 (an Interval instance):
            v2 (an Interval instance):

        Returns:
            a newly-created Interval instance
*/

Interval Interval::sub(const Interval& v1, const Interval &v2) {
    TimePoint left_value, right_value;
    bool left_open = false, right_open = false;

    // 计算左端点
    if (v1.left_value.is_infinite()) {
        left_value = v1.left_value;
    } else {
        left_value = v1.left_value - v2.right_value;
    }

    // 计算右端点
    if (v1.right_value.is_infinite()) {
        right_value = v1.right_value;
    } else {
        right_value = v1.right_value - v2.left_value;
    }

    // 左端是否开区间
    if (left_value.is_neg_inf() || v1.left_open || v2.right_open) {
        left_open = true;
    }

    // 右端是否开区间
    if (right_value.is_pos_inf() || v1.right_open || v2.left_open) {
        right_open = true;
    }

    return Interval(left_value, right_value, left_open, right_open);
}

/*
    Implement v1- sub v2-, and v1+ sub v2+, where v- represents the left value of the Interval instance and v+
        denotes the right value of the Interval instance.
        Args:
           v1 (an Interval instance):
           v2 (an Interval instance):

        Returns:
           a newly-created Interval instance
*/
Interval Interval::circle_sub(const Interval &v1, const Interval& v2) {
    TimePoint left_value, right_value;
    bool left_open = false, right_open = false;
    if (v1.left_value.is_infinite()) {
        left_value = v1.left_value;
    } else {
        left_value = v1.left_value - v2.left_value;
    }

    if (v1.right_value.is_infinite()) {
        right_value = v1.right_value;
    } else {
        right_value = v1.right_value - v2.right_value;
    }

    if (left_value.is_neg_inf() || (v1.left_open && !v2.left_open)) {
        left_open = true;
    }
    if (right_value.is_pos_inf() || (v1.right_open && !v2.right_open)) {
        right_open = true;
    }
    return Interval(left_value, right_value, left_open, right_open);
}

/*
    Implement v1- add v2-, and v1+ add v2+, where v- represents the left value of the Interval instance and v+
    denotes the right value of the Interval instance.
        Args:
           v1 (an Interval instance):
           v2 (an Interval instance):

        Returns:
           a newly-created Interval instance
*/

Interval Interval::add(const Interval& v1, const Interval &v2) {
    TimePoint left_value, right_value;
    bool left_open = false, right_open = false;

    if (v1.left_value.is_infinite()) {
        left_value = v1.left_value;
    } else {
        left_value = v1.left_value + v2.left_value;
    }

    if (v1.right_value.is_infinite()) {
        right_value = v1.right_value;
    } else {
        right_value = v1.right_value + v2.right_value;
    }

    if (left_value.is_neg_inf() || (v1.left_open || v2.left_open)) {
        left_open = true;
    }
    if (right_value.is_pos_inf() || (v1.right_open || v2.right_open)) {
        right_open = true;
    }

    return Interval(left_value, right_value, left_open, right_open);
}

/*
    Implement v1- add v2+, and v1+ add v2-, where v- represents the left value of the Interval instance and v+
    denotes the right value of the Interval instance.
        Args:
           v1 (an Interval instance):
           v2 (an Interval instance):

        Returns:
           a newly-created Interval instance
*/

Interval Interval::circle_add(const Interval &v1, const Interval &v2) {
    TimePoint left_value, right_value;
    bool left_open = false, right_open = false;
    if (v1.left_value.is_infinite()) {
        left_value = v1.left_value;
    } else {
        left_value = v1.left_value + v2.right_value;
    }
    if (v1.right_value.is_infinite()) {
        right_value = v1.right_value;
    } else {
        right_value = v1.right_value + v2.left_value;
    }
    if (left_value.is_neg_inf() || (v1.left_open && !v2.right_open)) {
        left_open = true;
    }
    if (right_value.is_pos_inf() || (v1.right_open && !v2.left_open)) {
        right_open = true;
    }
    return Interval(left_value, right_value, left_open, right_open);
}

string Interval::to_string() const{
    std::ostringstream oss;

    // 左端开闭
    if (left_open) {
        oss << "(";
    } else {
        oss << "[";
    }

    // 左端值
    if (left_value.is_neg_inf()) {
        oss << "-inf";
    } else if (left_value.is_pos_inf()) {
        oss << "+inf";
    } else {
        oss << left_value;
    }

    oss << ",";

    // 右端值
    if (right_value.is_neg_inf()) {
        oss << "-inf";
    } else if (right_value.is_pos_inf()) {
        oss << "+inf";
    } else {
        oss << right_value;
    }

    // 右端开闭
    if (right_open) {
        oss << ")";
    } else {
        oss << "]";
    }

    return oss.str();
}

size_t Interval::hash() const {
    std::string s = this->to_string();
    return std::hash<std::string>{}(s);
}
