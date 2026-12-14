//
// Created by Alex on 2025/12/19.
//

#ifndef METEOR_CPP_INTERVAL_H
#define METEOR_CPP_INTERVAL_H
#include <optional>
#include <utility>

#include "TimePoint.h"

using namespace std;

class Interval {
public:
    TimePoint left_value;
    TimePoint right_value;
    bool left_open;
    bool right_open;

    Interval(TimePoint  left, TimePoint  right, bool left_open = false, bool right_open = false)
        : left_value(std::move(left)), right_value(std::move(right)), left_open(left_open), right_open(right_open) {}
    Interval(const Value& left, const Value& right, bool left_open = false, bool right_open = false)
        : left_value(TimePoint(left)), right_value(TimePoint(right)), left_open(left_open), right_open(right_open) {}
    Interval() {
        left_value = 0;
        right_value = 0;
        left_open = true;
        right_open = true;
    }

    static vector<Interval> list_union(const vector<Interval>& intervals1,const vector<Interval>& intervals2);

    static vector<Interval> list_intersection(vector<Interval> intervals1, vector<Interval> intervals2);

    static bool list_inclusion(const vector<Interval>& intervals1, const vector<Interval>& intervals2);
    static bool list_inclusion(const tbb::concurrent_vector<Interval>& intervals1, const tbb::concurrent_vector<Interval>& intervals2);
    static bool list_inclusion(const vector<Interval>& intervals1, const tbb::concurrent_vector<Interval>& intervals2);
    static bool list_inclusion(const tbb::concurrent_vector<Interval>& intervals1, const vector<Interval>& intervals2);

    static bool compare(vector<Interval> intervals1, vector<Interval> intervals2);

    static vector<Interval> union_sub(const Interval& interval1, const Interval& interval2);

    static vector<Interval> diff(Interval interval_src ,const vector<Interval>& interval_list);
    static vector<Interval> diff(Interval interval_src ,const tbb::concurrent_vector<Interval>& interval_list);

    static vector<Interval> diff_list(vector<Interval> intervals1, const vector<Interval>& intervals2);

    static vector<Interval> diff_list_sorted(vector<Interval> intervals1, const vector<Interval> &intervals2);

    static bool is_valid_interval(const TimePoint& left_value, const TimePoint& right_value,  bool left_open, bool right_open);
    static bool is_valid_interval(const Interval& interval);

    static optional<Interval> interval_union(const Interval& v1, const Interval& v2);
    static bool inclusion(const Interval& v1, const Interval& v2);
    static optional<Interval> intersection(const Interval& v1, const Interval &v2);
    static Interval sub(const Interval& v1, const Interval &v2);
    static Interval circle_sub(const Interval &v1, const Interval& v2);
    static Interval add(const Interval& v1, const Interval &v2);
    static Interval circle_add(const Interval &v1, const Interval &v2);

    string to_string() const;
    size_t hash() const;

    bool operator==(const Interval& other) const {
        return left_value  == other.left_value &&
               right_value == other.right_value &&
               left_open   == other.left_open &&
               right_open  == other.right_open;
    }

    bool operator!=(const Interval& other) const {
        return !(*this == other);
    }
};

namespace std {
    template<>
    struct hash<Interval> {
        size_t operator()(Interval const &i) const noexcept {
            return std::hash<std::string>{}(i.to_string());
        }
    };
}

#endif //METEOR_CPP_INTERVAL_H