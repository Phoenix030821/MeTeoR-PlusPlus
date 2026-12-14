//
// Created by Alex on 2025/12/30.
//

#ifndef METEOR_CPP_CONCURRENTCANONICALREPRESENTATION_H
#define METEOR_CPP_CONCURRENTCANONICALREPRESENTATION_H
#include <set>
#include <vector>

#include "../classes/Rule.h"
#include "../type.h"
using namespace std;

class ConcurrentCanonicalRepresentation {
public:
    ConcurrentDataset D;
    ConcurrentIndex D_index;
    vector<Rule> program;

    Value w = 0;
    Value z = 0;
    Value gcd = 0;
    set<TimePoint> points = {};
    TimePoint min_x = 0;
    TimePoint max_x = 0;

    Interval base_interval = Interval(Value(0), Value(0));

    vector<Interval> left_initial_intervals={};
    vector<Interval> right_initial_intervals={};
    size_t pattern_num=0;
    vector<Value> pattern_len={};

    unordered_map<string, Value> left_dict;
    unordered_map<string, Value> right_dict;

    ConcurrentCanonicalRepresentation(ConcurrentDataset& D, const vector<Rule>& program)
        : D(std::move(D)), program(program) {
    }

    bool is_bounded_program();

    void initialization();
};


#endif //METEOR_CPP_CONCURRENTCANONICALREPRESENTATION_H
