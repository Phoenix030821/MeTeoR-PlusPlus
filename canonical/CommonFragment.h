//
// Created by Alex on 2025/12/29.
//

#ifndef METEOR_CPP_COMMONFRAGMENT_H
#define METEOR_CPP_COMMONFRAGMENT_H
#include "../classes/Interval.h"
#include "../classes/TimePoint.h"

class CommonFragment {
public:
    Interval base_interval;
    optional<Interval> common;
    bool cr_flag;

    CommonFragment(Interval base_interval, bool cr_flag = true)
        : base_interval(std::move(base_interval)),
          common(Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true)), cr_flag(cr_flag) {
    }
};


#endif //METEOR_CPP_COMMONFRAGMENT_H
