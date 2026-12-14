//
// Created by Alex on 2025/12/30.
//

#include "ConcurrentCanonicalRepresentation.h"

#include "calculate_w.h"
#include "../materialization/build_index.h"
#include "../materialization/coalesce.h"
#include "../utils/ruler_interval.h"

bool ConcurrentCanonicalRepresentation::is_bounded_program() {
    for (auto rule: program) {
        for (auto literal: rule.body) {
            if (literal->type == SINGLE) {
                for (auto opt: dynamic_cast<SingleLiteral *>(literal.get())->operators) {
                    if (opt.interval.right_value.is_infinite()) {
                        return false;
                    }
                }
            } else {
                if (dynamic_cast<BinaryLiteral *>(literal.get())->opt.interval.right_value.is_infinite()) {
                    return false;
                }
            }
        }
    }
    return true;
}

void ConcurrentCanonicalRepresentation::initialization() {
    vector<Rule> t_program = program;
    w = 2*get_w(t_program);
    coalescing_d(D);
    build_index(D,D_index);
    get_dataset_points_x(D,points,min_x,max_x);
    base_interval=Interval(min_x,max_x,false,false);
    get_gcd(program,z,gcd);
    get_initial_ruler_intervals(points,gcd,left_initial_intervals,right_initial_intervals,pattern_num,pattern_len);
    construct_left_right_pattern(points,gcd,left_dict,right_dict);
}
