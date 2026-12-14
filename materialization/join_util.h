//
// Created by Alex on 2026/1/8.
//

#ifndef METEOR_CPP_JOIN_UTIL_H
#define METEOR_CPP_JOIN_UTIL_H
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include "../classes/Entity.h"
#include "../classes/Interval.h"
using namespace std;


inline bool contain_variable(const Entity &entity) {
    for (const auto &term: entity.items) {
        if (term.type == VARIABLE) {
            return true;
        }
    }
    return false;
}

inline bool contain_variable_after_replace(const Entity &entity, const unordered_map<string, string> &context) {
    for (const auto &term: entity.items) {
        if (term.type == VARIABLE) {
            if (!context.contains(term.name)) {
                return true;
            }
        }
    }
    return false;
}

inline bool boundary_check(const vector<size_t> &p,
                           const vector<size_t> &max_p) {
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] < max_p[i]) {
            continue;
        } else {
            return false;
        }
    }
    return true;
}


inline vector<Interval> interval_merge(vector<vector<Interval> > T) {
    for (size_t i = 0; i < T.size(); ++i) {
        sort(T[i].begin(), T[i].end(),
             [](const Interval &a, const Interval &b) {
                 if (a.left_value != b.left_value)
                     return a.left_value < b.left_value;
                 return (!a.left_open && b.left_open);
             });
    }

    sort(T.begin(), T.end(),
         [](const vector<Interval> &a,
            const vector<Interval> &b) {
             return a[0].left_value > b[0].left_value;
         });


    vector<size_t> max_pointers;
    for (const auto &item: T) {
        max_pointers.push_back(item.size());
    }

    vector<size_t> pointers(T.size(), 0);
    unordered_set<Interval> result;

    while (boundary_check(pointers, max_pointers)) {
        bool flag = true;
        optional<Interval> mover = T[0][pointers[0]];
        for (size_t i = 1; i < pointers.size(); ++i) {
            while (pointers[i] < max_pointers[i]) {
                auto tmp = Interval::intersection(*mover, T[i][pointers[i]]);
                if (!tmp.has_value()) {
                    if (T[i][pointers[i]].left_value == mover->right_value && mover->right_open && T[i][
                            pointers[i]].left_open ||
                        T[i][pointers[i]].left_value == mover->right_value && mover->right_open != T[i][
                            pointers[i]].left_open ||
                        T[i][pointers[i]].left_value > mover->right_value) {
                        mover = tmp;
                        for (size_t j = 0; j < i; j++) {
                            while (true) {
                                if (!Interval::intersection(T[j][pointers[j]], T[i][pointers[i]]).has_value() && T[j][
                                        pointers[j]].left_value < T[i][pointers[i]].right_value) {
                                    pointers[j]++;
                                    if (pointers[j] == max_pointers[j]) {
                                        break;
                                    }
                                } else {
                                    break;
                                }
                            }
                        }
                        flag = false;
                        break;
                    } else {
                        if (pointers[i] != max_pointers[i] - 1) {
                            pointers[i]++;
                        } else {
                            pointers[i]++;
                            flag = false;
                            mover = nullopt;
                            break;
                        }
                    }
                } else {
                    mover = *tmp;
                    break;
                }
            }
            if (!flag)break;
        }
        if (!mover.has_value()) {
            continue;
        }
        for (size_t i = 0; i < pointers.size(); ++i) {
            if (mover->right_value < T[i][pointers[i]].right_value ||
                mover->right_value == T[i][pointers[i]].right_value && mover->right_open && !T[i][pointers
                    [i]].right_open) {
                T[i][pointers[i]].left_value = mover->right_value;
                T[i][pointers[i]].left_open = false;
            } else {
                pointers[i]++;
            }
        }
        result.insert(*mover);
    }
    return vector<Interval>(result.begin(), result.end());
}

#endif //METEOR_CPP_JOIN_UTIL_H
