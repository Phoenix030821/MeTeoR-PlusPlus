//
// Created by Alex on 2026/1/7.
//

#ifndef METEOR_CPP_APPLY_H
#define METEOR_CPP_APPLY_H

#include <optional>
#include <utility>

#include "../classes/Interval.h"
#include "../classes/Literal.h"
#include "../utils/concurrent_copier.h"

using namespace std;


inline optional<Interval> since_deduce(BinaryLiteral &literal, const Interval &left_interval,
                                       const Interval &right_interval) {
    Interval closed_left_interval = left_interval;
    closed_left_interval.left_open = false;
    closed_left_interval.right_open = false;

    auto s_interval = Interval::intersection(closed_left_interval, right_interval);

    if (!s_interval.has_value()) {
        return nullopt;
    }

    Interval t_interval = Interval::add(*s_interval, literal.opt.interval);

    auto interval = Interval::intersection(t_interval, closed_left_interval);

    return interval;
}

inline optional<Interval> until_deduce(BinaryLiteral &literal, const Interval &left_interval,
                                       const Interval &right_interval) {
    Interval closed_left_interval = left_interval;
    closed_left_interval.left_open = false;
    closed_left_interval.right_open = false;

    auto s_interval = Interval::intersection(closed_left_interval, right_interval);

    if (!s_interval.has_value()) {
        return nullopt;
    }

    Interval t_interval = Interval::sub(*s_interval, literal.opt.interval);

    auto interval = Interval::intersection(t_interval, closed_left_interval);

    return interval;
}

vector<Interval> apply(shared_ptr<Literal> literal, Dataset &D, optional<Dataset> &delta_old);

inline vector<Interval> apply(shared_ptr<Literal> literal, Dataset &D) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (D.contains(predicate) && D[predicate].contains(entity)) {
            return D[predicate][entity];
        } else {
            return {};
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = ::apply(make_shared<SingleLiteral>(left_literal), D);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = ::apply(make_shared<SingleLiteral>(right_literal), D);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> apply(shared_ptr<Literal> literal, Dataset &D, Dataset &delta_old) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (entity.has_value()) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    vector<Interval> full_intervals = D[predicate][*entity];
                    vector<Interval> remove_intervals = delta_old[predicate][*entity];
                    for (const auto &interval: remove_intervals) {
                        if (auto it = ranges::find(full_intervals, interval); it != full_intervals.end()) {
                            full_intervals.erase(it);
                        }
                    }
                    return full_intervals;
                } else {
                    return D[predicate][*entity];
                }
            } else {
                return {};
            }
        } else {
            if (D.contains(predicate)) {
                return D[predicate][nullopt];
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(left_literal), D, delta_old);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(right_literal), D, delta_old);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D, delta_old);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> apply(shared_ptr<Literal> literal, ConcurrentDataset &D, Dataset &delta_old) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (entity.has_value()) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    vector<Interval> full_intervals = convert_to_vector(D[predicate][*entity]);
                    vector<Interval> remove_intervals = delta_old[predicate][*entity];
                    for (const auto &interval: remove_intervals) {
                        if (auto it = ranges::find(full_intervals, interval); it != full_intervals.end()) {
                            full_intervals.erase(it);
                        }
                    }
                    return full_intervals;
                } else {
                    return convert_to_vector(D[predicate][*entity]);
                }
            } else {
                return {};
            }
        } else {
            if (D.contains(predicate)) {
                return convert_to_vector(D[predicate][nullopt]);
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(left_literal), D, delta_old);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(right_literal), D, delta_old);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D, delta_old);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> new_apply(shared_ptr<Literal> literal, ConcurrentDataset &D, Dataset &delta_old) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (entity.has_value()) {
             bool D_contain = D.contains(predicate) && D[predicate].contains(*entity);
            bool delta_contain = delta_old.contains(predicate) && delta_old[predicate].contains(*entity);
            if (D_contain || delta_contain) {
                if (D_contain && !delta_contain) {
                    return convert_to_vector(D[predicate][*entity]);
                } else if (!D_contain && delta_contain) {
                    return delta_old[predicate][*entity];
                } else {
                    vector<Interval> full_intervals = convert_to_vector(D[predicate][*entity]);
                    vector<Interval> &add_intervals = delta_old[predicate][*entity];
                    full_intervals.insert(full_intervals.end(), add_intervals.begin(), add_intervals.end());
                    return full_intervals;
                }
            } else {
                return {};
            }
        } else {
            bool D_contain = D.contains(predicate);
            bool delta_contain = delta_old.contains(predicate);
            if (D_contain || delta_contain) {
                if (D_contain && !delta_contain) {
                    return convert_to_vector(D[predicate][nullopt]);
                } else if (!D_contain && delta_contain) {
                    return delta_old[predicate][nullopt];
                } else {
                    vector<Interval> full_intervals = convert_to_vector(D[predicate][nullopt]);
                    vector<Interval> &add_intervals = delta_old[predicate][nullopt];
                    full_intervals.insert(full_intervals.end(), add_intervals.begin(), add_intervals.end());
                    return full_intervals;
                }
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = new_apply(make_shared<SingleLiteral>(left_literal), D, delta_old);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = new_apply(make_shared<SingleLiteral>(right_literal), D, delta_old);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = new_apply(literal, D, delta_old);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

vector<Interval> apply(shared_ptr<Literal> literal, Dataset &D, optional<ConcurrentDataset> &delta_old);

inline vector<Interval> apply(shared_ptr<Literal> literal, ConcurrentDataset &D) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (D.contains(predicate) && D[predicate].contains(entity)) {
            return convert_to_vector(D[predicate][entity]);
        } else {
            return {};
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = ::apply(make_shared<SingleLiteral>(left_literal), D);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = ::apply(make_shared<SingleLiteral>(right_literal), D);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> apply(shared_ptr<Literal> literal, Dataset &D, ConcurrentDataset &delta_old) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (entity.has_value()) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    vector<Interval> full_intervals(D[predicate][*entity].begin(), D[predicate][*entity].end());
                    vector<Interval> remove_intervals = convert_to_vector(delta_old[predicate][*entity]);
                    for (const auto &interval: remove_intervals) {
                        if (auto it = ranges::find(full_intervals, interval); it != full_intervals.end()) {
                            full_intervals.erase(it);
                        }
                    }
                    return full_intervals;
                } else {
                    return D[predicate][*entity];
                }
            } else {
                return {};
            }
        } else {
            if (D.contains(predicate)) {
                return D[predicate][nullopt];
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(left_literal), D, delta_old);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(right_literal), D, delta_old);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D, delta_old);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> apply(shared_ptr<Literal> literal, ConcurrentDataset &D, ConcurrentDataset &delta_old) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();
        if (entity.has_value()) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    vector<Interval> full_intervals = convert_to_vector(D[predicate][*entity]);
                    vector<Interval> remove_intervals = convert_to_vector(delta_old[predicate][*entity]);
                    for (const auto &interval: remove_intervals) {
                        if (auto it = ranges::find(full_intervals, interval); it != full_intervals.end()) {
                            full_intervals.erase(it);
                        }
                    }
                    return full_intervals;
                } else {
                    return convert_to_vector(D[predicate][*entity]);
                }
            } else {
                return {};
            }
        } else {
            if (D.contains(predicate)) {
                return convert_to_vector(D[predicate][nullopt]);
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            BinaryLiteral literal_binary = *dynamic_cast<BinaryLiteral *>(literal.get());
            auto left_literal = literal_binary.getLeftLiteral();
            auto right_literal = literal_binary.getRightLiteral();
            if (left_literal.getPredicate() == Predicate("Bottom") ||
                right_literal.getPredicate() == Predicate("Bottom")) {
                throw runtime_error(
                    "It is not allowed to have the bottom predicate in the left side or the right side of a binary literal"
                );
            }
            vector<Interval> T1, T2;
            if (left_literal.getPredicate() == Predicate("Top")) {
                T1.insert(T1.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(left_literal), D, delta_old);
                T1.insert(T1.end(), tmp.begin(), tmp.end());
            }

            if (right_literal.getPredicate() == Predicate("Top")) {
                T2.insert(T2.end(), Interval(TimePoint::neg_inf(), TimePoint::pos_inf(), true, true));
            } else {
                auto tmp = apply(make_shared<SingleLiteral>(right_literal), D, delta_old);
                T2.insert(T2.end(), tmp.begin(), tmp.end());
            }

            vector<Interval> T;

            if (literal_binary.opt.operatorType == Until) {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = until_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            } else {
                if (!T1.empty() && !T2.empty()) {
                    for (const auto &t1: T1) {
                        for (const auto &t2: T2) {
                            auto t = since_deduce(literal_binary, t1, t2);
                            if (t.has_value()) {
                                T.push_back(*t);
                            }
                        }
                    }
                }
            }
            return T;
        } else {
            //literal->type==SINGLE
            auto *literal_single = dynamic_cast<SingleLiteral *>(literal.get());

            auto pop_operator = literal_single->operators.front();
            literal_single->operators.erase(literal_single->operators.begin());

            auto T0 = apply(literal, D, delta_old);
            literal_single->operators.insert(literal_single->operators.begin(), pop_operator);

            vector<Interval> T;
            switch (literal_single->operators.front().operatorType) {
                case Diamondminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxminus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_add(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Diamondplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                case Boxplus:
                    for (const auto &t0: T0) {
                        auto interval = Interval::circle_sub(t0, literal_single->operators[0].interval);
                        if (Interval::is_valid_interval(interval)) {
                            T.push_back(interval);
                        }
                    }
                    break;
                default:
                    throw runtime_error(
                        "Unsupported unary operator type!"
                    );
            }
            return T;
        }
    }
}

inline vector<Interval> reverse_apply(shared_ptr<Literal> literal, Dataset &D) {
    if (literal->type == ATOM ||
        literal->type == SINGLE && dynamic_cast<SingleLiteral *>(literal.get())->operators.empty()) {
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto predicate = single_lit.getPredicate();
        auto entity = single_lit.getEntity();

        if (entity.has_value()) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                return D[predicate][*entity];
            } else {
                return {};
            }
        } else {
            if (D.contains(predicate)) {
                return D[predicate][nullopt];
            } else {
                return {};
            }
        }
    } else {
        if (literal->type == BINARY) {
            throw runtime_error(
                "Reverse apply does not support binary literals!"
            );
        }
        auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
        auto pop_operator = single_lit.operators.front();
        single_lit.operators.erase(single_lit.operators.begin());
        auto T0 = reverse_apply(make_shared<SingleLiteral>(single_lit), D);
        single_lit.operators.insert(single_lit.operators.begin(), pop_operator);
        vector<Interval> T;
        switch (single_lit.operators.front().operatorType) {
            case Boxplus:
                for (const auto &t0: T0) {
                    auto interval = Interval::add(t0, single_lit.operators[0].interval);
                    if (Interval::is_valid_interval(interval)) {
                        T.push_back(interval);
                    }
                }
                break;
            case Boxminus:
                for (const auto &t0: T0) {
                    auto interval = Interval::sub(t0, single_lit.operators[0].interval);
                    if (Interval::is_valid_interval(interval)) {
                        T.push_back(interval);
                    }
                }
                break;
            default:
                throw runtime_error(
                    "Unsupported unary operator type in reverse apply!"
                );
        }
        return T;
    }
}

#endif //METEOR_CPP_APPLY_H
