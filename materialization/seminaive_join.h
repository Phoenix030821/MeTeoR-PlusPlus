//
// Created by Alex on 2026/1/19.
//

#ifndef METEOR_CPP_SEMINAIVE_JOIN_H
#define METEOR_CPP_SEMINAIVE_JOIN_H

#include "../classes/Rule.h"
#include "apply.h"
#include "build_index.h"
#include "ground.h"
#include "join_util.h"

inline void seminaive_join(Rule &rule, Dataset &D, Dataset &delta_old, Dataset &delta_new, Index &D_index) {
    static Dataset tmp_delta_old; // empty dataset for seminaive join
    static Index tmp_index; // empty index for seminaive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    // delta: map literal_index -> vector<Entity> (size 1 for unary, size 2 for binary)
    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                // set entity from delta
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                // visited handling
                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else if (i < visited) {
                    t = apply(grounded_literal, D);
                } else {
                    t = apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                // auto grounded_literal = dynamic_pointer_cast<Literal>(literals[i]);
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[head_predicate][*replaced_head_entity].insert(
                        delta_new[head_predicate][*replaced_head_entity].end(),
                        merged_T.begin(),
                        merged_T.end()
                    );
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    // auto ground_vec=ground_vector(current_literal, context, D, delta_old, true);
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited,
                             global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false, true)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false, true)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    ground_body(0, i, delta, context, false, false);
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    ground_body(0, i, delta, context, true, false);
                } else if (delta_old.contains(right_predicate)) {
                    ground_body(0, i, delta, context, false, true);
                }
            }
        }
    }
}

inline void seminaive_join(Rule &rule, ConcurrentDataset &D, Dataset &delta_old, ConcurrentIndex &D_index,
                           Factset &data_set, Factset &result_set, Factset &tmp_result_set) {
    static Dataset tmp_delta_old; // empty dataset for seminaive join
    static Index tmp_index; // empty index for seminaive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    // delta: map literal_index -> vector<Entity> (size 1 for unary, size 2 for binary)
    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                // set entity from delta
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                // visited handling
                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else {
                    t = new_apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    // Add the new fact to the result set
                    merged_T = coalescing(merged_T);
                    vector<Interval> result;


                    for (auto &interval1: merged_T) {
                        bool inserted = false;
                        for (size_t i = 0; i < D[head_predicate][replaced_head_entity].size(); ++i) {
                            try {
                                auto &interval2 = D[head_predicate][replaced_head_entity].at(i);
                                auto interval = Interval::interval_union(interval1, interval2);
                                if (interval.has_value()) {
                                    result.push_back(*interval);
                                    inserted = true;
                                }
                            } catch (...) {
                                break;
                            }
                        } //与D中区间合并
                        auto delta_old_intervals = data_set.get_intervals(head_predicate, *replaced_head_entity);
                        if (delta_old_intervals.has_value()) {
                            for (const auto &interval2: *delta_old_intervals) {
                                auto interval = Interval::interval_union(interval1, interval2);
                                if (interval.has_value()) {
                                    result.push_back(*interval);
                                    inserted = true;
                                }
                            }
                        } //与delta_old中区间合并
                        if (!inserted) {
                            result.push_back(interval1);
                        }
                    }
                    result = coalescing(result);

                    if (tmp_result_set.get_factset_rule() == TmpResultSet) {
                        auto delta_new_intervals = tmp_result_set.get_intervals(head_predicate, *replaced_head_entity);
                        if (delta_new_intervals.has_value()) {
                            vector<Interval> new_intervals;
                            for (const auto &interval1: result) {
                                for (const auto &interval2: *delta_new_intervals) {
                                    auto interval = Interval::interval_union(interval1, interval2);
                                    if (interval.has_value()) {
                                        new_intervals.push_back(interval1);
                                    }
                                }
                            }
                            if (!new_intervals.empty()) {
                                new_intervals = coalescing(new_intervals);
                                tmp_result_set.insert(head_predicate, replaced_head_entity, new_intervals);
                            }
                        }
                    }
                    result_set.insert(head_predicate, replaced_head_entity, result);
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    for (auto &&[tmp_entity,tmp_context]: new_ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: new_ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: new_ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: new_ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: new_ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: new_ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: new_ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: new_ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: new_ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: new_ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: new_ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    ground_body(0, i, delta, context, false, false);
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    ground_body(0, i, delta, context, true, false);
                } else if (delta_old.contains(right_predicate)) {
                    ground_body(0, i, delta, context, false, true);
                }
            }
        }
    }
}

inline void concurrent_seminaive_join(Rule &rule, Dataset &D, Dataset &delta_old, ConcurrentDataset &delta_new,
                                      Index &D_index) {
    static Dataset tmp_delta_old; // empty dataset for seminaive join
    static Index tmp_index; // empty index for seminaive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    // delta: map literal_index -> vector<Entity> (size 1 for unary, size 2 for binary)
    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                // set entity from delta
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                // visited handling
                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else if (i < visited) {
                    t = apply(grounded_literal, D);
                } else {
                    t = apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[head_predicate][*replaced_head_entity].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited,
                             global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false, true)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false, true)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    ground_body(0, i, delta, context, false, false);
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    ground_body(0, i, delta, context, true, false);
                } else if (delta_old.contains(right_predicate)) {
                    ground_body(0, i, delta, context, false, true);
                }
            }
        }
    }
}

inline void concurrent_seminaive_join(Rule &rule, Dataset &D, Dataset &delta_old, tbb::concurrent_unordered_map<FactKey,tbb::concurrent_vector<Interval>> &delta_new,
                                      Index &D_index) {
    static Dataset tmp_delta_old; // empty dataset for seminaive join
    static Index tmp_index; // empty index for seminaive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    // delta: map literal_index -> vector<Entity> (size 1 for unary, size 2 for binary)
    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                // set entity from delta
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                // visited handling
                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else if (i < visited) {
                    t = apply(grounded_literal, D);
                } else {
                    t = apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }
                    delta_new[FactKey(head_predicate, *replaced_head_entity)].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited,
                             global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false, true)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false, true)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    ground_body(0, i, delta, context, false, false);
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    ground_body(0, i, delta, context, true, false);
                } else if (delta_old.contains(right_predicate)) {
                    ground_body(0, i, delta, context, false, true);
                }
            }
        }
    }
}

inline void tbb_concurrent_seminaive_join_single_fact(Rule &rule, Dataset &D, Dataset &delta_old, tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > &delta_new,
                                      Index &D_index) {
    static Dataset tmp_delta_old; // empty dataset for seminaive join
    static Index tmp_index; // empty index for seminaive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    // delta: map literal_index -> vector<Entity> (size 1 for unary, size 2 for binary)
    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                // set entity from delta
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                // visited handling
                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else if (i < visited) {
                    t = apply(grounded_literal, D);
                } else {
                    t = apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[FactKey(head_predicate, *replaced_head_entity)].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited,
                             global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false, true)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false, true)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    const auto &delta_old_entity = delta_old[single_lit.getPredicate()].begin()->first;
                    const auto &rule_entity = single_lit.getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if(!loop_broken) {
                        ground_body(0, i, delta, context, false, false);
                    }
                    context.clear();
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    const auto &delta_old_entity = delta_old[left_predicate].begin()->first;
                    const auto &rule_entity = binary_lit.getLeftLiteral().getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if(!loop_broken) {
                        ground_body(0, i, delta, context, true, false);
                    }
                    context.clear();
                } else if (delta_old.contains(right_predicate)) {
                    const auto &delta_old_entity = delta_old[right_predicate].begin()->first;
                    const auto &rule_entity = binary_lit.getRightLiteral().getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if(!loop_broken) {
                        ground_body(0, i, delta, context, false, true);
                    }
                    context.clear();
                }
            }
        }
    }
}

inline void tbb_concurrent_seminaive_join_single_fact(
    Rule &rule,
    ConcurrentDataset &D,
    Dataset &delta_old,
    tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > &delta_new,
    ConcurrentIndex &D_index) {
    static Dataset tmp_delta_old;
    static Index tmp_index;

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );
    Index delta_old_index;
    build_index(delta_old, delta_old_index);

    using DeltaMap = vector<vector<Entity> >;
    using CtxMap = std::unordered_map<std::string, std::string>;

    std::function<void(int, int, DeltaMap &, CtxMap &, bool, bool)> ground_body;
    ground_body = [&](int global_literal_index,
                      int visited,
                      DeltaMap &delta,
                      CtxMap &context,
                      bool is_left,
                      bool is_right) {
        if (global_literal_index == literals.size()) {
            std::vector<std::vector<Interval> > T;

            for (int i = 0; i < rule.body.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (!grounded_literal) return;

                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }

                std::vector<Interval> t;

                if (i == visited && grounded_literal->type == BINARY) {
                    auto *binary_lit = dynamic_cast<BinaryLiteral *>(grounded_literal.get());
                    const auto opt = binary_lit->opt.operatorType;
                    auto t1_list = is_left
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), delta_old)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), D);
                    auto t2_list = is_right
                                       ? ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), D)
                                       : ::apply(make_shared<SingleLiteral>(binary_lit->getRightLiteral()), delta_old);
                    if (opt == Until) {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = until_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    } else {
                        if (!t1_list.empty() && !t2_list.empty()) {
                            for (const auto &t1: t1_list) {
                                for (const auto &t2: t2_list) {
                                    auto tmp_t = since_deduce(*dynamic_cast<BinaryLiteral *>(grounded_literal.get()),
                                                              t1, t2);
                                    if (tmp_t.has_value()) {
                                        t.push_back(*tmp_t);
                                    }
                                }
                            }
                        }
                    }
                } else if (i == visited) {
                    t = apply(grounded_literal, delta_old);
                } else if (i < visited) {
                    t = apply(grounded_literal, D);
                } else {
                    t = apply(grounded_literal, D, delta_old);
                }
                if (t.empty()) {
                    break;
                } else {
                    T.push_back(t);
                }
            }
            std::vector<std::vector<Interval> > n_T;
            for (size_t i = rule.body.size(); i < literals.size(); ++i) {
                shared_ptr<Literal> grounded_literal = literals[i]->clone();
                if (grounded_literal->type == BINARY) {
                    dynamic_cast<BinaryLiteral *>(grounded_literal.get())->setEntity(delta[i]);
                } else {
                    auto single_lit = dynamic_cast<SingleLiteral *>(grounded_literal.get());
                    if (single_lit->getPredicate().name != "Bottom" && single_lit->getPredicate().name != "Top") {
                        single_lit->setEntity(delta[i][0]);
                    }
                }
                auto t = apply(grounded_literal, D);
                if (t.empty()) {
                    break;
                } else {
                    n_T.push_back(t);
                }
            }
            std::vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) {
                merged_n_T = interval_merge(n_T);
            } else {
                merged_n_T = {};
            }

            optional<Entity> replaced_head_entity;
            if (head_entity.has_value()) {
                replaced_head_entity.emplace(std::vector<Term>{});
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity->items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity->items.push_back(new_term);
                        } else {
                            throw std::runtime_error("Variable in head not found in context during semi-naive join.");
                        }
                    }
                }
            } else {
                replaced_head_entity = nullopt;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                std::vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][*replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(*replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[FactKey(head_predicate, *replaced_head_entity)].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, visited, delta, context, is_left, is_right);
                } else {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index, delta_old, global_literal_index == visited,
                             global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit->getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit->getRightLiteral().getPredicate();

                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             current_literal, context, D, D_index,
                             delta_old, global_literal_index == visited, global_literal_index > visited)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());
                        ground_body(global_literal_index + 1, visited, delta, new_context, is_left, is_right);
                        delta.pop_back();
                    }
                } else {
                    if (global_literal_index == visited) {
                        if (is_left) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, delta_old,
                                     delta_old_index, tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D,
                                         D_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        } else if (is_right) {
                            for (auto &&[left_entity,tmp_context1]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                     tmp_delta_old)) {
                                auto new_context = context;
                                new_context.insert(tmp_context1.begin(), tmp_context1.end());
                                for (auto &&[right_entity,tmp_context2]: ground_generator(
                                         make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                         delta_old, delta_old_index, tmp_delta_old)) {
                                    delta.push_back({left_entity, right_entity});
                                    auto newer_context = new_context;
                                    newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                    ground_body(global_literal_index + 1, visited, delta, newer_context, is_left,
                                                is_right);
                                    delta.pop_back();
                                }
                            }
                        }
                    } else if (global_literal_index > visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 delta_old, false, true)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context, D, D_index,
                                     delta_old, false, true)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    } else if (global_literal_index < visited) {
                        for (auto &&[left_entity,tmp_context1]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit->getLeftLiteral()), context, D, D_index,
                                 tmp_delta_old)) {
                            auto new_context = context;
                            new_context.insert(tmp_context1.begin(), tmp_context1.end());
                            for (auto &&[right_entity,tmp_context2]: ground_generator(
                                     make_shared<SingleLiteral>(binary_lit->getRightLiteral()), new_context,
                                     D, D_index, tmp_delta_old)) {
                                delta.push_back({left_entity, right_entity});
                                auto newer_context = new_context;
                                newer_context.insert(tmp_context2.begin(), tmp_context2.end());
                                ground_body(global_literal_index + 1, visited, delta, newer_context, is_left, is_right);
                                delta.pop_back();
                            }
                        }
                    }
                }
            }
        }
    };

    if (delta_old.empty()) {
        return;
    } else {
        DeltaMap delta;
        CtxMap context;
        for (size_t i = 0; i < rule.body.size(); i++) {
            if (literals[i]->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(literals[i].get());
                if (delta_old.contains(single_lit.getPredicate())) {
                    const auto &delta_old_entity = delta_old[single_lit.getPredicate()].begin()->first;
                    const auto &rule_entity = single_lit.getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        ground_body(0, i, delta, context, false, false);
                    }
                    context.clear();
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(literals[i].get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (delta_old.contains(left_predicate)) {
                    const auto &delta_old_entity = delta_old[left_predicate].begin()->first;
                    const auto &rule_entity = binary_lit.getLeftLiteral().getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        ground_body(0, i, delta, context, true, false);
                    }
                    context.clear();
                } else if (delta_old.contains(right_predicate)) {
                    const auto &delta_old_entity = delta_old[right_predicate].begin()->first;
                    const auto &rule_entity = binary_lit.getRightLiteral().getEntity();
                    bool loop_broken = false;
                    for (size_t i = 0; i < delta_old_entity->size(); ++i) {
                        Term term1 = rule_entity->items[i];
                        Term term2 = delta_old_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        ground_body(0, i, delta, context, false, true);
                    }
                    context.clear();
                }
            }
        }
    }
}

#endif //METEOR_CPP_SEMINAIVE_JOIN_H
