//
// Created by Alex on 2026/1/7.
//

#ifndef METEOR_CPP_NAIVE_JOIN_H
#define METEOR_CPP_NAIVE_JOIN_H
#include "../classes/Rule.h"
#include "apply.h"
#include "ground.h"
#include "join_util.h"

inline void naive_join(Rule& rule, Dataset &D, Dataset &delta_new, Index &D_index) {
    static Dataset tmp_delta_old; // empty dataset for naive join
    static Index tmp_index; // empty index for naive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );

    function<void(
        unsigned int,
        vector<vector<Entity> > &,
        unordered_map<string, string> &)> ground_body;

    ground_body = [&](unsigned int global_literal_index,
                      vector<vector<Entity> > &delta,
                      unordered_map<string, string> &context) {
        if (global_literal_index == literals.size()) {
            vector<vector<Interval> > T;


            for (size_t i = 0; i < rule.body.size(); ++i) {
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
                    T.push_back(t);
                }
            }
            vector<vector<Interval> > n_T;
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
                n_T.push_back(t);
            }
            vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) //What is negative_body_atoms?
            {
                merged_n_T = interval_merge(T); //How could "n_T = interval_merge(T)" worked in python???
            }
            Entity replaced_head_entity({});
            if (head_entity->size() > 1 || head_entity->items[0].name != "nan") {
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity.items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity.items.push_back(new_term);
                        } else {
                            throw runtime_error(
                                "Head variables in Rule(" + rule.to_string() + ") do not appear in the body");
                        }
                    }
                }
            } else {
                replaced_head_entity = *head_entity;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    if (merged_T.size() != 1) {
                        throw runtime_error("merged_T size !=1 in naive_join");
                    }
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                    //How could "T = Interval.diff(T, exclude_t)" worked in python??? Maybe we should use Interval::diff_list.
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[head_predicate][replaced_head_entity].insert(
                        delta_new[head_predicate][replaced_head_entity].end(),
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
                    ground_body(global_literal_index + 1, delta, context);
                } else {
                    for (auto &&[tmp_entity, tmp_context]: ground_generator(
                             current_literal, context, D, D_index, tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getRightLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else {
                    for (auto &&[left_entity,tmp_context1]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, tmp_index,
                             tmp_delta_old)) {
                        auto new_context = context;
                        new_context.insert(tmp_context1.begin(), tmp_context1.end());
                        // auto ground_vec2=ground_vector(make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D);
                        for (auto &&[right_entity,tmp_context2]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D, tmp_index,
                                 tmp_delta_old)) {
                            delta.push_back({left_entity, right_entity});

                            new_context.insert(tmp_context2.begin(), tmp_context2.end());

                            ground_body(global_literal_index + 1, delta, new_context);

                            delta.pop_back();
                        }
                    }
                }
            }
        }
    };

    vector<vector<Entity> > delta;

    unordered_map<string, string> context;

    ground_body(0, delta, context);
}

inline void concurrent_naive_join(Rule& rule, Dataset &D, ConcurrentDataset &delta_new,
                                  Index &D_index) {
    static ConcurrentDataset tmp_delta_old; // empty dataset for naive join
    static Index tmp_index; // empty index for naive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );

    function<void(
        unsigned int,
        vector<vector<Entity> > &,
        unordered_map<string, string> &)> ground_body;

    ground_body = [&](unsigned int global_literal_index,
                      vector<vector<Entity> > &delta,
                      unordered_map<string, string> &context) {
        if (global_literal_index == literals.size()) {
            vector<vector<Interval> > T;


            for (size_t i = 0; i < rule.body.size(); ++i) {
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
                    T.push_back(t);
                }
            }
            vector<vector<Interval> > n_T;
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
                n_T.push_back(t);
            }
            vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) //What is negative_body_atoms?
            {
                merged_n_T = interval_merge(T); //How could "n_T = interval_merge(T)" worked in python???
            }
            Entity replaced_head_entity({});
            if (head_entity->size() > 1 || head_entity->items[0].name != "nan") {
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity.items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity.items.push_back(new_term);
                        } else {
                            throw runtime_error(
                                "Head variables in Rule(" + rule.to_string() + ") do not appear in the body");
                        }
                    }
                }
            } else {
                replaced_head_entity = *head_entity;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    if (merged_T.size() != 1) {
                        throw runtime_error("merged_T size !=1 in naive_join");
                    }
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                    //How could "T = Interval.diff(T, exclude_t)" worked in python??? Maybe we should use Interval::diff_list.
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[head_predicate][replaced_head_entity].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, delta, context);
                } else {
                    for (auto &&[tmp_entity, tmp_context]: ground_generator(
                             current_literal, context, D, D_index, tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getRightLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else {
                    for (auto &&[left_entity,tmp_context1]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, tmp_index,
                             tmp_delta_old)) {
                        auto new_context = context;
                        new_context.insert(tmp_context1.begin(), tmp_context1.end());
                        // auto ground_vec2=ground_vector(make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D);
                        for (auto &&[right_entity,tmp_context2]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D, tmp_index,
                                 tmp_delta_old)) {
                            delta.push_back({left_entity, right_entity});

                            new_context.insert(tmp_context2.begin(), tmp_context2.end());

                            ground_body(global_literal_index + 1, delta, new_context);

                            delta.pop_back();
                        }
                    }
                }
            }
        }
    };

    vector<vector<Entity> > delta;

    unordered_map<string, string> context;

    ground_body(0, delta, context);
}

inline void concurrent_naive_join(Rule& rule, Dataset &D, tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > &delta_new,
                                  Index &D_index) {
    static ConcurrentDataset tmp_delta_old; // empty dataset for naive join
    static Index tmp_index; // empty index for naive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );

    function<void(
        unsigned int,
        vector<vector<Entity> > &,
        unordered_map<string, string> &)> ground_body;

    ground_body = [&](unsigned int global_literal_index,
                      vector<vector<Entity> > &delta,
                      unordered_map<string, string> &context) {
        if (global_literal_index == literals.size()) {
            vector<vector<Interval> > T;


            for (size_t i = 0; i < rule.body.size(); ++i) {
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
                    T.push_back(t);
                }
            }
            vector<vector<Interval> > n_T;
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
                n_T.push_back(t);
            }
            vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) //What is negative_body_atoms?
            {
                merged_n_T = interval_merge(T); //How could "n_T = interval_merge(T)" worked in python???
            }
            Entity replaced_head_entity({});
            if (head_entity->size() > 1 || head_entity->items[0].name != "nan") {
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity.items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity.items.push_back(new_term);
                        } else {
                            throw runtime_error(
                                "Head variables in Rule(" + rule.to_string() + ") do not appear in the body");
                        }
                    }
                }
            } else {
                replaced_head_entity = *head_entity;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    if (merged_T.size() != 1) {
                        throw runtime_error("merged_T size !=1 in naive_join");
                    }
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                    //How could "T = Interval.diff(T, exclude_t)" worked in python??? Maybe we should use Interval::diff_list.
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[FactKey{head_predicate, replaced_head_entity}].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, delta, context);
                } else {
                    for (auto &&[tmp_entity, tmp_context]: ground_generator(
                             current_literal, context, D, D_index, tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getRightLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else {
                    for (auto &&[left_entity,tmp_context1]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, tmp_index,
                             tmp_delta_old)) {
                        auto new_context = context;
                        new_context.insert(tmp_context1.begin(), tmp_context1.end());
                        // auto ground_vec2=ground_vector(make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D);
                        for (auto &&[right_entity,tmp_context2]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D, tmp_index,
                                 tmp_delta_old)) {
                            delta.push_back({left_entity, right_entity});

                            new_context.insert(tmp_context2.begin(), tmp_context2.end());

                            ground_body(global_literal_index + 1, delta, new_context);

                            delta.pop_back();
                        }
                    }
                }
            }
        }
    };

    vector<vector<Entity> > delta;

    unordered_map<string, string> context;

    ground_body(0, delta, context);
}

inline void concurrent_naive_join(Rule& rule, ConcurrentDataset &D, ConcurrentDataset &delta_new,
                                  ConcurrentIndex &D_index) {
    static ConcurrentDataset tmp_delta_old; // empty dataset for naive join
    static Index tmp_index; // empty index for naive join

    auto head_entity = rule.head.getEntity();
    auto head_predicate = rule.head.getPredicate();
    auto literals = rule.body;
    literals.insert(
        literals.end(),
        rule.negative_body.begin(),
        rule.negative_body.end()
    );

    function<void(
        unsigned int,
        vector<vector<Entity> > &,
        unordered_map<string, string> &)> ground_body;

    ground_body = [&](unsigned int global_literal_index,
                      vector<vector<Entity> > &delta,
                      unordered_map<string, string> &context) {
        if (global_literal_index == literals.size()) {
            vector<vector<Interval> > T;


            for (size_t i = 0; i < rule.body.size(); ++i) {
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
                    T.push_back(t);
                }
            }
            vector<vector<Interval> > n_T;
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
                n_T.push_back(t);
            }
            vector<Interval> merged_n_T;
            if (!n_T.empty() && n_T.size() == rule.negative_body.size()) //What is negative_body_atoms?
            {
                merged_n_T = interval_merge(T); //How could "n_T = interval_merge(T)" worked in python???
            }
            Entity replaced_head_entity({});
            if (head_entity->size() > 1 || head_entity->items[0].name != "nan") {
                for (const auto &term: head_entity->items) {
                    if (term.type == CONSTANT) {
                        replaced_head_entity.items.push_back(term);
                    } else {
                        if (context.contains(term.name)) {
                            Term new_term(context[term.name], CONSTANT);
                            replaced_head_entity.items.push_back(new_term);
                        } else {
                            throw runtime_error(
                                "Head variables in Rule(" + rule.to_string() + ") do not appear in the body");
                        }
                    }
                }
            } else {
                replaced_head_entity = *head_entity;
            }
            if (T.size() == literals.size()) {
                auto merged_T = interval_merge(T);
                vector<Interval> exclude_t;
                if (!T.empty() && !n_T.empty()) {
                    exclude_t = interval_merge({merged_T, merged_n_T});
                }
                if (!exclude_t.empty()) {
                    if (merged_T.size() != 1) {
                        throw runtime_error("merged_T size !=1 in naive_join");
                    }
                    merged_T = Interval::diff(merged_T[0], exclude_t);
                    //How could "T = Interval.diff(T, exclude_t)" worked in python??? Maybe we should use Interval::diff_list.
                }
                if (!merged_T.empty()) {
                    if (rule.head.type != ATOM) {
                        Dataset tmp_D;
                        tmp_D[head_predicate][replaced_head_entity] = merged_T;
                        SingleLiteral tmp_head = rule.head;
                        tmp_head.setEntity(replaced_head_entity);
                        merged_T = reverse_apply(make_shared<SingleLiteral>(tmp_head), tmp_D);
                    }

                    delta_new[head_predicate][replaced_head_entity].grow_by(merged_T.begin(), merged_T.end());
                }
            }
        } else {
            const auto &current_literal = literals[global_literal_index];
            if (current_literal->type != BINARY) {
                auto single_lit = *dynamic_cast<SingleLiteral *>(current_literal.get());
                if (single_lit.getPredicate().name == "Bottom" || single_lit.getPredicate().name == "Top") {
                    ground_body(global_literal_index + 1, delta, context);
                } else {
                    for (auto &&[tmp_entity, tmp_context]: ground_generator(
                             current_literal, context, D, D_index, tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                }
            } else {
                auto binary_lit = *dynamic_cast<BinaryLiteral *>(current_literal.get());
                auto left_predicate = binary_lit.getLeftLiteral().getPredicate();
                auto right_predicate = binary_lit.getRightLiteral().getPredicate();
                if (left_predicate.name == "Bottom" || left_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getRightLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else if (right_predicate.name == "Bottom" || right_predicate.name == "Top") {
                    for (auto &&[tmp_entity,tmp_context]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, D_index,
                             tmp_delta_old)) {
                        delta.push_back({tmp_entity});
                        auto new_context = context;
                        new_context.insert(tmp_context.begin(), tmp_context.end());

                        ground_body(global_literal_index + 1, delta, new_context);

                        delta.pop_back();
                    }
                } else {
                    for (auto &&[left_entity,tmp_context1]: ground_generator(
                             make_shared<SingleLiteral>(binary_lit.getLeftLiteral()), context, D, tmp_index,
                             tmp_delta_old)) {
                        auto new_context = context;
                        new_context.insert(tmp_context1.begin(), tmp_context1.end());
                        // auto ground_vec2=ground_vector(make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D);
                        for (auto &&[right_entity,tmp_context2]: ground_generator(
                                 make_shared<SingleLiteral>(binary_lit.getRightLiteral()), new_context, D, tmp_index,
                                 tmp_delta_old)) {
                            delta.push_back({left_entity, right_entity});

                            new_context.insert(tmp_context2.begin(), tmp_context2.end());

                            ground_body(global_literal_index + 1, delta, new_context);

                            delta.pop_back();
                        }
                    }
                }
            }
        }
    };

    vector<vector<Entity> > delta;

    unordered_map<string, string> context;

    ground_body(0, delta, context);
}

#endif //METEOR_CPP_NAIVE_JOIN_H
