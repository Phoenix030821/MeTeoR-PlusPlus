//
// Created by Alex on 2026/1/9.
//

#ifndef METEOR_CPP_GROUND_H
#define METEOR_CPP_GROUND_H
#include <coroutine>
#include <ranges>
#include <utility>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>
#include <stdexcept>

#include "join_util.h"
#include "../classes/Entity.h"
#include "../classes/Literal.h"
#include "../utils/operate_dataset.h"
using namespace std;

template<typename T>
class Generator {
public:
    struct promise_type;
    using handle_type = std::coroutine_handle<promise_type>;

    struct promise_type {
        std::optional<T> current_value;

        Generator get_return_object() {
            return Generator{handle_type::from_promise(*this)};
        }

        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }

        std::suspend_always yield_value(T value) noexcept {
            current_value = std::move(value);
            return {};
        }

        void return_void() {
        }

        void unhandled_exception() { std::terminate(); }
    };

    explicit Generator(handle_type h) : coro(h) {
    }

    Generator(Generator &&other) noexcept : coro(other.coro) {
        other.coro = nullptr;
    }

    ~Generator() {
        if (coro) coro.destroy();
    }

    struct iterator {
        handle_type coro;
        bool done;

        iterator(handle_type h, bool d) : coro(h), done(d) {
        }

        iterator &operator++() {
            coro.resume();
            done = coro.done();
            return *this;
        }

        const T &operator*() const {
            return *coro.promise().current_value;
        }

        bool operator==(std::default_sentinel_t) const {
            return done;
        }
    };

    iterator begin() {
        if (coro) {
            coro.resume();
            return {coro, coro.done()};
        }
        return {coro, true};
    }

    std::default_sentinel_t end() { return {}; }

private:
    handle_type coro;
};

inline std::string join(const std::vector<std::string> &v,
                        const std::string &sep) {
    std::string result;
    for (size_t i = 0; i < v.size(); ++i) {
        if (i > 0)
            result += sep;
        result += v[i];
    }
    return result;
}

inline Generator<pair<Entity, unordered_map<string, string> > > ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, Dataset &D, Index &D_index,
    Dataset &delta_old, bool visited = false, bool flag = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else if (!flag) {
        if (!D.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) &&
                D[predicate].contains(*entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) &&
                D[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &tmp_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
        }
    } else {
        if (!D.contains(predicate)) {
            co_return;
        }
        if (entity->size() == 1 && entity->items[0].name == "nan") {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                if (Interval::list_inclusion(D[predicate][entity], delta_old[predicate][entity])) {
                    co_return;
                }
            }
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    if (Interval::list_inclusion(D[predicate][*entity], delta_old[predicate][*entity])) {
                        co_return;
                    }
                }
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) && D[predicate].contains(replaced_entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(replaced_entity)) {
                    if (Interval::list_inclusion(D[predicate][replaced_entity],
                                                 delta_old[predicate][replaced_entity])) {
                        co_return;
                    }
                }
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            if (delta_old.contains(predicate) &&
                                delta_old[predicate].contains(constant_entity)) {
                                if (Interval::list_inclusion(D[predicate][constant_entity],
                                                             delta_old[predicate][constant_entity])) {
                                    continue;
                                }
                            }
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                if (delta_old.contains(predicate) &&
                                    delta_old[predicate].contains(constant_entity)) {
                                    if (Interval::list_inclusion(D[predicate][constant_entity],
                                                                 delta_old[predicate][constant_entity])) {
                                        continue;
                                    }
                                }
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &constant_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = constant_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        if (delta_old.contains(predicate) &&
                            delta_old[predicate].contains(constant_entity)) {
                            if (Interval::list_inclusion(D[predicate][constant_entity],
                                                         delta_old[predicate][constant_entity])) {
                                continue;
                            }
                        }
                        co_yield {*constant_entity, tmp_context};
                    }
                }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > new_ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, Dataset &D, Index &D_index,
    Dataset &delta_old, bool visited = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        //考虑delta_old
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else{
        if (!D.contains(predicate) && !delta_old.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if ((D.contains(predicate) && D[predicate].contains(*entity)) ||
                (delta_old.contains(predicate) && delta_old[predicate].contains(entity))) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if ((D.contains(predicate) && D[predicate].contains(replaced_entity)) ||
                (delta_old.contains(predicate) && delta_old[predicate].contains(replaced_entity))) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            }
            else {
                for (const auto &tmp_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
            for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, ConcurrentDataset &D, ConcurrentIndex &D_index,
    Dataset &delta_old, bool visited = false, bool flag = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else if (!flag) {
        if (!D.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) &&
                D[predicate].contains(*entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) &&
                D[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &tmp_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
        }
    } else {
        if (!D.contains(predicate)) {
            co_return;
        }
        if (entity->size() == 1 && entity->items[0].name == "nan") {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                if (Interval::list_inclusion(D[predicate][entity], delta_old[predicate][entity])) {
                    co_return;
                }
            }
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    if (Interval::list_inclusion(D[predicate][*entity], delta_old[predicate][*entity])) {
                        co_return;
                    }
                }
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) && D[predicate].contains(replaced_entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(replaced_entity)) {
                    if (Interval::list_inclusion(D[predicate][replaced_entity],
                                                 delta_old[predicate][replaced_entity])) {
                        co_return;
                    }
                }
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            if (delta_old.contains(predicate) &&
                                delta_old[predicate].contains(constant_entity)) {
                                if (Interval::list_inclusion(D[predicate][constant_entity],
                                                             delta_old[predicate][constant_entity])) {
                                    continue;
                                }
                            }
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                if (delta_old.contains(predicate) &&
                                    delta_old[predicate].contains(constant_entity)) {
                                    if (Interval::list_inclusion(D[predicate][constant_entity],
                                                                 delta_old[predicate][constant_entity])) {
                                        continue;
                                    }
                                }
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &constant_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = constant_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        if (delta_old.contains(predicate) &&
                            delta_old[predicate].contains(constant_entity)) {
                            if (Interval::list_inclusion(D[predicate][constant_entity],
                                                         delta_old[predicate][constant_entity])) {
                                continue;
                            }
                        }
                        co_yield {*constant_entity, tmp_context};
                    }
                }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > new_ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, ConcurrentDataset &D, ConcurrentIndex &D_index,
    Dataset &delta_old, bool visited = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    }
    else{
        if (!D.contains(predicate) && !delta_old.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if ((D.contains(predicate) && D[predicate].contains(*entity)) ||
                (delta_old.contains(predicate) && delta_old[predicate].contains(entity))) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if ((D.contains(predicate) && D[predicate].contains(replaced_entity)) ||
                (delta_old.contains(predicate) && delta_old[predicate].contains(replaced_entity))) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (D.contains(predicate)) {
                if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &constant_entity: D[predicate] | views::keys) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            }
            else {
                for (const auto &tmp_entity: D[predicate] | views::keys) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
            }
            if (delta_old.contains(predicate)) {
                for (const auto &tmp_entity: delta_old[predicate] | views::keys) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.name) {
                        loop_broken = true;
                        break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, ConcurrentDataset &D, ConcurrentIndex &D_index,
    ConcurrentDataset &delta_old, bool visited = false, bool flag = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &[tmp_entity, _]: delta_old[predicate]) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else if (!flag) {
        if (!D.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) &&
                D[predicate].contains(*entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) &&
                D[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[tmp_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
        }
    } else {
        if (!D.contains(predicate)) {
            co_return;
        }
        if (entity->size() == 1 && entity->items[0].name == "nan") {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                if (Interval::list_inclusion(D[predicate][entity], delta_old[predicate][entity])) {
                    co_return;
                }
            }
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    if (Interval::list_inclusion(D[predicate][*entity], delta_old[predicate][*entity])) {
                        co_return;
                    }
                }
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) && D[predicate].contains(replaced_entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(replaced_entity)) {
                    if (Interval::list_inclusion(D[predicate][replaced_entity],
                                                 delta_old[predicate][replaced_entity])) {
                        co_return;
                    }
                }
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            if (delta_old.contains(predicate) &&
                                delta_old[predicate].contains(constant_entity)) {
                                if (Interval::list_inclusion(D[predicate][constant_entity],
                                                             delta_old[predicate][constant_entity])) {
                                    continue;
                                }
                            }
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index.contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                if (delta_old.contains(predicate) &&
                                    delta_old[predicate].contains(constant_entity)) {
                                    if (Interval::list_inclusion(D[predicate][constant_entity],
                                                                 delta_old[predicate][constant_entity])) {
                                        continue;
                                    }
                                }
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[constant_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = constant_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        if (delta_old.contains(predicate) &&
                            delta_old[predicate].contains(constant_entity)) {
                            if (Interval::list_inclusion(D[predicate][constant_entity],
                                                         delta_old[predicate][constant_entity])) {
                                continue;
                            }
                        }
                        co_yield {*constant_entity, tmp_context};
                    }
                }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, ConcurrentDataset &D, Index &D_index,
    ConcurrentDataset &delta_old, bool visited = false, bool flag = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &[tmp_entity, _]: delta_old[predicate]) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else if (!flag) {
        if (!D.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) &&
                D[predicate].contains(*entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) &&
                D[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[tmp_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
        }
    } else {
        if (!D.contains(predicate)) {
            co_return;
        }
        if (entity->size() == 1 && entity->items[0].name == "nan") {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                if (Interval::list_inclusion(D[predicate][entity], delta_old[predicate][entity])) {
                    co_return;
                }
            }
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    if (Interval::list_inclusion(D[predicate][*entity], delta_old[predicate][*entity])) {
                        co_return;
                    }
                }
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) && D[predicate].contains(replaced_entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(replaced_entity)) {
                    if (Interval::list_inclusion(D[predicate][replaced_entity],
                                                 delta_old[predicate][replaced_entity])) {
                        co_return;
                    }
                }
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            if (delta_old.contains(predicate) &&
                                delta_old[predicate].contains(constant_entity)) {
                                if (Interval::list_inclusion(D[predicate][constant_entity],
                                                             delta_old[predicate][constant_entity])) {
                                    continue;
                                }
                            }
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index.contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                if (delta_old.contains(predicate) &&
                                    delta_old[predicate].contains(constant_entity)) {
                                    if (Interval::list_inclusion(D[predicate][constant_entity],
                                                                 delta_old[predicate][constant_entity])) {
                                        continue;
                                    }
                                }
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[constant_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = constant_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        if (delta_old.contains(predicate) &&
                            delta_old[predicate].contains(constant_entity)) {
                            if (Interval::list_inclusion(D[predicate][constant_entity],
                                                         delta_old[predicate][constant_entity])) {
                                continue;
                            }
                        }
                        co_yield {*constant_entity, tmp_context};
                    }
                }
            }
        }
    }
}

inline Generator<pair<Entity, unordered_map<string, string> > > ground_generator(
    shared_ptr<Literal> literal, unordered_map<string, string> &context, Dataset &D, Index &D_index,
    ConcurrentDataset &delta_old, bool visited = false, bool flag = false) {
    if (literal->type == BINARY) {
        throw runtime_error("Ground generator does not support binary literals!");
    }
    auto single_lit = *dynamic_cast<SingleLiteral *>(literal.get());
    auto predicate = single_lit.getPredicate();
    auto entity = single_lit.getEntity();
    if (visited) {
        if (!delta_old.contains(predicate)) {
            co_return;
        }
        if (entity->items.size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            for (const auto &[tmp_entity, _]: delta_old[predicate]) {
                unordered_map<string, string> tmp_context;
                bool loop_broken = false;
                for (size_t i = 0; i < entity->size(); ++i) {
                    Term term1 = entity->items[i];
                    Term term2 = tmp_entity->items[i];

                    if (term1.type == CONSTANT && term1.name != term2.name ||
                        term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name ||
                        term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] != term2.
                        name) {
                        loop_broken = true;
                        break;
                    } else {
                        if (term1.type == VARIABLE) {
                            tmp_context[term1.name] = term2.name;
                        }
                    }
                }
                if (!loop_broken) {
                    co_yield {*tmp_entity, tmp_context};
                }
            }
        }
    } else if (!flag) {
        if (!D.contains(predicate)) {
            co_return;
        }

        if (entity->size() == 1 && entity->items[0].name == "nan") {
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) &&
                D[predicate].contains(*entity)) {
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) &&
                D[predicate].contains(replaced_entity)) {
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index[predicate].contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[tmp_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = tmp_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        co_yield {*tmp_entity, tmp_context};
                    }
                }
            }
        }
    } else {
        if (!D.contains(predicate)) {
            co_return;
        }
        if (entity->size() == 1 && entity->items[0].name == "nan") {
            if (delta_old.contains(predicate) &&
                delta_old[predicate].contains(entity)) {
                if (Interval::list_inclusion(D[predicate][entity], delta_old[predicate][entity])) {
                    co_return;
                }
            }
            co_yield {*entity, {}};
        } else if (!contain_variable(*entity)) {
            if (D.contains(predicate) && D[predicate].contains(*entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(*entity)) {
                    if (Interval::list_inclusion(D[predicate][*entity], delta_old[predicate][*entity])) {
                        co_return;
                    }
                }
                co_yield {*entity, {}};
            }
        } else if (!contain_variable_after_replace(*entity, context)) {
            Entity replaced_entity({});
            for (const auto &term: entity->items) {
                if (term.type == VARIABLE) {
                    Term new_term(context[term.name], CONSTANT);
                    replaced_entity.items.push_back(new_term);
                } else {
                    replaced_entity.items.push_back(term);
                }
            }
            if (D.contains(predicate) && D[predicate].contains(replaced_entity)) {
                if (delta_old.contains(predicate) &&
                    delta_old[predicate].contains(replaced_entity)) {
                    if (Interval::list_inclusion(D[predicate][replaced_entity],
                                                 delta_old[predicate][replaced_entity])) {
                        co_return;
                    }
                }
                co_yield {replaced_entity, {}};
            }
        } else {
            if (!D_index.empty()) {
                vector<string> index_str_vec;
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    Term term = entity->items[i];
                    if (term.type == CONSTANT) {
                        index_str_vec.push_back(to_string(i) + "@" + term.name);
                    } else {
                        if (context.contains(term.name)) {
                            index_str_vec.push_back(to_string(i) + "@" + context[term.name]);
                        }
                    }
                }
                string index_str = join(index_str_vec, "||");
                if (index_str.empty()) {
                    for (const auto &[constant_entity, _]: D[predicate]) {
                        unordered_map<string, string> tmp_context;
                        bool loop_broken = false;
                        for (size_t i = 0; i < entity->size(); ++i) {
                            Term term1 = entity->items[i];
                            Term term2 = constant_entity->items[i];

                            if (term1.type == CONSTANT && term1.name != term2.name ||
                                term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.
                                name ||
                                term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                                term2.name) {
                                loop_broken = true;
                                break;
                            } else {
                                if (term1.type == VARIABLE) {
                                    tmp_context[term1.name] = term2.name;
                                }
                            }
                        }
                        if (!loop_broken) {
                            if (delta_old.contains(predicate) &&
                                delta_old[predicate].contains(constant_entity)) {
                                if (Interval::list_inclusion(D[predicate][constant_entity],
                                                             delta_old[predicate][constant_entity])) {
                                    continue;
                                }
                            }
                            co_yield {*constant_entity, tmp_context};
                        }
                    }
                } else {
                    if (D_index.contains(index_str)) {
                        for (auto &constant_entity: D_index[predicate][index_str]) {
                            unordered_map<string, string> tmp_context;
                            bool loop_broken = false;
                            for (size_t i = 0; i < entity->size(); ++i) {
                                Term term1 = entity->items[i];
                                Term term2 = constant_entity->items[i];

                                if (term1.type == CONSTANT && term1.name != term2.name ||
                                    term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] !=
                                    term2.name ||
                                    term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.
                                        name] != term2.name) {
                                    loop_broken = true;
                                    break;
                                } else {
                                    if (term1.type == VARIABLE) {
                                        tmp_context[term1.name] = term2.name;
                                    }
                                }
                            }
                            if (!loop_broken) {
                                if (delta_old.contains(predicate) &&
                                    delta_old[predicate].contains(constant_entity)) {
                                    if (Interval::list_inclusion(D[predicate][constant_entity],
                                                                 delta_old[predicate][constant_entity])) {
                                        continue;
                                    }
                                }
                                co_yield {*constant_entity, tmp_context};
                            }
                        }
                    }
                }
            } else {
                for (const auto &[constant_entity, _]: D[predicate]) {
                    unordered_map<string, string> tmp_context;
                    bool loop_broken = false;
                    for (size_t i = 0; i < entity->size(); ++i) {
                        Term term1 = entity->items[i];
                        Term term2 = constant_entity->items[i];

                        if (term1.type == CONSTANT && term1.name != term2.name ||
                            term1.type == VARIABLE && context.contains(term1.name) && context[term1.name] != term2.name
                            ||
                            term1.type == VARIABLE && tmp_context.contains(term1.name) && tmp_context[term1.name] !=
                            term2.name) {
                            loop_broken = true;
                            break;
                        } else {
                            if (term1.type == VARIABLE) {
                                tmp_context[term1.name] = term2.name;
                            }
                        }
                    }
                    if (!loop_broken) {
                        if (delta_old.contains(predicate) &&
                            delta_old[predicate].contains(constant_entity)) {
                            if (Interval::list_inclusion(D[predicate][constant_entity],
                                                         delta_old[predicate][constant_entity])) {
                                continue;
                            }
                        }
                        co_yield {*constant_entity, tmp_context};
                    }
                }
            }
        }
    }
}

#endif //METEOR_CPP_GROUND_H
