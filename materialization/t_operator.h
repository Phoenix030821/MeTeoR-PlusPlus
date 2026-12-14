//
// Created by Alex on 2026/1/7.
//

#ifndef METEOR_CPP_T_OPERATOR_H
#define METEOR_CPP_T_OPERATOR_H
#include <iostream>
#include <atomic>
#include <chrono>
#include <algorithm>
#include <mutex>
#include <unordered_map>
#include <vector>
#include "naive_join.h"
#include "seminaive_join.h"
#include "../type.h"
#include "../classes/Rule.h"
#include "../utils/thread_config.h"
#include <tbb/task_group.h>
#include <tbb/task_arena.h>
#include <tbb/parallel_for.h>
#include <tbb/blocked_range.h>

inline Dataset naive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index) {
    Dataset delta_new;

    for (auto &rule: rules) {
        naive_join(rule, D, delta_new, D_index);
    }
    return delta_new;
}

inline ConcurrentDataset
parallel_naive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index) {
    auto function_start = std::chrono::high_resolution_clock::now();
    ConcurrentDataset delta_new;

    const std::size_t rule_count = rules.size();
    if (rule_count == 0) {
        auto function_end = std::chrono::high_resolution_clock::now();
        std::chrono::duration<double, std::milli> total_time = function_end - function_start;
        // std::cout << "parallel_naive_immediate_consequence_operator [Dataset] time: "
        //           << total_time.count() << " ms" << std::endl;
        return delta_new;
    }

    tbb::parallel_for(tbb::blocked_range<std::size_t>(0, rule_count),
                      [&](const tbb::blocked_range<std::size_t> &range) {
                          for (std::size_t i = range.begin(); i < range.end(); ++i) {
                              concurrent_naive_join(rules[i], D, delta_new, D_index);
                          }
                      });
    auto function_end = std::chrono::high_resolution_clock::now();
    std::chrono::duration<double, std::milli> total_time = function_end - function_start;
    // std::cout << "parallel_naive_immediate_consequence_operator [Dataset] time: "
    //           << total_time.count() << " ms" << std::endl;
    return delta_new;
}

inline tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> >
parallel_naive_immediate_consequence_operator_concurrent_unordered_map(vector<Rule> &rules, Dataset &D,
                                                                       Index &D_index) {
    tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_new;

    const std::size_t rule_count = rules.size();
    if (rule_count == 0) {
        return delta_new;
    }

    tbb::parallel_for(tbb::blocked_range<std::size_t>(0, rule_count),
                      [&](const tbb::blocked_range<std::size_t> &range) {
                          for (std::size_t i = range.begin(); i < range.end(); ++i) {
                              concurrent_naive_join(rules[i], D, delta_new, D_index);
                          }
                      });
    return delta_new;
}

inline ConcurrentDataset parallel_naive_immediate_consequence_operator(vector<Rule> &rules, ConcurrentDataset &D,
                                                                       ConcurrentIndex &D_index) {
    auto function_start = std::chrono::high_resolution_clock::now();
    ConcurrentDataset delta_new;

    const std::size_t rule_count = rules.size();
    if (rule_count == 0) {
        // auto function_end = std::chrono::high_resolution_clock::now();
        // std::chrono::duration<double, std::milli> total_time = function_end - function_start;
        // std::cout << "parallel_naive_immediate_consequence_operator [ConcurrentDataset] time: "
        //           << total_time.count() << " ms" << std::endl;
        return delta_new;
    }

    tbb::parallel_for(tbb::blocked_range<std::size_t>(0, rule_count),
                      [&](const tbb::blocked_range<std::size_t> &range) {
                          for (std::size_t i = range.begin(); i < range.end(); ++i) {
                              concurrent_naive_join(rules[i], D, delta_new, D_index);
                          }
                      });

    // auto function_end = std::chrono::high_resolution_clock::now();
    // std::chrono::duration<double, std::milli> total_time = function_end - function_start;
    // std::cout << "parallel_naive_immediate_consequence_operator [ConcurrentDataset] time: "
    //           << total_time.count() << " ms" << std::endl;
    return delta_new;
}

inline ConcurrentDataset original_fact_parallel_seminaive_immediate_consequence_operator(
    vector<Rule> &rules, Dataset &D, Index &D_index, Dataset &delta_old) {
    ConcurrentDataset delta_new;

    // 收集所有的 facts (predicate, entity) 对
    std::vector<std::pair<Predicate, optional<Entity> > > all_facts;
    for (const auto &[pred, entity_map]: delta_old) {
        for (const auto &[entity, _]: entity_map) {
            all_facts.emplace_back(pred, entity);
        }
    }

    const std::size_t fact_count = all_facts.size();
    if (fact_count == 0) {
        return delta_new;
    }

    std::size_t thread_num = meteor::get_configured_thread_count();
    if (thread_num > fact_count) thread_num = fact_count;

    const std::size_t chunk_size = (fact_count + thread_num - 1) / thread_num;

    // 记录每个线程的运行时间
    std::vector<std::chrono::duration<double> > thread_times(thread_num);
    tbb::task_group tg;
    for (std::size_t chunk = 0; chunk < thread_num; ++chunk) {
        const std::size_t begin = chunk * chunk_size;
        const std::size_t end = std::min(fact_count, begin + chunk_size);
        tg.run([&rules, &D, &delta_new, &D_index, &delta_old, &all_facts, &thread_times, begin, end, chunk] {
            auto start = std::chrono::high_resolution_clock::now();
            // 创建子集 delta_old_subset，包含 begin~end 范围的 facts
            Dataset delta_old_subset;
            for (std::size_t i = begin; i < end; ++i) {
                const auto &[pred, entity] = all_facts[i];
                delta_old_subset[pred][entity] = delta_old[pred][entity];
            }

            // 对每个规则执行 concurrent_seminaive_join
            for (auto &rule: rules) {
                concurrent_seminaive_join(rule, D, delta_old_subset, delta_new, D_index);
            }

            auto end_time = std::chrono::high_resolution_clock::now();
            thread_times[chunk] = end_time - start;
        });
    }
    tg.wait();

    std::cout << "Original thread execution times:" << std::endl;
    for (std::size_t i = 0; i < thread_num; ++i) {
        std::cout << "  Thread " << i << ": " << thread_times[i].count() << " seconds" << std::endl;
    }

    return delta_new;
}

inline tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> >
fact_parallel_seminaive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index,
                                                       tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<
                                                           Interval> > &delta_old) {
    tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_new;

    if (delta_old.empty() || rules.empty()) {
        return delta_new;
    }

    const std::size_t bucket_count = delta_old.unsafe_bucket_count();
    // cout<<"bucket_count="<<bucket_count<<endl;

    tbb::parallel_for(
        tbb::blocked_range<std::size_t>(0, bucket_count, bucket_count / (meteor::get_configured_thread_count())),
        [&](const tbb::blocked_range<std::size_t> &range) {
            Dataset delta_old_subset;
            for (std::size_t bucket = range.begin(); bucket < range.end(); ++bucket) {
                for (auto it = delta_old.unsafe_begin(bucket); it != delta_old.unsafe_end(bucket); ++it) {
                    const FactKey &fact_key = it->first;
                    const Predicate &pred = fact_key.predicate;
                    const optional<Entity> &entity = fact_key.entity;

                    delta_old_subset[pred][entity] = std::vector<Interval>(it->second.begin(), it->second.end());
                }
            }
            for (auto &rule: rules) {
                concurrent_seminaive_join(rule, D, delta_old_subset, delta_new, D_index);
            }
        }
    );


    // auto function_end = std::chrono::high_resolution_clock::now();
    // std::chrono::duration<double> total_time = function_end - function_start;
    // std::cout << "Total function execution time: " << total_time.count() << " seconds" << std::endl;

    return delta_new;
}

inline ConcurrentDataset rule_parallel_seminaive_immediate_consequence_operator(
    vector<Rule> &rules, Dataset &D, Index &D_index, Dataset &delta_old) {
    ConcurrentDataset delta_new;

    // 收集所有的 facts (predicate, entity) 对
    std::vector<std::pair<Predicate, optional<Entity> > > all_facts;
    for (const auto &[pred, entity_map]: delta_old) {
        for (const auto &[entity, _]: entity_map) {
            all_facts.emplace_back(pred, entity);
        }
    }

    const std::size_t rule_count = rules.size();
    if (rule_count == 0) {
        return delta_new;
    }

    tbb::parallel_for(tbb::blocked_range<std::size_t>(0, rule_count),
                      [&](const tbb::blocked_range<std::size_t> &range) {
                          for (std::size_t i = range.begin(); i < range.end(); ++i) {
                              concurrent_seminaive_join(rules[i], D, delta_old, delta_new, D_index);
                          }
                      });

    return delta_new;
}

inline Dataset semi_naive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index,
                                                         Dataset &delta_old) {
    auto function_start = std::chrono::high_resolution_clock::now();

    Dataset delta_new;
    for (auto &rule: rules) {
        seminaive_join(rule, D, delta_old, delta_new, D_index);
    }
    coalescing_d(delta_new);

    auto function_end = std::chrono::high_resolution_clock::now();
    std::chrono::duration<double> total_time = function_end - function_start;
    // std::cout << "semi_naive_immediate_consequence_operator execution time: " << total_time.count() << " seconds" << std::endl;

    return delta_new;
}

inline Dataset semi_naive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index) {
    Dataset delta_old;
    return semi_naive_immediate_consequence_operator(rules, D, D_index, delta_old);
}

inline tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> >
tbb_fact_parallel_seminaive_immediate_consequence_operator(vector<Rule> &rules, Dataset &D, Index &D_index,
                                                           tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector
                                                               <Interval> > &delta_old) {
    tbb::concurrent_unordered_map<FactKey, tbb::concurrent_vector<Interval> > delta_new;

    if (delta_old.empty() || rules.empty()) {
        return delta_new;
    }

    const std::size_t bucket_count = delta_old.unsafe_bucket_count();
    // cout<<"bucket_count="<<bucket_count<<endl;

    tbb::parallel_for(
        tbb::blocked_range<std::size_t>(0, bucket_count, bucket_count / (meteor::get_configured_thread_count())),
        [&](const tbb::blocked_range<std::size_t> &range) {
            for (std::size_t bucket = range.begin(); bucket < range.end(); ++bucket) {
                for (auto it = delta_old.unsafe_begin(bucket); it != delta_old.unsafe_end(bucket); ++it) {
                    Dataset delta_old_subset;
                    const FactKey &fact_key = it->first;
                    const Predicate &pred = fact_key.predicate;
                    const optional<Entity> &entity = fact_key.entity;

                    delta_old_subset[pred][entity] = std::vector<Interval>(it->second.begin(), it->second.end());
                    for (auto &rule: rules) {
                        tbb_concurrent_seminaive_join_single_fact(rule, D, delta_old_subset, delta_new, D_index);
                    }
                }
            }
        }
    );


    // auto function_end = std::chrono::high_resolution_clock::now();
    // std::chrono::duration<double> total_time = function_end - function_start;
    // std::cout << "Total function execution time: " << total_time.count() << " seconds" << std::endl;

    return delta_new;
}

#endif //METEOR_CPP_T_OPERATOR_H
