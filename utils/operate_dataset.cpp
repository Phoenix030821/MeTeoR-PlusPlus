//
// Created by Alex on 2026/1/13.
//
#include <iostream>
#include "operate_dataset.h"

#include <fstream>
#include <ranges>

#include "../type.h"
#include "../classes/Interval.h"
#include "../classes/Entity.h"
#include "../classes/Predicate.h"
#include "../classes/Term.h"
#include "../classes/TimePoint.h"
#include "../materialization/coalesce.h"
#include "concurrent_copier.h"
using namespace std;

namespace {
    void prune_empty_dataset_entries(Dataset &D) {
        for (auto pred_it = D.begin(); pred_it != D.end();) {
            auto &entity_map = pred_it->second;
            for (auto ent_it = entity_map.begin(); ent_it != entity_map.end();) {
                if (ent_it->second.empty()) {
                    ent_it = entity_map.erase(ent_it);
                } else {
                    ++ent_it;
                }
            }

            if (entity_map.empty()) {
                pred_it = D.erase(pred_it);
            } else {
                ++pred_it;
            }
        }
    }
}

void print_dataset(const Dataset &D) {
    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (const auto &interval: intervals) {
                if (entity->size() == 1 && entity->items[0].name == "nan") {
                    cout << predicate.to_string() << "@" + interval.to_string() << endl;
                    continue;
                }
                cout << predicate.to_string() << "(";
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    cout << entity->items[i].to_string();
                    if (i != entity->items.size() - 1) {
                        cout << ",";
                    }
                }
                cout << ")@";
                cout << interval.to_string() << endl;
            }
        }
    }
}

void print_dataset(const ConcurrentDataset &D) {
    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (const auto &interval: intervals) {
                if (entity->size() == 1 && entity->items[0].name == "nan") {
                    cout << predicate.to_string() << "@" + interval.to_string() << endl;
                    continue;
                }
                cout << predicate.to_string() << "(";
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    cout << entity->items[i].to_string();
                    if (i != entity->items.size() - 1) {
                        cout << ",";
                    }
                }
                cout << ")@";
                cout << interval.to_string() << endl;
            }
        }
    }
}

void write_dataset_to_file(const Dataset &D, const string &filename) {
    ofstream outfile(filename);
    if (!outfile.is_open()) {
        cerr << "Failed to open file: " << filename << endl;
        return;
    }

    vector<string> lines;

    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (const auto &interval: intervals) {
                string line;
                if (entity->size() == 1 && entity->items[0].name == "nan") {
                    line = predicate.to_string() + "@" + interval.to_string();
                    lines.emplace_back(std::move(line));
                    continue;
                }
                line = predicate.to_string() + "(";
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    line += entity->items[i].to_string();
                    if (i != entity->items.size() - 1) {
                        line += ",";
                    }
                }
                line += ")@";
                line += interval.to_string();
                lines.emplace_back(std::move(line));
            }
        }
    }

    sort(lines.begin(), lines.end());
    for (const auto &line: lines) {
        outfile << line << endl;
    }

    outfile.close();
}

void write_dataset_to_file(const ConcurrentDataset &D, const string &filename) {
    ofstream outfile(filename);
    if (!outfile.is_open()) {
        cerr << "Failed to open file: " << filename << endl;
        return;
    }

    vector<string> lines;

    for (const auto &[predicate, entity_map]: D) {
        for (const auto &[entity, intervals]: entity_map) {
            for (const auto &interval: intervals) {
                string line;
                if (entity->size() == 1 && entity->items[0].name == "nan") {
                    line = predicate.to_string() + "@" + interval.to_string();
                    lines.emplace_back(std::move(line));
                    continue;
                }
                line = predicate.to_string() + "(";
                for (size_t i = 0; i < entity->items.size(); ++i) {
                    line += entity->items[i].to_string();
                    if (i != entity->items.size() - 1) {
                        line += ",";
                    }
                }
                line += ")@";
                line += interval.to_string();
                lines.emplace_back(std::move(line));
            }
        }
    }

    sort(lines.begin(), lines.end());
    for (const auto &line: lines) {
        outfile << line << endl;
    }

    outfile.close();
}

void write_dataset_to_file(const vector<tuple<Predicate, optional<Entity>, vector<Interval> > > &D,
                           const string &filename) {
    ofstream outfile(filename);
    if (!outfile.is_open()) {
        cerr << "Failed to open file: " << filename << endl;
        return;
    }

    vector<string> lines;

    for (const auto &[predicate, entity,intervals]: D) {
        for (const auto &interval: intervals) {
            string line;
            if (entity->size() == 1 && entity->items[0].name == "nan") {
                line = predicate.to_string() + "@" + interval.to_string();
                lines.emplace_back(std::move(line));
                continue;
            }
            line = predicate.to_string() + "(";
            for (size_t i = 0; i < entity->items.size(); ++i) {
                line += entity->items[i].to_string();
                if (i != entity->items.size() - 1) {
                    line += ",";
                }
            }
            line += ")@";
            line += interval.to_string();
            lines.emplace_back(std::move(line));
        }
    }

    sort(lines.begin(), lines.end());
    for (const auto &line: lines) {
        outfile << line << endl;
    }

    outfile.close();
}

bool dataset_same(const Dataset &D1, const Dataset &D2) {
    try {
        // forward: D1 -> D2
        for (const auto &[predicate, entity_map1]: D1) {
            // 若 D2 缺 predicate，这里会被后续访问触发异常 or 可显式判定
            const auto &entity_map2 = D2.at(predicate);

            for (const auto &[entity, intervals1]: entity_map1) {
                const auto &intervals2 = entity_map2.at(entity);

                for (size_t i = 0; i < intervals1.size(); ++i) {
                    if (i >= intervals2.size() || intervals1[i] != intervals2[i]) {
                        cout << "The interval " << intervals1[i].to_string() << " is not the same" << endl;
                        return false;
                    }
                }
            }

            // backward under same predicate: D2 -> D1
            for (const auto &[entity, intervals2]: entity_map2) {
                const auto &intervals1 = entity_map1.at(entity);

                for (size_t i = 0; i < intervals2.size(); ++i) {
                    if (i >= intervals1.size() || intervals2[i] != intervals1[i]) {
                        cout << "The interval " << intervals2[i].to_string() << " is not the same" << endl;
                        return false;
                    }
                }
            }
        }
    } catch (const std::exception &e) {
        cout << "The error is in the dataset_Same" << endl;
        cout << "Exception: " << e.what() << endl;
        return false;
    } catch (...) {
        cout << "The error is in the dataset_Same" << endl;
        cout << "Exception: unknown" << endl;
        return false;
    }
    return true;
}

Dataset dataset_difference(Dataset &D1, Dataset &D2) {
    Dataset result;

    // 避免 keys 视图元素按值拷贝（predicate/entity 通常是可拷贝但不必要）
    for (const auto &predicate: D1 | views::keys) {
        auto d2p_it = D2.find(predicate);
        if (d2p_it != D2.end()) {
            auto &d1_entity_map = D1[predicate];
            auto &d2_entity_map = d2p_it->second;

            for (const auto &entity: d1_entity_map | views::keys) {
                auto d2e_it = d2_entity_map.find(entity);
                if (d2e_it != d2_entity_map.end()) {
                    // 这里仍需要副本：后面要 sort；若直接引用会改变 D1/D2 内部顺序
                    auto interval1 = d1_entity_map.at(entity);
                    auto interval2 = d2e_it->second;

                    sort(interval1.begin(), interval1.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });
                    sort(interval2.begin(), interval2.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });

                    auto res = Interval::diff_list_sorted(interval1, interval2);
                    if (!res.empty()) {
                        result[predicate][entity] = std::move(res);
                    }
                } else {
                    // 避免再次用 D1[predicate][entity] 触发多次查找
                    result[predicate][entity] = d1_entity_map.at(entity);
                }
            }
        } else {
            // 避免 predicate 再次拷贝/查找
            result[predicate] = D1.at(predicate);
        }
    }

    coalescing_d(result);
    prune_empty_dataset_entries(result);
    return result;
}

Dataset dataset_difference(ConcurrentDataset &D1, Dataset &D2) {
    Dataset result;

    for (const auto &[predicate, d1_entity_map]: D1) {
        auto d2p_it = D2.find(predicate);
        if (d2p_it != D2.end()) {
            auto &d2_entity_map = d2p_it->second;

            for (const auto &[entity, intervals1_const]: d1_entity_map) {
                std::vector<Interval> interval1 = convert_to_vector(intervals1_const);
                auto d2e_it = d2_entity_map.find(entity);
                if (d2e_it != d2_entity_map.end()) {
                    auto interval2 = d2e_it->second;

                    sort(interval1.begin(), interval1.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });
                    sort(interval2.begin(), interval2.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });

                    auto res = Interval::diff_list_sorted(interval1, interval2);
                    if (!res.empty()) {
                        result[predicate][entity] = std::move(res);
                    }
                } else {
                    result[predicate][entity] = std::move(interval1);
                }
            }
        } else {
            for (const auto &[entity, intervals1_const]: d1_entity_map) {
                result[predicate][entity] = convert_to_vector(intervals1_const);
            }
        }
    }

    coalescing_d(result);
    prune_empty_dataset_entries(result);
    return result;
}

Dataset dataset_difference(Dataset &D1, ConcurrentDataset &D2) {
    Dataset result;

    for (const auto &[predicate, d1_entity_map]: D1) {
        auto d2p_it = D2.find(predicate);
        if (d2p_it != D2.end()) {
            auto &d2_entity_map = d2p_it->second;

            for (const auto &[entity, intervals1_const]: d1_entity_map) {
                std::vector<Interval> interval1(intervals1_const.begin(), intervals1_const.end());
                auto d2e_it = d2_entity_map.find(entity);
                if (d2e_it != d2_entity_map.end()) {
                    auto interval2 = convert_to_vector(d2e_it->second);

                    sort(interval1.begin(), interval1.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });
                    sort(interval2.begin(), interval2.end(),
                         [](const Interval &a, const Interval &b) {
                             return a.left_value < b.left_value;
                         });

                    auto res = Interval::diff_list_sorted(interval1, interval2);
                    if (!res.empty()) {
                        result[predicate][entity] = std::move(res);
                    }
                } else {
                    result[predicate][entity] = std::move(interval1);
                }
            }
        } else {
            for (const auto &[entity, intervals1_const]: d1_entity_map) {
                result[predicate][entity] = std::vector<Interval>(
                    intervals1_const.begin(),
                    intervals1_const.end());
            }
        }
    }

    coalescing_d(result);
    prune_empty_dataset_entries(result);
    return result;
}
