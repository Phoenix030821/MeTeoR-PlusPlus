//
// Created by Alex on 2025/12/30.
//

#ifndef METEOR_CPP_BUILD_INDEX_H
#define METEOR_CPP_BUILD_INDEX_H
#include <optional>


#include "../classes/Entity.h"
#include "../classes/Predicate.h"
#include "../type.h"

inline void build_index(Dataset &D, Index &D_index) {
    for (auto &[predicate, entity_map]: D) {
        for (auto &[entity_optional, intervals]: entity_map) {
            // Python: if len(entity) == 1: break
            auto entity = *entity_optional;
            if (entity.size() == 1) {
                break;
            }

            // 单变量索引
            for (size_t i = 0; i < entity.size(); ++i) {
                const auto &item = entity[i];
                string key = to_string(i) + "@" + item.name;
                D_index[predicate][key].push_back(entity);
            }

            // 双变量索引（len(entity) > 2）
            if (entity.size() > 2) {
                for (size_t i = 0; i < entity.size(); ++i) {
                    for (size_t j = i + 1; j < entity.size(); ++j) {
                        const auto &item1 = entity[i];
                        const auto &item2 = entity[j];
                        string key =
                                to_string(i) + "@" + item1.name +
                                "||" +
                                to_string(j) + "@" + item2.name;

                        D_index[predicate][key].push_back(entity);
                    }
                }
            }
        }
    }
}

inline void build_index(ConcurrentDataset &D, ConcurrentIndex &D_index) {
    for (auto &[predicate, entity_map]: D) {
        for (auto &[entity_optional, intervals]: entity_map) {
            // Python: if len(entity) == 1: break
            auto entity = *entity_optional;
            if (entity.size() == 1) {
                break;
            }

            // 单变量索引
            for (size_t i = 0; i < entity.size(); ++i) {
                const auto &item = entity[i];
                string key = to_string(i) + "@" + item.name;
                D_index[predicate][key].push_back(entity);
            }

            // 双变量索引（len(entity) > 2）
            if (entity.size() > 2) {
                for (size_t i = 0; i < entity.size(); ++i) {
                    for (size_t j = i + 1; j < entity.size(); ++j) {
                        const auto &item1 = entity[i];
                        const auto &item2 = entity[j];
                        string key =
                                to_string(i) + "@" + item1.name +
                                "||" +
                                to_string(j) + "@" + item2.name;

                        D_index[predicate][key].push_back(entity);
                    }
                }
            }
        }
    }
}

#endif //METEOR_CPP_BUILD_INDEX_H
