//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_ENTITY_H
#define METEOR_CPP_ENTITY_H
#include <vector>
#include "Term.h"

using namespace std;
class Entity {
public:
    vector<Term> items;
    Entity(vector<Term> items) : items(std::move(items)) {}
    bool operator==(const Entity &other) const {
        return this->items == other.items;
    }

    /* 下标访问（可修改） */
    Term& operator[](size_t index) {
        return items[index];
    }

    /* 下标访问（只读） */
    const Term& operator[](size_t index) const {
        return items[index];
    }

    size_t size() const {
        return items.size();
    }

    string to_string() const{
        string result;
        for (size_t i = 0; i < items.size(); ++i) {
            result += items[i].to_string();
            if (i != items.size() - 1) {
                result += ",";
            }
        }
        return result;
    }
};
namespace std {
    template<>
    struct hash<Entity> {
        size_t operator()(const Entity &e) const noexcept {
            return std::hash<std::string>{}(e.to_string());
        }
    };
}


#endif //METEOR_CPP_ENTITY_H