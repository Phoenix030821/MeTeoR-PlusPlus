//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_ATOM_H
#define METEOR_CPP_ATOM_H
#include <utility>

#include "Entity.h"
#include "Interval.h"
#include "Predicate.h"
using namespace std;

class Atom {
public:
    Predicate predicate;
    optional<Entity> entity;
    optional<Interval> interval;

    Atom(Predicate predicate, optional<Entity> entity = nullopt,
         optional<Interval> interval = nullopt) : predicate(predicate),
                                                  entity(std::move(entity)),
                                                  interval(std::move(interval)) {
    };
    Predicate getPredicate() { return predicate; }
    optional<Entity> getEntity() { return entity; }
    void setEntity(optional<Entity> new_entity) { this->entity = std::move(new_entity); }

    bool operator==(const Atom &other) const {
        if (other.interval == nullopt && this->interval == nullopt) {
            return this->predicate == other.predicate && this->entity == other.entity;
        } else if (other.interval != nullopt && this->interval != nullopt) {
            return this->predicate == other.predicate && this->entity == other.entity && this->interval == other.
                   interval;
        } else {
            return false;
        }
    }

    string to_string() const{
        if (interval != nullopt) {
            if (entity.has_value() && entity->size() > 0 && (*entity)[0].name != "nan") {
                return predicate.to_string() + "(" + entity->to_string() + ")@" + interval->to_string();
            } else {
                return predicate.to_string() + "@" + interval->to_string();
            }
        } else {
            if (entity.has_value()) {
                if (entity->size() == 1 && (*entity)[0].name == "nan") {
                    return predicate.to_string();
                } else {
                    return predicate.to_string() + "(" + entity->to_string() + ")";
                }
            } else {
                return predicate.to_string();
            }
        }
    }

    size_t hash() {
        std::string s = this->to_string();
        return std::hash<std::string>{}(s);
    }
};

namespace std {
    template<>
    struct hash<Atom> {
        size_t operator()(Atom const &a) const noexcept {
            return std::hash<std::string>{}(a.to_string());
        }
    };
}


#endif //METEOR_CPP_ATOM_H
