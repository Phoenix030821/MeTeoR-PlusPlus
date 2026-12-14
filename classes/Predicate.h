//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_PREDICATE_H
#define METEOR_CPP_PREDICATE_H
#include <string>
using namespace std;



class Predicate {
public:
    string name;
    Predicate() = default;
    Predicate(string name): name(std::move(name)) {
    }

    bool operator==(const Predicate &other) const {
        return other.name == name;
    }
    string to_string() const {
        return name;
    }

    string getName() const {
        return name;
    }
    void setName(string new_name) {
        name = std::move(new_name);
    }
};

namespace std {
    template<>
    struct hash<Predicate> {
        size_t operator()(const Predicate &p) const noexcept {
            return std::hash<std::string>{}(p.to_string());
        }
    };
}


#endif //METEOR_CPP_PREDICATE_H