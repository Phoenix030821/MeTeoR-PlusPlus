//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_TERM_H
#define METEOR_CPP_TERM_H
#include <string>
#include <utility>

using namespace std;

enum TermType {
    CONSTANT,
    VARIABLE
};

class Term {
public:
    string name;
    TermType type;
    Term(string name, TermType type=CONSTANT) : name(std::move(name)), type(type) {
    }

    size_t hash() {
        return std::hash<std::string>()(name + (type==CONSTANT ? "constant" : "variable"));
    }

    string to_string() const{
        return name;
    }

    bool operator==(const Term &other) const {
        return name == other.name && type == other.type;
    }
};

namespace std {
    template<>
    struct hash<Term> {
        size_t operator()(const Term &t) const noexcept {
            return std::hash<std::string>{}(t.to_string());
        }
    };
}

#endif //METEOR_CPP_TERM_H
