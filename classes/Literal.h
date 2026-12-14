//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_LITERAL_H
#define METEOR_CPP_LITERAL_H
#include <string>
#include <utility>

#include "Atom.h"
#include "Interval.h"
using namespace std;

enum OperatorType {
    Boxminus,
    Boxplus,
    Diamondplus,
    Diamondminus,
    Since,
    Until
};

enum LiteralType {
    ATOM,
    SINGLE,
    BINARY
};

class Operator {
public:
    OperatorType operatorType;
    Interval interval;

    Operator(OperatorType operatortype, Interval interval) : operatorType(operatortype), interval(std::move(interval)) {
    }
    Operator(const string& operator_name,Interval interval) : interval(std::move(interval)) {
        if (operator_name == "Boxminus") {
            operatorType = Boxminus;
        } else if (operator_name == "Boxplus") {
            operatorType = Boxplus;
        } else if (operator_name == "Diamondplus") {
            operatorType = Diamondplus;
        } else if (operator_name == "Diamondminus") {
            operatorType = Diamondminus;
        } else if (operator_name == "Since") {
            operatorType = Since;
        } else if (operator_name == "Until") {
            operatorType = Until;
        } else {
            throw std::runtime_error("Invalid operator name: " + operator_name);
        }
    }

    bool operator==(const Operator &other) const {
        return other.operatorType == operatorType && other.interval == interval;
    }

    string getName() const {
        switch (operatorType) {
            case Boxminus:
                return "Boxminus";
            case Boxplus:
                return "Boxplus";
            case Diamondplus:
                return "Diamondplus";
            case Diamondminus:
                return "Diamondminus";
            case Since:
                return "Since";
            case Until:
                return "Until";
        }
        return "";
    }

    string to_string() {
        return getName() + interval.to_string();
    }
};
class Literal {
public:
    LiteralType type;
    virtual ~Literal() = default;
    virtual optional<string> getOptName(){return nullopt;} ;
    virtual string to_string(){return "";};
    virtual size_t hash(){return 0;};

    virtual shared_ptr<Literal> clone() const = 0;

};
class SingleLiteral:public Literal{
public:
    Atom atom;
    vector<Operator> operators;

    SingleLiteral(Atom atom, vector<Operator> operators) : atom(std::move(atom)), operators(std::move(operators)) {
        type = this->operators.empty() ? ATOM : SINGLE;
    }

    Predicate getPredicate() {
        return atom.getPredicate();
    }

    optional<Entity> getEntity() {
        return atom.getEntity();
    }

    void setEntity(optional<Entity> new_entity) {
        atom.setEntity(std::move(new_entity));
    }

    optional<string> getOptName() override {
        if (operators.empty()) {
            return nullopt;
        } else {
            return operators[0].getName();
        }
    }

    bool operator==(const SingleLiteral &other) const {
        return other.atom == atom && other.operators == operators;
    }

    string to_string() override {
        string result;

        for (auto opt: operators) {
            result += opt.to_string();
        }
        result += atom.to_string();
        return result;
    }

    size_t hash() override {
        string s = to_string();
        return std::hash<std::string>{}(s);
    }

    shared_ptr<Literal> clone() const override {
        return make_shared<SingleLiteral>(*this);
    }
};

class BinaryLiteral:public Literal {
public:
    SingleLiteral left_literal;
    SingleLiteral right_literal;
    Operator opt;

    BinaryLiteral(SingleLiteral left_literal, SingleLiteral right_literal, Operator opt)
        : left_literal(std::move(left_literal)), right_literal(std::move(right_literal)), opt(std::move(opt)) {
        type = BINARY;
    }

     optional<string> getOptName() override {
        return opt.getName();
    }

    SingleLiteral getLeftLiteral() const {
        return left_literal;
    }

    SingleLiteral getRightLiteral() const {
        return right_literal;
    }

    void setEntity(vector<Entity> entities) {
        if (left_literal.getPredicate().getName() == "Top") {
            left_literal.setEntity(entities[0]);
        } else if (right_literal.getPredicate().getName() == "Top") {
            right_literal.setEntity(entities[0]);
        } else {
            left_literal.setEntity(entities[0]);
            right_literal.setEntity(entities[1]);
        }
    }

    bool operator==(const BinaryLiteral &other) const {
        return other.left_literal == left_literal && other.right_literal == right_literal && other.opt == opt;
    }

    string to_string() override {
        return left_literal.to_string() + opt.to_string() + right_literal.to_string();
    }

    size_t hash() override {
        string s = to_string();
        return std::hash<std::string>{}(s);
    }

    shared_ptr<Literal> clone() const override {
        return make_shared<BinaryLiteral>(*this);
    }
};


#endif //METEOR_CPP_LITERAL_H
