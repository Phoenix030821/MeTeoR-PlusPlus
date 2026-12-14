//
// Created by Alex on 2025/12/29.
//
#include "calculate_w.h"

shared_ptr<Literal> strengthening_transformation(shared_ptr<Literal> literal) {
    vector<Operator> new_operators;
    auto new_literal = literal->clone();

    if (new_literal->type == BINARY) {
        BinaryLiteral *binaryLiteral = dynamic_cast<BinaryLiteral *>(new_literal.get());
        Operator opt = binaryLiteral->opt;
        if (opt.operatorType == Since) {
            opt.operatorType = Diamondminus;
        } else {
            opt.operatorType = Diamondplus;
        }
        if (binaryLiteral->right_literal.type==ATOM) {
            new_literal = make_shared<SingleLiteral>(binaryLiteral->right_literal.atom, vector{opt});
        } else {
            new_literal = make_shared<SingleLiteral>(binaryLiteral->right_literal);
            SingleLiteral *singleLiteral = dynamic_cast<SingleLiteral *>(new_literal.get());
            singleLiteral->operators.insert(singleLiteral->operators.begin(), opt);
        }
    }

    SingleLiteral *singleLiteral = dynamic_cast<SingleLiteral *>(new_literal.get()); //singleLiteral equals new_literal
    if (singleLiteral->type==ATOM) {
        return new_literal;
    }

    for (auto &op: singleLiteral->operators) {
        if (op.operatorType == Boxplus) {
            op.operatorType = Diamondplus;
            new_operators.push_back(op);
        } else if (op.operatorType == Boxminus) {
            op.operatorType = Diamondminus;
            new_operators.push_back(op);
        } else {
            new_operators.push_back(op);
        }
    }
    singleLiteral->operators = new_operators;
    return new_literal;
}

vector<Rule> transformation(vector<Rule> rules) {
    vector<Rule> new_rules;

    for (auto &rule: rules) {
        SingleLiteral head = rule.head;
        vector<shared_ptr<Literal> > body;
        for (auto &body_literal: rule.body) {
            body.push_back(strengthening_transformation(body_literal));
        }
        new_rules.push_back(Rule(head, body));
    }
    return new_rules;
}

Value get_w(vector<Rule> rules) {
    vector<Rule> new_rules = transformation(rules);
    Value max_w = 0;

    for (auto &rule: new_rules) {
        auto head = rule.head;
        Interval w_interval = Interval(Value(0), Value(0), false, false);
        if (head.type!=ATOM) {
            // rule中":-"左侧不是原子的，即包含MTL操作符
            for (auto opt: head.operators) {
                if (opt.operatorType == Boxminus) {
                    if (!opt.interval.right_value.is_pos_inf()) {
                        w_interval = Interval::circle_sub(opt.interval, w_interval);
                    }
                } else {
                    if (!opt.interval.right_value.is_pos_inf()) {
                        w_interval = Interval::add(opt.interval, w_interval);
                    }
                }
            }
        }
        for (auto literal: rule.body) {
            Interval tmp_w_interval = w_interval;
            if (literal.get()->type!=ATOM) {
                for (auto opt: dynamic_cast<SingleLiteral *>(literal.get())->operators) {
                    if (opt.operatorType == Diamondminus) {
                        if (!opt.interval.right_value.is_pos_inf()) {
                            tmp_w_interval = Interval::add(opt.interval, tmp_w_interval);
                        }
                    } else {
                        if (!opt.interval.right_value.is_pos_inf()) {
                            tmp_w_interval = Interval::circle_sub(opt.interval, tmp_w_interval);
                        }
                    }
                }
            }
            max_w = max(abs(tmp_w_interval.right_value.get_value()), max_w);
        }
    }
    return max_w;
}
