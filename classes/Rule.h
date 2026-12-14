//
// Created by Alex on 2025/12/23.
//

#ifndef METEOR_CPP_RULE_H
#define METEOR_CPP_RULE_H
#include "Literal.h"

class Rule {
public:
    SingleLiteral head;
    vector<shared_ptr<Literal> > body;
    vector<shared_ptr<Literal> > negative_body;

    Rule(const SingleLiteral &head, const vector<shared_ptr<Literal> > &body={},
         const vector<shared_ptr<Literal> > &negative_body = {})
    : head(head), body(body), negative_body(negative_body) {
    }

    string to_string() {
        if (negative_body.empty()) {
            string s;
            for (auto literal: body) {
                if (literal==body.back()) {
                    s+=literal->to_string();
                }else {
                    s += literal->to_string() + ",";
                }
            }
            return head.to_string() + ":-" + s;
        } else {
            string s1;
            for (auto literal: body) {
                if (literal==body.back()) {
                    s1+=literal->to_string();
                }else {
                    s1 += literal->to_string() + ",";
                }
            }
            string s2;
            for (auto literal: negative_body) {
                if (literal==body.back()) {
                    s2+=literal->to_string();
                }else {
                    s2 += literal->to_string() + ",";
                }
            }
            return head.to_string() + ":-" + s1 + "||" + s2;
        }
    }
};


#endif //METEOR_CPP_RULE_H
