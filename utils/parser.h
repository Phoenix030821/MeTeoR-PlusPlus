//
// Created by Alex on 2026/1/13.
//

#ifndef METEOR_CPP_PARSER_H
#define METEOR_CPP_PARSER_H
#include <vector>
#include <string>
#include <memory>
#include <algorithm>
#include <stdexcept>
#include <cctype>
#include "../classes/Rule.h"
using namespace std;

Rule parse_rule(string line);
void parse_str_fact(string line,Predicate& predicate,Entity& entity,Interval& interval);
Atom parse_atom(string atom_str);
vector<string> parse_body(const string& body);
Operator parse_operator(const string& operator_str);
shared_ptr<Literal> parse_literal(string literal);
#endif //METEOR_CPP_PARSER_H

