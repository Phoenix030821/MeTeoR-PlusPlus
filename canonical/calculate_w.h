//
// Created by Alex on 2025/12/29.
//

#ifndef METEOR_CPP_CALCULATE_W_H
#define METEOR_CPP_CALCULATE_W_H
#include "../classes/Literal.h"
#include "../classes/Rule.h"

using namespace std;


shared_ptr<Literal> strengthening_transformation(shared_ptr<Literal> literal);
vector<Rule> transformation(vector<Rule> rules);
Value get_w(vector<Rule> rules);
#endif //METEOR_CPP_CALCULATE_W_H
