//
// Created by Alex on 2025/12/30.
//

#ifndef METEOR_CPP_TYPE_H
#define METEOR_CPP_TYPE_H
#include <string>
#include <unordered_map>
#include <vector>
#include <optional>
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <tbb/concurrent_vector.h>
#include <tbb/concurrent_unordered_map.h>

#include "classes/ConcurrentHashmap.h"

class Predicate;
class Interval;
class Entity;


using namespace std;
typedef boost::multiprecision::cpp_dec_float_50 Value;
typedef unordered_map<Predicate, unordered_map<optional<Entity>, vector<Interval> > > Dataset;
typedef unordered_map<Predicate, unordered_map<string, vector<optional<Entity> > > > Index;

typedef tbb::concurrent_unordered_map<Predicate, tbb::concurrent_unordered_map<optional<Entity>, tbb::concurrent_vector<Interval> > > ConcurrentDataset;
typedef tbb::concurrent_unordered_map<Predicate, tbb::concurrent_unordered_map<string, tbb::concurrent_vector<optional<Entity> > > > ConcurrentIndex;

#endif //METEOR_CPP_TYPE_H
