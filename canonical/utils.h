//
// Created by Alex on 2026/1/5.
//

#ifndef METEOR_CPP_UTILS_H
#define METEOR_CPP_UTILS_H
#include <utility>

#include "CanonicalRepresentation.h"
#include "ConcurrentCanonicalRepresentation.h"
#include "../classes/Interval.h"
#include "../classes/Rule.h"

class Factset;
class Atom;
using namespace std;

bool has_same_pattern(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2);

bool has_same_facts(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2, const Dataset &D);

bool has_same_facts(const vector<Interval> &ruler_intervals_1, const vector<Interval> &ruler_intervals_2, const ConcurrentDataset &D);

bool fact_entailment(
    const Dataset &D,
    const Atom &fact,
    const Interval &base_interval,
    const optional<unordered_map<string, vector<Interval> > > &left_period,
    const optional<Value> &left_len,
    const optional<unordered_map<string, vector<Interval> > > &right_period,
    const optional<Value> &right_len);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > origin_find_left_period(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_simplified(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_kmp(
    const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR);

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > parallel_find_left_period_kmp(
//     const Dataset &D, const Interval &left_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_left_period_kmp(
    const ConcurrentDataset &D, const Interval &left_interval_range, ConcurrentCanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > origin_find_right_period(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_simplified(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_simplified(
    const ConcurrentDataset &D, const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_kmp(
    const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR);

// pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > parallel_find_right_period_kmp(
//     const Dataset &D, const Interval &right_interval_range, CanonicalRepresentation &CR);

pair<optional<Interval>, optional<unordered_map<Interval, vector<string> > > > find_right_period_kmp(
    const ConcurrentDataset &D, const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR);

vector<Interval> build_right_ruler_intervals(const Interval &right_interval_range, CanonicalRepresentation &CR);

vector<Interval> build_right_ruler_intervals(const Interval &right_interval_range, ConcurrentCanonicalRepresentation &CR);

vector<Interval> build_left_ruler_intervals(const Interval &left_interval_range, CanonicalRepresentation &CR);

vector<Interval> build_left_ruler_intervals(const Interval &left_interval_range, ConcurrentCanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
origin_naive_find_periods(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
naive_find_periods(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_naive_find_periods(CanonicalRepresentation &CR);

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// naive_parallel_find_periods(CanonicalRepresentation &CR);

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// parallel_naive_parallel_find_periods(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
seminaive_find_periods(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_seminaive_find_periods(ConcurrentCanonicalRepresentation &CR);

tuple<bool, Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > seminaive_join_worker(
    Factset &set_0, Factset &set_1, Factset &set_2, int thread_id, atomic<int> &iter,
    vector<atomic<int>> &thread_iter, atomic<bool> &flag,
    ConcurrentCanonicalRepresentation &CR);

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// seminaive_parallel_find_periods(CanonicalRepresentation &CR);

// tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
//     optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
// parallel_seminaive_parallel_find_periods(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
tbb_parallel_find_periods_seminaive(CanonicalRepresentation &CR);

tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
    optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> >
parallel_seminaive_find_periods_test(ConcurrentCanonicalRepresentation &CR);

bool compare_canonical_representations_with_period_expansion(
    const CanonicalRepresentation &CR1,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR1_period_result,
    const CanonicalRepresentation &CR2,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR2_period_result);

bool compare_canonical_and_concurrent_representations_with_period_expansion(
    const CanonicalRepresentation &CR1,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR1_period_result,
    const ConcurrentCanonicalRepresentation &CR2,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR2_period_result);

bool compare_canonical_and_concurrent_representations_with_period_expansion(
    const ConcurrentCanonicalRepresentation &CR1,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR1_period_result,
    const CanonicalRepresentation &CR2,
    const tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value>,
        optional<Interval>, optional<unordered_map<string, vector<Interval> > >, optional<Value> > &CR2_period_result);

#endif //METEOR_CPP_UTILS_H
