//
// Created by Alex on 2025/12/30.
//

#ifndef METEOR_CPP_COALESCE_H
#define METEOR_CPP_COALESCE_H
#include <vector>
#include "../canonical/CanonicalRepresentation.h"
#include "../classes/Interval.h"


using namespace std;

vector<Interval> coalescing(vector<Interval>& old_intervals);
tbb::concurrent_vector<Interval> coalescing(tbb::concurrent_vector<Interval>& old_intervals);
void coalescing_d(Dataset& D);
void coalescing_d(ConcurrentDataset& D);
void coalescing_d(ConcurrentDataset& D, size_t thread_num);

#endif //METEOR_CPP_COALESCE_H
