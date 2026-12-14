//
// Created by Alex on 2026/1/13.
//

#ifndef METEOR_CPP_OPERATE_DATASET_H
#define METEOR_CPP_OPERATE_DATASET_H
#include "../type.h"

void print_dataset(const Dataset &D);
void print_dataset(const ConcurrentDataset &D);

void write_dataset_to_file(const Dataset &D,const string &filename);
void write_dataset_to_file(const ConcurrentDataset &D, const string &filename);
void write_dataset_to_file(const vector<tuple<Predicate, optional<Entity>, vector<Interval> > > &D,const string &filename);

bool dataset_same(const Dataset &D1, const Dataset &D2);
Dataset dataset_difference(Dataset &D1, Dataset &D2);
Dataset dataset_difference(ConcurrentDataset &D1, Dataset &D2);
Dataset dataset_difference(Dataset &D1, ConcurrentDataset &D2);
#endif //METEOR_CPP_OPERATE_DATASET_H