//
// Created by Alex on 2026/3/20.
//

#ifndef METEOR_CPP_CONCURRENT_COPIER_H
#define METEOR_CPP_CONCURRENT_COPIER_H
#include <oneapi/tbb/concurrent_vector.h>
#include <vector>

template<typename T>
std::vector<T> convert_to_vector(const tbb::concurrent_vector<T>& src)
{
    std::vector<T> dst;

    for (size_t i = 0; i < src.size(); ++i) {
        try {
            dst.push_back(src[i]);
        } catch (...) {
            break;
        }
    }

    return dst;
}

template<typename T>
tbb::concurrent_vector<T> copy_concurrent_vector(const tbb::concurrent_vector<T>& src)
{
    tbb::concurrent_vector<T> dst;

    for (size_t i = 0; i < src.size(); ++i) {
        try {
            dst.push_back(src[i]);
        } catch (...) {
            break;
        }
    }

    return dst;
}



#endif //METEOR_CPP_CONCURRENT_COPIER_H