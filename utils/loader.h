//
// Created by Alex on 2026/1/13.
//

#ifndef METEOR_CPP_LOADER_H
#define METEOR_CPP_LOADER_H
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <sstream>

#include "parser.h"
#include "../type.h"
#include "../classes/Interval.h"
#include "../classes/Entity.h"
#include "../classes/Term.h"
#include "../classes/TimePoint.h"
using namespace std;

inline vector<string> split_csv_line(const string &line) {
    vector<string> result;
    string item;
    stringstream ss(line);
    while (getline(ss, item, ',')) {
        result.push_back(item);
    }
    return result;
}

inline Dataset load_dataset(const string &file_path) {
    Dataset D;
    namespace fs = filesystem;

    // ========== 情况 1：目录 ==========
    if (fs::is_directory(file_path)) {
        for (const auto &entry: fs::directory_iterator(file_path)) {
            string filename = entry.path().filename().string();

            // 解析 predicate
            string predicate;
            auto parts = split_csv_line(filename);
            if (count(filename.begin(), filename.end(), '_') == 2) {
                predicate = filename.substr(filename.find('_') + 1);
                predicate = predicate.substr(0, predicate.find('_'));
            } else {
                predicate = filename.substr(0, filename.find('.'));
            }

            ifstream file(entry.path());
            string line;
            getline(file, line); // 跳过表头

            while (getline(file, line)) {
                auto items = split_csv_line(line);

                const string& left = items[items.size() - 2];
                const string& right = items[items.size() - 1];

                Interval interval(
                    TimePoint(left),
                    TimePoint(right),
                    false,
                    false
                );

                Entity entity({});
                if (items.size() == 2) {
                    entity.items.push_back(Term("nan"));
                } else {
                    for (size_t i = 0; i < items.size() - 2; ++i) {
                        entity.items.push_back(Term(items[i]));
                    }
                }

                D[predicate][entity].push_back(interval);
            }
        }
        return D;
    }

    // ========== 情况 2：单个 csv 文件 ==========
    if (file_path.ends_with(".csv")) {
        ifstream file(file_path);
        string line;
        getline(file, line); // skip header

        while (getline(file, line)) {
            auto items = split_csv_line(line);
            string predicate = items[0];

            if (items.size() < 2) {
                continue; // 或记录错误后跳过
            }

            const auto &leftStr  = items[items.size() - 2];
            const auto &rightStr = items[items.size() - 1];

            if (leftStr.empty() || rightStr.empty()) {
                continue; // 末尾逗号/缺失字段时避免 TimePoint 构造失败
            }

            Interval interval(
                TimePoint(leftStr),
                TimePoint(rightStr),
                false,
                false
            );

            Entity entity({});
            if (items.size() == 2) {
                entity.items.push_back(Term("nan"));
            } else {
                for (size_t i = 1; i < items.size() - 2; ++i) {
                    entity.items.push_back(Term(items[i]));
                }
            }

            D[predicate][entity].push_back(interval);
        }
        return D;
    }

    // ========== 情况 3：普通文本 ==========
    ifstream file(file_path);
    string line;
    while (getline(file, line)) {
        line.erase(remove_if(line.begin(), line.end(), ::isspace), line.end());
        if (line.empty()) continue;

        try {
            Predicate predicate("");
            Entity entity({});
            Interval interval(Value(0), Value(0), true, true);
            parse_str_fact(line, predicate, entity, interval);
            D[predicate][entity].push_back(interval);
        } catch (...) {
            continue;
        }
    }

    return D;
}

inline ConcurrentDataset load_concurrent_dataset(const string &file_path) {
    ConcurrentDataset D;
    namespace fs = filesystem;

    // ========== 情况 1：目录 ==========
    if (fs::is_directory(file_path)) {
        for (const auto &entry: fs::directory_iterator(file_path)) {
            string filename = entry.path().filename().string();

            // 解析 predicate
            string predicate;
            auto parts = split_csv_line(filename);
            if (count(filename.begin(), filename.end(), '_') == 2) {
                predicate = filename.substr(filename.find('_') + 1);
                predicate = predicate.substr(0, predicate.find('_'));
            } else {
                predicate = filename.substr(0, filename.find('.'));
            }

            ifstream file(entry.path());
            string line;
            getline(file, line); // 跳过表头

            while (getline(file, line)) {
                auto items = split_csv_line(line);

                const string& left = items[items.size() - 2];
                const string& right = items[items.size() - 1];

                Interval interval(
                    TimePoint(left),
                    TimePoint(right),
                    false,
                    false
                );

                Entity entity({});
                if (items.size() == 2) {
                    entity.items.push_back(Term("nan"));
                } else {
                    for (size_t i = 0; i < items.size() - 2; ++i) {
                        entity.items.push_back(Term(items[i]));
                    }
                }

                D[predicate][entity].push_back(interval);
            }
        }
        return D;
    }

    // ========== 情况 2：单个 csv 文件 ==========
    if (file_path.ends_with(".csv")) {
        ifstream file(file_path);
        string line;
        getline(file, line); // skip header

        while (getline(file, line)) {
            auto items = split_csv_line(line);
            string predicate = items[0];

            if (items.size() < 2) {
                continue; // 或记录错误后跳过
            }

            const auto &leftStr  = items[items.size() - 2];
            const auto &rightStr = items[items.size() - 1];

            if (leftStr.empty() || rightStr.empty()) {
                continue; // 末尾逗号/缺失字段时避免 TimePoint 构造失败
            }

            Interval interval(
                TimePoint(leftStr),
                TimePoint(rightStr),
                false,
                false
            );

            Entity entity({});
            if (items.size() == 2) {
                entity.items.push_back(Term("nan"));
            } else {
                for (size_t i = 1; i < items.size() - 2; ++i) {
                    entity.items.push_back(Term(items[i]));
                }
            }

            D[predicate][entity].push_back(interval);
        }
        return D;
    }

    // ========== 情况 3：普通文本 ==========
    ifstream file(file_path);
    string line;
    while (getline(file, line)) {
        line.erase(remove_if(line.begin(), line.end(), ::isspace), line.end());
        if (line.empty()) continue;

        try {
            Predicate predicate("");
            Entity entity({});
            Interval interval(Value(0), Value(0), true, true);
            parse_str_fact(line, predicate, entity, interval);
            D[predicate][entity].push_back(interval);
        } catch (...) {
            continue;
        }
    }

    return D;
}

inline vector<Rule> load_program(const string &file_path) {
    vector<Rule> program;
    namespace fs = filesystem;

    auto normalize_rule_line = [](string line) -> string {
        // 对齐 Python 替换
        auto replace_all = [](string &s, const string &from, const string &to) {
            size_t pos = 0;
            while ((pos = s.find(from, pos)) != string::npos) {
                s.replace(pos, from.size(), to);
                pos += to.size();
            }
        };

        replace_all(line, "[-]", "Boxminus");
        replace_all(line, "<+>", "Diamondplus");
        replace_all(line, "<->", "Diamondminus");
        replace_all(line, "[+]", "Boxplus");

        // 去空白
        line.erase(remove_if(line.begin(), line.end(), ::isspace), line.end());
        // 去掉句点 '.'
        line.erase(remove(line.begin(), line.end(), '.'), line.end());
        return line;
    };

    auto load_from_stream = [&](istream &in) {
        string line;
        while (getline(in, line)) {
            line = normalize_rule_line(line);
            if (line.empty()) continue;
            program.push_back(parse_rule(line));
        }
    };

    if (fs::is_directory(file_path)) {
        for (const auto &entry: fs::directory_iterator(file_path)) {
            if (!entry.is_regular_file()) continue;
            ifstream file(entry.path());
            if (!file) continue;
            load_from_stream(file);
        }
        return program;
    }

    ifstream file(file_path);
    if (!file) {
        throw runtime_error("Cannot open file: " + file_path);
    }
    load_from_stream(file);
    return program;
}
#endif //METEOR_CPP_LOADER_H
