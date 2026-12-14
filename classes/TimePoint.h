//
// Created by Alex on 2025/12/19.
//

#ifndef METEOR_CPP_TIEMPOINT_H
#define METEOR_CPP_TIEMPOINT_H

#pragma once
#include <boost/multiprecision/cpp_dec_float.hpp>
#include <stdexcept>
#include <string>
#include "../type.h"


class TimePoint {
public:

    enum class Kind {
        Finite,
        PosInf,
        NegInf
    };

private:
    Kind kind;
    Value value;   // 仅在 Finite 时有效

public:
    /* ---------- 构造 ---------- */

    TimePoint() : kind(Kind::Finite), value(0) {}

    TimePoint(const Value& v) : kind(Kind::Finite), value(v) {}

    TimePoint(const int& v) : kind(Kind::Finite), value(v) {}

    TimePoint(const double& v) : kind(Kind::Finite), value(v) {}

    TimePoint(const std::string& s) : kind(Kind::Finite), value(s) {}

    static TimePoint pos_inf() {
        TimePoint r;
        r.kind = Kind::PosInf;
        return r;
    }

    static TimePoint neg_inf() {
        TimePoint r;
        r.kind = Kind::NegInf;
        return r;
    }

    static TimePoint abs(TimePoint a) {
        if (a.is_finite()) {
            return TimePoint(a.get_value() >= 0 ? a.get_value() : -a.get_value());
        }
        if (a.is_pos_inf()) {
            return a;
        }
        return TimePoint::pos_inf();
    }

    Value get_value() const {return value;}

    bool is_finite() const { return kind == Kind::Finite; }
    bool is_pos_inf() const { return kind == Kind::PosInf; }
    bool is_neg_inf() const { return kind == Kind::NegInf; }
    bool is_infinite() const { return kind != Kind::Finite; }

    /* ---------- 算术 ---------- */

    friend TimePoint operator+(const TimePoint& a, const TimePoint& b) {
        if (a.is_finite() && b.is_finite())
            return TimePoint(a.value + b.value);

        if (a.kind == b.kind)
            return a;

        if (a.is_infinite() && b.is_infinite())
            throw std::logic_error("∞ + (-∞) is undefined");

        return a.is_infinite() ? a : b;
    }

    friend TimePoint operator-(const TimePoint& a, const TimePoint& b) {
        if (a.is_finite() && b.is_finite())
            return TimePoint(a.value - b.value);

        if (a.is_infinite() && b.is_infinite()) {
            if (a.kind == b.kind)
                throw std::logic_error("∞ - ∞ is undefined");
            return a.kind == Kind::PosInf ? TimePoint::pos_inf()
                                           : TimePoint::neg_inf();
        }

        if (a.is_infinite())
            return a;

        return b.kind == Kind::PosInf ? TimePoint::neg_inf()
                                       : TimePoint::pos_inf();
    }

    friend TimePoint operator-(const TimePoint& a) {
        if (a.is_finite())
            return TimePoint(-a.value);

        return a.is_pos_inf() ? TimePoint::neg_inf() : TimePoint::pos_inf();
    }

    friend TimePoint operator*(const TimePoint& a, const TimePoint& b) {
        if (a.is_finite() && b.is_finite())
            return TimePoint(a.value * b.value);

        if ((a.is_finite() && a.value == 0) ||
            (b.is_finite() && b.value == 0))
            throw std::logic_error("0 * ∞ is undefined");

        bool positive =
            (a.kind != Kind::NegInf && (a.is_finite() && a.value >= 0)) ==
            (b.kind != Kind::NegInf && (b.is_finite() && b.value >= 0));

        return positive ? TimePoint::pos_inf() : TimePoint::neg_inf();
    }

    friend TimePoint operator/(const TimePoint& a, const TimePoint& b) {
        if (b.is_finite() && b.value == 0) {
            if (a.is_finite() && a.value == 0)
                throw std::logic_error("0 / 0 is undefined");
            return a.value >= 0 ? TimePoint::pos_inf() : TimePoint::neg_inf();
        }

        if (a.is_finite() && b.is_finite())
            return TimePoint(a.value / b.value);

        if (a.is_infinite() && b.is_infinite())
            throw std::logic_error("∞ / ∞ is undefined");

        if (a.is_infinite())
            return a;

        return TimePoint(0);
    }

    /* ---------- 比较 ---------- */

    friend bool operator<(const TimePoint& a, const TimePoint& b) {
        if (a.kind != Kind::Finite || b.kind != Kind::Finite)
            if (a.is_pos_inf()&&b.is_pos_inf()||a.is_neg_inf()&&b.is_neg_inf())
                return false;
            else
                if (a.is_neg_inf()||b.is_pos_inf())
                    return true;
                else
                    return false;
        return a.value < b.value;
    }

    friend bool operator>(const TimePoint& a, const TimePoint& b) {
        if (a.kind != Kind::Finite || b.kind != Kind::Finite)
            if (a.is_pos_inf()&&b.is_pos_inf()||a.is_neg_inf()&&b.is_neg_inf())
                return false;
            else
                if (a.is_pos_inf()||b.is_neg_inf())
                    return true;
                else
                    return false;
        return a.value > b.value;
    }

    friend bool operator==(const TimePoint& a, const TimePoint& b) {
        if (a.kind != b.kind)
            return false;
        if (a.is_finite())
            return a.value == b.value;
        return true;
    }

    friend bool operator<=(const TimePoint& a, const TimePoint& b) {
        return (a < b) || (a == b);
    }

    friend bool operator>=(const TimePoint& a, const TimePoint& b) {
        return (b < a) || (a == b);
    }

    /* ---------- 输出 ---------- */

    friend std::ostream& operator<<(std::ostream& os, const TimePoint& r) {
        if (r.is_pos_inf()) return os << "+inf";
        if (r.is_neg_inf()) return os << "-inf";
        return os << r.value;
    }
};


#endif //METEOR_CPP_TIEMPOINT_H
