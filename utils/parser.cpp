//
// Created by Alex on 2026/1/13.
//
#include "parser.h"

#include <regex>
#include <sstream>
#include <algorithm>
#include <cctype>
#include <stdexcept>

namespace {
    // 修正：需要同时捕获 predicate 与括号内 entity 列表
    const std::regex ATOM_PATTERN(R"((.*)\((.*)\))");
    const std::regex FACT_WITH_ENTITY_PATTERN(R"((.*)\((.*)\)@(.*))");
    const std::regex FACT_WITHOUT_ENTITY_PATTERN(R"((.*)@(.*))");

    const std::regex INTERVAL_TWO_POINTS_PATTERN(
        R"(^([\(\[])(-?\d+\.?\d*|-inf),(-?\d+\.?\d*|\+?inf)([\)\]])$)"
    );
    const std::regex INTERVAL_ONE_POINT_PATTERN(
        R"(^([\(\[])(-?\d+\.?\d*|\+?inf)([\)\]])$)"
    );
    const std::regex OPERATOR_TWO_POINTS_PATTERN(
        R"((.*)([\(,\[])(-?\d+\.?\d*|-inf),(-?\d+\.?\d*|\+?inf)([\),\]]))"
    );
    const std::regex OPERATOR_ONE_POINT_PATTERN(
        R"((.*)([\(,\[])(-?\d+\.?\d*|-inf)([\),\]]))"
    );

    // ===== parse_literal 所需：二元（Since/Until/UNTIL）片段检测（在更长字符串中 search）=====
    const std::regex BINARY_OP_EMBEDDED_PATTERN(R"((Since[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Since[\[\(]-inf,-?\d+\.?\d*[\)\]]|Until[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Until[\[\(]-inf,-?\d+\.?\d*[\)\]]|UNTIL[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|UNTIL[\[\(]-inf,-?\d+\.?\d*[\)\]]|Since[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Since[\[\(]-?\d+\.?\d*[\)\]]|Until[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Until[\[\(]-?\d+\.?\d*[\)\]]|UNTIL[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|UNTIL[\[\(]-?\d+\.?\d*[\)\]]))");

    // ===== parse_literal 所需：一元时态算子片段（同样在更长串中 search）=====
    const std::regex UNARY_OP_EMBEDDED_PATTERN(R"((Boxminus[\[\(]-?\d+\.?\d*[\)\]]|Boxplus[\[\(]-?\d+\.?\d*[\)\]]|Diamondminus[\[\(]-?\d+\.?\d*[\)\]]|Diamondplus[\[\(]-?\d+\.?\d*[\)\]]|SOMETIME[\[\(]-?\d+\.?\d*[\)\]]|ALWAYS[\[\(]-?\d+\.?\d*[\)\]]|Boxminus[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Boxplus[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Diamondminus[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Diamondplus[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|SOMETIME[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|ALWAYS[\[\(]-?\d+\.?\d*,-?\d+\.?\d*[\)\]]|Boxminus[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Boxplus[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Diamondminus[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Diamondplus[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|SOMETIME[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|ALWAYS[\[\(]-?\d+\.?\d*,\+?inf[\)\]]|Boxminus[\[\(]-inf,-?\d+\.?\d*[\)\]]|Boxplus[\[\(]-inf,-?\d+\.?\d*[\)\]]|Diamondminus[\[\(]-inf,-?\d+\.?\d*[\)\]]|Diamondplus[\[\(]-inf,-?\d+\.?\d*[\)\]]|SOMETIME[\[\(]-inf,-?\d+\.?\d*[\)\]]|ALWAYS[\[\(]-inf,-?\d+\.?\d*[\)\]]))");

    inline std::string trim_copy(std::string s) {
        auto notSpace = [](unsigned char c) { return !std::isspace(c); };
        s.erase(s.begin(), find_if(s.begin(), s.end(), notSpace));
        s.erase(find_if(s.rbegin(), s.rend(), notSpace).base(), s.end());
        return s;
    }

    std::vector<std::string> split_by_comma(const std::string &s) {
        std::vector<std::string> out;
        std::string token;
        std::stringstream ss(s);
        while (std::getline(ss, token, ',')) out.push_back(trim_copy(token));
        return out;
    }

    Interval parse_span_to_interval_or_throw(const std::string &line, const std::string &span_raw) {
        const std::string span = trim_copy(span_raw);
        std::smatch m;

        // two points
        if (std::regex_match(span, m, INTERVAL_TWO_POINTS_PATTERN)) {
            const bool left_open = (m[1].str() == "(");
            const bool right_open = (m[4].str() == ")");


            const TimePoint left_value=m[2].str()=="-inf"?TimePoint::neg_inf():Value(m[2].str());
            const TimePoint right_value=m[3].str()=="+inf"?TimePoint::pos_inf():Value(m[3].str());

            if (!Interval::is_valid_interval(left_value, right_value, left_open, right_open)) {
                throw std::runtime_error(line + " contain an invalid interval!");
            }
            return Interval(left_value, right_value, left_open, right_open);
        }

        // one point as a single number (Python: Decimal(span))
        try {
            const Value v(span);
            return Interval(v, v, false, false);
        } catch (...) {
            // fallthrough
        }

        // one point with bracket/paren
        if (std::regex_match(span, m, INTERVAL_ONE_POINT_PATTERN)) {
            const bool left_open = (m[1].str() == "(");
            const bool right_open = (m[3].str() == ")");

            const Value v(m[2].str());
            if (!Interval::is_valid_interval(v, v, left_open, right_open)) {
                throw std::runtime_error(line + " contain an invalid interval!");
            }
            return Interval(v, v, left_open, right_open);
        }

        // 对齐 Python 的两处报错文案（带/不带实体略有差异）；这里用更通用的版本
        throw std::runtime_error("The interval(" + span + ") can not be parsed correctly!");
    }
} // namespace

Rule parse_rule(string line) {
    // 去除所有空白字符（包括空格、制表、换行等）
    line.erase(remove_if(line.begin(), line.end(), [](unsigned char c) { return isspace(c); }), line.end());

    // 拆分 head 和 body
    auto pos = line.find(":-");
    if (pos == string::npos) {
        throw runtime_error(line + " has an incorrect syntax!");
    }
    string head = line.substr(0, pos);
    string body = line.substr(pos + 2);

    // 处理可能的负体（|| 分隔）
    string neg_body_str;
    auto pos2 = body.find("||");
    if (pos2 != string::npos) {
        neg_body_str = body.substr(pos2 + 2);
        body = body.substr(0, pos2);
    }

    // 解析 head_atom
    shared_ptr<Literal> head_atom;
    try {
        head_atom = parse_literal(head);
    } catch (...) {
        throw runtime_error(head + " has an incorrect syntax!");
    }

    // 解析正体 literals
    vector<shared_ptr<Literal> > literals;
    for (const auto &literal_str: parse_body(body)) {
        try {
            auto literal = parse_literal(literal_str);
            literals.push_back(literal);
        } catch (...) {
            throw runtime_error(literal_str + " has an incorrect syntax!");
        }
    }

    // 解析负体 literals（如有）
    vector<shared_ptr<Literal> > negative_literals;
    if (!neg_body_str.empty()) {
        for (const auto &literal_str: parse_body(neg_body_str)) {
            try {
                auto literal = parse_literal(literal_str);
                negative_literals.push_back(literal);
            } catch (...) {
                throw runtime_error(literal_str + " has an incorrect syntax!");
            }
        }
    }

    // 将 BinaryLiteral 放前面，剩余按实体长度降序排序
    vector<shared_ptr<Literal> > ordered_literals;
    vector<shared_ptr<Literal> > others;
    for (const auto &lit: literals) {
        if (lit->type == BINARY) ordered_literals.push_back(lit);
        else others.push_back(lit);
    }
    sort(others.begin(), others.end(), [](shared_ptr<Literal> &a, shared_ptr<Literal> &b) {
        // 假设 get_entity() 返回支持 size() 的容器或 string
        return dynamic_cast<SingleLiteral *>(a.get())->getEntity()->size() >
               dynamic_cast<SingleLiteral *>(b.get())->getEntity()->size();
    });
    ordered_literals.insert(ordered_literals.end(), others.begin(), others.end());

    // 构造 Rule 并返回单元素 vector
    Rule rule(*dynamic_cast<SingleLiteral *>(head_atom.get()), ordered_literals, negative_literals);
    return rule;
}

void parse_str_fact(string line, Predicate &predicate, Entity &entity, Interval &interval) {
    std::smatch m;

    // 1) FACT_WITH_ENTITY_PATTERN: "(.*)\((.*)\)@(.*)"
    if (std::regex_search(line, m, FACT_WITH_ENTITY_PATTERN)) {
        predicate = Predicate(trim_copy(m[1].str()));

        entity.items.clear();
        for (const auto &item: split_by_comma(m[2].str())) {
            entity.items.push_back(Term(item));
        }

        interval = parse_span_to_interval_or_throw(line, m[3].str());
        return;
    }

    // 2) FACT_WITHOUT_ENTITY_PATTERN: "(.*)@(.*)"
    if (std::regex_search(line, m, FACT_WITHOUT_ENTITY_PATTERN)) {
        predicate = Predicate(trim_copy(m[1].str()));

        entity.items.clear();
        entity.items.push_back(Term("nan"));

        interval = parse_span_to_interval_or_throw(line, m[2].str());
        return;
    }

    throw std::runtime_error(line + " is an invalid fact!");
}

Atom parse_atom(string atom_str) {
    std::smatch m;

    if (std::regex_search(atom_str, m, ATOM_PATTERN)) {
        const std::string head_predicate = trim_copy(m[1].str());
        const std::string args = m[2].str();

        Entity ent({});
        ent.items.clear();

        for (const auto &raw: split_by_comma(args)) {
            const std::string item = trim_copy(raw);
            if (item.empty()) continue;

            const bool isVar = std::isupper(static_cast<unsigned char>(item[0])) != 0;
            ent.items.push_back(Term(item, isVar ? VARIABLE : CONSTANT));
        }

        return Atom(head_predicate, ent);
    }

    Entity ent({});
    ent.items.clear();
    ent.items.push_back(Term("nan"));
    return Atom(trim_copy(atom_str), ent);
}

vector<string> parse_body(const string &body) {
    vector<string> literals;
    bool left = false;
    string current_str;

    for (auto item: body) {
        if (item == '(' || item == '[') {
            left = true;
        }

        if (item != ',') {
            if (item == ')' || item == ']') {
                left = false;
            }
            current_str += item;
        } else {
            if (left) {
                current_str += item;
            } else {
                literals.push_back(current_str);
                current_str = "";
            }
        }
    }
    if (!current_str.empty()) {
        literals.push_back(current_str);
    }
    return literals;
}

Operator parse_operator(const string &operator_str) {
    std::smatch m;
    if (regex_search(operator_str, m, OPERATOR_TWO_POINTS_PATTERN)) {
        Value left_value = Value(m[3].str());
        Value right_value = Value(m[4].str());
        bool left_open = false, right_open = false;
        if (m[2].str() == "(") {
            left_open = true;
        }
        if (m[5].str() == ")") {
            right_open = true;
        }

        if (m[1].str() == "SOMETIME") {
            if (left_value >= 0) {
                return Operator(Diamondplus, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Diamondminus, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else if (m[1].str() == "ALWAYS") {
            if (left_value >= 0) {
                return Operator(Boxplus, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Boxminus, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else if (m[1].str() == "UNTIL") {
            if (left_value >= 0) {
                return Operator(Until, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Since, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else {
            return Operator(m[1].str(), Interval(left_value, right_value, left_open, right_open));
        }
    } else if (regex_search(operator_str, m, OPERATOR_ONE_POINT_PATTERN)) {
        Value left_value = Value(m[3].str());
        Value right_value = Value(m[3].str());
        bool left_open = false, right_open = false;
        if (m[2].str() == "(") {
            left_open = true;
        }
        if (m[4].str() == ")") {
            right_open = true;
        }

        if (m[1].str() == "SOMETIME") {
            if (left_value >= 0) {
                return Operator(Diamondplus, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Diamondminus, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else if (m[1].str() == "ALWAYS") {
            if (left_value >= 0) {
                return Operator(Boxplus, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Boxminus, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else if (m[1].str() == "UNTIL") {
            if (left_value >= 0) {
                return Operator(Until, Interval(left_value, right_value, left_open, right_open));
            } else {
                return Operator(Since, Interval(-right_value, -left_value, right_open, left_open));
            }
        } else {
            return Operator(m[1].str(), Interval(left_value, right_value, left_open, right_open));
        }
    } else {
        throw std::runtime_error("The interval can not be parsed correctly!");
    }
}

shared_ptr<Literal> parse_literal(string literal) {
    literal = trim_copy(literal);

    // 1) 二元：Since/Until/UNTIL（等价 Python: re.findall(...) 然后取 result[0]）
    {
        std::smatch m;
        if (std::regex_search(literal, m, BINARY_OP_EMBEDDED_PATTERN)) {
            const std::string op_str = m[1].str();
            const std::size_t begin_index = static_cast<std::size_t>(m.position(1));
            const std::size_t len = op_str.size();

            const std::string left_str = literal.substr(0, begin_index);
            const std::string right_str = literal.substr(begin_index + len);

            auto left_lit = parse_literal(left_str);
            auto right_lit = parse_literal(right_str);

            Operator op = parse_operator(op_str);
            return std::make_shared<BinaryLiteral>(*dynamic_cast<SingleLiteral *>(left_lit.get()),
                                                   *dynamic_cast<SingleLiteral *>(right_lit.get()), op);
        }
    }

    // 2) 一元：提取所有前缀 temporal operators（等价 Python: findall 得到列表并 join 后切 atom）
    std::vector<Operator> operators;
    {
        std::string rest = literal;

        while (true) {
            std::smatch m;
            if (!std::regex_search(rest, m, UNARY_OP_EMBEDDED_PATTERN)) break;

            // Python 的行为隐含“operator 串都在最前面”：atom_str = literal[len("".join(result)):]
            // 因此这里要求匹配必须从 rest[0] 开始，否则停止抽取。
            if (static_cast<std::size_t>(m.position(1)) != 0) break;

            const std::string op_str = m[1].str();
            operators.push_back(parse_operator(op_str));

            rest.erase(0, op_str.size());
            rest = trim_copy(rest);
        }

        Atom atom = parse_atom(rest);
        return std::make_shared<SingleLiteral>(atom, operators);
    }
}
