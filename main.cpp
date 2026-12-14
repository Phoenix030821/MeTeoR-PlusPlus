#include <iostream>
#include <chrono>
#include <memory>
#include <thread>
#include <functional>
#include <fstream>
#include <filesystem>
#include <optional>
#include <stdexcept>
#include <string_view>

#include "canonical/CanonicalRepresentation.h"
#include "canonical/utils.h"
#include "classes/Interval.h"
#include "utils/loader.h"
#include "type.h"
#include "utils/operate_dataset.h"
#include "utils/thread_config.h"
#include <tbb/global_control.h>
using namespace std;

namespace
{
struct BenchmarkInput
{
    filesystem::path data;
    filesystem::path program;
};

BenchmarkInput select_benchmark(string_view name, optional<string_view> scale)
{
    if (name == "crjh" || name == "weather")
    {
        if (scale)
        {
            throw invalid_argument(string(name) + " takes no scale argument.");
        }
        if (name == "crjh")
        {
            return {"data/CRJH/CRJH_facts.txt", "programs/CRJH.txt"};
        }
        return {"data/weather/weather_dataset.txt", "programs/weather.txt"};
    }

    if (name != "lubm" && name != "itemporal")
    {
        throw invalid_argument("Unknown benchmark: " + string(name));
    }

    const bool is_lubm = name == "lubm";
    const string_view exponent = scale.value_or(is_lubm ? "6" : "5");
    const char min_scale = is_lubm ? '2' : '1';
    const char max_scale = is_lubm ? '6' : '5';
    if (exponent.size() != 1 || exponent.front() < min_scale || exponent.front() > max_scale)
    {
        throw invalid_argument(is_lubm ? "LUBM scale must be between 2 and 6."
                                       : "iTemporal scale must be between 1 and 5.");
    }

    const string size = "10^" + string(exponent);
    if (is_lubm)
    {
        return {"data/LUBM_data/lubm_" + size + ".txt", "programs/lubm.txt"};
    }
    return {"data/iTemporal_data/iTemporal_" + size, "programs/iTemporal.txt"};
}
}

class TeeBuf : public std::streambuf
{
public:
    TeeBuf(std::streambuf* left, std::streambuf* right) : left_(left), right_(right)
    {
    }

protected:
    int overflow(int ch) override
    {
        if (ch == traits_type::eof())
        {
            return traits_type::not_eof(ch);
        }
        const int left_result = left_->sputc(static_cast<char>(ch));
        const int right_result = right_->sputc(static_cast<char>(ch));
        return (left_result == traits_type::eof() || right_result == traits_type::eof())
                   ? traits_type::eof()
                   : ch;
    }

    int sync() override
    {
        const int left_result = left_->pubsync();
        const int right_result = right_->pubsync();
        return (left_result == 0 && right_result == 0) ? 0 : -1;
    }

private:
    std::streambuf* left_;
    std::streambuf* right_;
};

int main(int argc, char* argv[])
{
    namespace fs = std::filesystem;
    constexpr string_view usage = "Usage: MeTeoR++ [lubm [2-6] | itemporal [1-5] | crjh | weather]\n"
                                  "The default is lubm 6. The default iTemporal scale is 5.\n";
    const string_view benchmark = argc > 1 ? argv[1] : "lubm";
    if (argc == 2 && (benchmark == "--help" || benchmark == "-h"))
    {
        cout << usage;
        return 0;
    }
    if (argc > 3)
    {
        cerr << "Too many arguments.\n" << usage;
        return 2;
    }

    BenchmarkInput input;
    try
    {
        const auto scale = argc == 3 ? optional<string_view>(argv[2]) : nullopt;
        input = select_benchmark(benchmark, scale);
    }
    catch (const invalid_argument& error)
    {
        cerr << error.what() << '\n' << usage;
        return 2;
    }

    const fs::path project_dir = fs::is_directory("programs") ? "." : "..";
    const fs::path data_path = project_dir / input.data;
    const fs::path program_path = project_dir / input.program;
    if (!fs::is_regular_file(program_path))
    {
        cerr << "Rule program not found: " << program_path.string()
             << ". Run from the repository root or its build directory.\n";
        return 1;
    }
    const bool data_exists = benchmark == "itemporal" ? fs::is_directory(data_path)
                                                     : fs::is_regular_file(data_path);
    if (!data_exists)
    {
        cerr << "Dataset not found: " << data_path.string() << '\n';
        if (benchmark == "weather")
        {
            cerr << "Extract the split ZIP in data/weather_data/ as described in README.md.\n";
        }
        return 1;
    }
    const string data_file = data_path.string();
    const string program_file = program_path.string();

    const fs::path log_dir = project_dir / "log";
    fs::path log_file = log_dir / "experiment_output.log";
    if (fs::exists(log_file))
    {
        for (int i = 1;; ++i)
        {
            const auto candidate = log_dir / ("experiment_output" + std::to_string(i) + ".log");
            if (!fs::exists(candidate))
            {
                log_file = candidate;
                break;
            }
        }
    }
    std::ofstream log_stream(log_file, std::ios::out | std::ios::trunc);
    std::streambuf* cout_buf = std::cout.rdbuf();
    std::unique_ptr<TeeBuf> tee_buf;
    if (log_stream.is_open())
    {
        tee_buf = std::make_unique<TeeBuf>(cout_buf, log_stream.rdbuf());
        std::cout.rdbuf(tee_buf.get());
    }

    cout << "Dataset: " << input.data.generic_string() << '\n';
    vector<Rule> program = load_program(program_file);

    // cout << "Program loaded" << endl;

    const std::size_t thread_count = 16;
    meteor::set_configured_thread_count(thread_count);
    std::unique_ptr<tbb::global_control> tbb_thread_limit = std::make_unique<tbb::global_control>(
        tbb::global_control::max_allowed_parallelism,
        thread_count
    );


    using PeriodResult = tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval>>>,
                               optional<Value>, optional<Interval>, optional<unordered_map<string, vector<Interval>>>,
                               optional<Value>>;

    auto print_period_result = [](const string& mode, const PeriodResult& result)
    {
        const auto& [common, varrho_left, left_period, left_len, varrho_right, right_period, right_len] = result;

        cout << "Find-period mode: " << mode << endl;
        cout << "Common fragment: " << common.to_string() << endl;

        bool found_period = false;
        if (varrho_left.has_value())
        {
            found_period = true;
            cout << "Left period: " << varrho_left->to_string();
            if (left_len.has_value())
            {
                cout << ", len=" << *left_len;
            }
            cout << endl;
            if (left_period.has_value())
            {
                cout << "Left period atoms: " << left_period->size() << endl;
            }
        }

        if (varrho_right.has_value())
        {
            found_period = true;
            cout << "Right period: " << varrho_right->to_string();
            if (right_len.has_value())
            {
                cout << ", len=" << *right_len;
            }
            cout << endl;
            if (right_period.has_value())
            {
                cout << "Right period atoms: " << right_period->size() << endl;
            }
        }

        if (!found_period)
        {
            cout << "No left/right period found." << endl;
        }
    };

    auto run_timed_find_periods = [](const string& mode, auto&& find_fn)
    {
        auto start = std::chrono::high_resolution_clock::now();
        auto result = find_fn();
        auto end = std::chrono::high_resolution_clock::now();
        std::chrono::duration<double, std::milli> elapsed = end - start;
        cout << "find_periods time [" << mode << "]: " << elapsed.count() << " ms" << endl;
        return result;
    };

    // ------------------------------------------------------------------
    // Run all 8 inference/find-period methods sequentially for experiments
    // ------------------------------------------------------------------
    {
        using PeriodResult = tuple<Interval, optional<Interval>, optional<unordered_map<string, vector<Interval>>>,
                                   optional<Value>, optional<Interval>, optional<unordered_map<
                                       string, vector<Interval>>>, optional<Value>>;

        auto run_one_timed = [&](const string& name, const function<PeriodResult()>& fn)
        {
            cout << "\n===== Experiment: " << name << " =====" << endl;
            auto res = run_timed_find_periods(name, fn);
            print_period_result(name, res);
        };

        // // 0) origin_naive_find_periods : uses CanonicalRepresentation
        // {
        //     auto D = load_dataset(data_file);
        //     CanonicalRepresentation CR(D, program);
        //     CR.initialization();
        //     run_one_timed("origin_naive_find_periods", [&]()
        //     {
        //         return origin_naive_find_periods(CR);
        //     });
        // }

        // // 1) naive_find_periods : uses CanonicalRepresentation
        // {
        //     auto D = load_dataset(data_file);
        //     CanonicalRepresentation CR(D, program);
        //     CR.initialization();
        //     run_one_timed("naive_find_periods", [&]()
        //     {
        //         return naive_find_periods(CR);
        //     });
        // }

        // // 2) parallel_naive_find_periods : uses CanonicalRepresentation
        // {
        //     auto D = load_dataset(data_file);
        //     CanonicalRepresentation CR(D, program);
        //     CR.initialization();
        //     run_one_timed("parallel_naive_find_periods", [&]()
        //     {
        //         return parallel_naive_find_periods(CR);
        //     });
        // }


        // // 3) seminaive_find_periods : uses CanonicalRepresentation
        // {
        //     auto D = load_dataset(data_file);
        //     CanonicalRepresentation CR(D, program);
        //     CR.initialization();
        //     run_one_timed("seminaive_find_periods", [&]()
        //     {
        //         return seminaive_find_periods(CR);
        //     });
        // }


        // // 4) parallel_seminaive_find_periods : uses ConcurrentCanonicalRepresentation
        // {
        //     auto D = load_concurrent_dataset(data_file);
        //     ConcurrentCanonicalRepresentation CR(D, program);
        //     CR.initialization();
        //     run_one_timed("parallel_seminaive_find_periods", [&]()
        //     {
        //         return parallel_seminaive_find_periods(CR);
        //     });
        // }

        // 5) parallel_frame : uses ConcurrentCanonicalRepresentation
        {
            auto D = load_concurrent_dataset(data_file);
            ConcurrentCanonicalRepresentation CR(D, program);
            CR.initialization();
            run_one_timed("parallel_frame", [&]()
            {
                return parallel_seminaive_find_periods_test(CR);
            });
        }
    }

    if (tee_buf)
    {
        std::cout.rdbuf(cout_buf); // restore before log_stream closes
    }

    return 0;
}
