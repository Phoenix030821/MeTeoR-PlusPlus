# MeTeoR++: Parallel Materialisation of DatalogMTL Programs

This repository accompanies [**MeTeoR++: Parallel Materialisation of DatalogMTL Programs**](https://arxiv.org/abs/2612.18357) (AAAI-27). It provides the MeTeoR++ C++ implementation, the benchmark datasets, and the corresponding DatalogMTL rule programs for experiments on LUBMₜ, iTemporal, the meteorological benchmark, and CRJH.

MeTeoR++ runs rule matching and period identification concurrently for bounded recursive DatalogMTL programs. We introduce CRJH, a benchmark derived from train timetables, to evaluate period identification on workloads with long recurrence cycles.

## Build and run

You need a C++20 compiler, CMake 3.22 or newer, Boost, and oneTBB. On macOS with Homebrew, install the dependencies with `brew install cmake boost tbb`.

From the repository root, run the following commands. If CMake cannot locate a dependency, set `CMAKE_PREFIX_PATH` to the relevant installation prefixes.

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --parallel
mkdir -p log
```

## Run a benchmark

Run these commands from the repository root.

| Benchmark | Command | Dataset and rules |
| --- | --- | --- |
| LUBMₜ | `./build/MeTeoR++ lubm 6` | [LUBMₜ data](data/LUBM_data) · [rules](programs/lubm.txt) |
| iTemporal | `./build/MeTeoR++ itemporal 5` | [iTemporal data](data/iTemporal_data) · [rules](programs/iTemporal.txt) |
| CRJH | `./build/MeTeoR++ crjh` | [ID-encoded CRJH facts](data/CRJH/CRJH_facts.txt) · [rules](programs/CRJH.txt) |
| Meteorological | `./build/MeTeoR++ weather` | [Split ZIP](data/weather_data) · [rules](programs/weather.txt) |

The optional scale argument is the exponent in 10ⁿ. Use 2–6 for LUBMₜ and 1–5 for iTemporal. Omitting the scale selects the largest one. Running `./build/MeTeoR++` with no arguments selects LUBMₜ at 10⁶.

Before the first Meteorological run, extract the bundled archive with `bsdtar`.

```sh
mkdir -p data/weather
cat data/weather_data/weather_dataset.z0[1-6] data/weather_data/weather_dataset.zip |
  bsdtar -xf - -C data/weather weather_dataset.txt
```

Every run uses 16 threads and prints the selected dataset, runtime in milliseconds, common fragment, and any periods found. When the `log/` directory exists, output is also written to `log/experiment_output.log` or the next numbered log file. Use `./build/MeTeoR++ --help` to list the supported arguments.
