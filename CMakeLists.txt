cmake_minimum_required(VERSION 3.22)
project(MeTeoR++)

# vcpkg provides Boost and TBB via config packages.
find_package(Boost CONFIG REQUIRED)
find_package(TBB CONFIG REQUIRED)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

# 设置默认构建类型
if (NOT CMAKE_BUILD_TYPE)
    set(CMAKE_BUILD_TYPE Release)
endif ()

# 设置编译优化标志（区分 MSVC / GCC/Clang）
if (MSVC)
    # /Od: no optimization, /Zi: debug info
    set(CMAKE_CXX_FLAGS_DEBUG "/Od /Zi")
    # /O2: full optimization, /DNDEBUG: disable asserts
    set(CMAKE_CXX_FLAGS_RELEASE "/O2 /DNDEBUG")
    add_compile_options(/wd4819)
else ()
    set(CMAKE_CXX_FLAGS_RELEASE "-O3 -DNDEBUG -march=native")
    set(CMAKE_CXX_FLAGS_DEBUG "-O0 -g")
endif ()

add_executable(MeTeoR++ main.cpp
        classes/TimePoint.h
        classes/Interval.cpp
        classes/Interval.h
        classes/Atom.h
        classes/Predicate.h
        classes/Entity.h
        classes/Term.h
        classes/Rule.h
        classes/Literal.h
        canonical/CommonFragment.h
        canonical/calculate_w.h
        canonical/calculate_w.cpp
        canonical/CanonicalRepresentation.cpp
        canonical/CanonicalRepresentation.h
        materialization/coalesce.h
        materialization/coalesce.cpp
        type.h
        materialization/build_index.h
        utils/ruler_interval.h
        canonical/utils.h
        canonical/utils.cpp
        materialization/t_operator.h
        materialization/naive_join.h
        materialization/apply.h
        materialization/join_util.h
        materialization/ground.h
        utils/loader.h
        utils/parser.h
        utils/parser.cpp
        utils/operate_dataset.cpp
        utils/operate_dataset.h
        materialization/seminaive_join.h
        classes/ConcurrentHashmap.h
        canonical/ConcurrentCanonicalRepresentation.h
        canonical/ConcurrentCanonicalRepresentation.cpp
        utils/thread_config.h
        classes/Factset.h
        utils/concurrent_copier.h
)

target_link_libraries(MeTeoR++ PRIVATE Boost::boost TBB::tbb)
