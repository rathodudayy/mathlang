cmake_minimum_required(VERSION 3.20)
project(mathlang VERSION 0.1.0 LANGUAGES C CXX)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

# Strict phase gating — Phase 0 ships specifications, ABI headers, and
# legacy red-team exploits only. Phase 1-4 targets unlock after sign-off.
option(MATHLANG_BUILD_PHASE1 "Build libmathv-c, mathv-c, mpb-disasm (Phase 1)" OFF)
option(MATHLANG_BUILD_PHASE2 "Build mathc, mathvm, C11 codegen (Phase 2-3)" OFF)

add_library(mathv_abi INTERFACE)
target_include_directories(mathv_abi INTERFACE "${CMAKE_CURRENT_SOURCE_DIR}/kernel/include")

if(MATHLANG_BUILD_PHASE1)
    message(FATAL_ERROR "Phase 1 is gated behind M0 sign-off and not yet implemented.")
endif()

if(MATHLANG_BUILD_PHASE2)
    message(FATAL_ERROR "Phase 2+ is gated behind M1 sign-off and not yet implemented.")
endif()
