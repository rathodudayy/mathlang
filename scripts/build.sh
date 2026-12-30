#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== [1/4] Building frozen libmathv-c (C11) ==="
mkdir -p kernel/mathv-c/build
gcc -std=c11 -O2 -Wall -Wextra -Werror -Ikernel/include -c kernel/mathv-c/mathv_c.c -o kernel/mathv-c/build/mathv_c.o
gcc -std=c11 -O2 -Wall -Wextra -Werror -Ikernel/include -c kernel/mathv-c/mathv_sha256.c -o kernel/mathv-c/build/mathv_sha256.o
ar rcs kernel/mathv-c/build/libmathv-c.a kernel/mathv-c/build/mathv_c.o kernel/mathv-c/build/mathv_sha256.o
gcc -std=c11 -O2 -Wall -Wextra -Werror -Ikernel/include kernel/mathv-c/mathv_cli.c kernel/mathv-c/build/libmathv-c.a -o kernel/mathv-c/build/mathv-c

echo "=== [2/4] Building mpb-disasm ==="
mkdir -p kernel/mpb-disasm/build
gcc -std=c11 -O2 -Wall -Wextra -Werror -Ikernel/include kernel/mpb-disasm/mpb_disasm.c kernel/mathv-c/build/libmathv-c.a -o kernel/mpb-disasm/build/mpb-disasm

echo "=== [3/4] Building frozen libmathv-rs (Rust) ==="
(cd kernel/mathv-rs && cargo build --release)

echo "=== [4/4] Building MathLang CLI (C++20 linked with libmathv-c.a) ==="
mkdir -p compiler/build
g++ -std=c++20 -O2 -Wall -Wextra -Werror \
  -Icompiler/include -Ikernel/include \
  compiler/src/main.cpp \
  compiler/src/lexer.cpp \
  compiler/src/parser.cpp \
  compiler/src/typecheck.cpp \
  compiler/src/export.cpp \
  compiler/src/vm/mathvm.cpp \
  compiler/src/codegen_c/codegen_c.cpp \
  compiler/src/store/spec_bin.cpp \
  compiler/src/store/store.cpp \
  compiler/src/elaborator/elaborator.cpp \
  compiler/src/import_mm.cpp \
  compiler/src/notebook.cpp \
  compiler/src/mathir/concept_map.cpp \
  compiler/src/mathir/lean_reader.cpp \
  compiler/src/mathir/mm_lifter.cpp \
  compiler/src/mathir/emitter.cpp \
  kernel/mathv-c/build/libmathv-c.a \
  -o compiler/build/math

echo "PASS: built compiler/build/math"
