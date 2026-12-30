#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile the core single-threaded `-fno-exceptions -fno-rtti` LLVM libc++
# runtime translation units (`string.cpp`, `stdexcept.cpp`, `exception.cpp`, `memory.cpp`,
# `new_helpers.cpp`) bundled in Zig 0.17.1 for baseline x86-64 static musl
# (`-target x86_64-linux-musl -mcpu=x86_64`) into `build/liblibcxx_x86_runtime.a`.

set -eu
export LC_ALL=C

if [ -n "${ZIG:-}" ]; then
  ZIG_BIN="$ZIG"
elif [ -x "$HOME/.local/opt/zig-0.17.1/zig" ]; then
  ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
else
  ZIG_BIN="zig"
fi

ZIG_LIB="$("$ZIG_BIN" env | sed -n 's/^[[:space:]]*\.lib_dir = "\(.*\)",$/\1/p')"
if [ -z "$ZIG_LIB" ] || [ ! -d "$ZIG_LIB/libcxx/src" ]; then
  echo "error: missing Zig bundled libc++ sources under $ZIG_LIB/libcxx/src" >&2
  exit 1
fi

# Inherit deterministic base codegen flags from `rust-obj2lean`'s `CXXFLAGS`, with an identical
# standalone fallback.
base_cxxflags="${CXXFLAGS:--target x86_64-linux-musl -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident -mcpu=x86_64 -std=c++20 -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors -fno-aligned-allocation -fno-sanitize=all -fomit-frame-pointer}"

mkdir -p build
stage_dir="$(TMPDIR="${TMPDIR:-$PWD/build}" mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

tus="string.cpp stdexcept.cpp exception.cpp memory.cpp new_helpers.cpp"

objs=""
for tu in $tus; do
  src="$ZIG_LIB/libcxx/src/$tu"
  if [ ! -f "$src" ]; then
    echo "error: missing libc++ translation unit $src" >&2
    exit 1
  fi
  obj="$stage_dir/${tu%.cpp}.o"
  # shellcheck disable=SC2086
  "$ZIG_BIN" c++ $base_cxxflags \
    -std=c++20 \
    -Wno-#warnings \
    -I"$ZIG_LIB/libcxx/src" \
    -D_LIBCPP_BUILDING_LIBRARY \
    -D_LIBCPP_HAS_NO_EXCEPTIONS \
    -D_LIBCPP_HAS_NO_THREADS \
    -D_LIBCPP_DISABLE_AVAILABILITY \
    -D_LIBCPP_DISABLE_VISIBILITY_ANNOTATIONS \
    -DNDEBUG \
    -ffile-prefix-map="$ZIG_LIB=/ziglib" \
    -c "$src" \
    -o "$obj"
  objs="$objs $obj"
done

rm -f "build/.liblibcxx_x86_runtime.a.$$"
# shellcheck disable=SC2086
"$ZIG_BIN" ar rcsD "build/.liblibcxx_x86_runtime.a.$$" $objs
mv -f "build/.liblibcxx_x86_runtime.a.$$" build/liblibcxx_x86_runtime.a
