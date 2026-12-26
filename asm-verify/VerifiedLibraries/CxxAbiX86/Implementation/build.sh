#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile the shared freestanding Itanium C++17 ABI runtime
# (`../../CxxAbi/Implementation/cxx_abi.cc`) for baseline x86-64 static musl
# (`-target x86_64-linux-musl -mcpu=x86_64`) using pinned Zig 0.17.1 `zig c++`
# into `build/cxx_abi_x86.o`.

set -eu
export LC_ALL=C

if [ -n "${ZIG:-}" ]; then
  ZIG_BIN="$ZIG"
elif [ -x "$HOME/.local/opt/zig-0.17.1/zig" ]; then
  ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
else
  ZIG_BIN="zig"
fi

SRC="../../CxxAbi/Implementation/cxx_abi.cc"
if [ ! -f "$SRC" ]; then
  echo "error: missing shared C++ ABI source at $SRC" >&2
  exit 1
fi

# Inherit deterministic C++ codegen flags from `rust-obj2lean`'s `CXXFLAGS`, with an identical
# standalone fallback.
base_cxxflags="${CXXFLAGS:--target x86_64-linux-musl -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident -mcpu=x86_64 -std=c++17 -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors -fno-aligned-allocation -ffreestanding -faligned-allocation -fno-sanitize=all -fomit-frame-pointer}"

mkdir -p build
rm -f "build/.cxx_abi_x86.o.$$"
# shellcheck disable=SC2086
"$ZIG_BIN" c++ $base_cxxflags \
  -c "$SRC" \
  -o "build/.cxx_abi_x86.o.$$"
mv -f "build/.cxx_abi_x86.o.$$" build/cxx_abi_x86.o
