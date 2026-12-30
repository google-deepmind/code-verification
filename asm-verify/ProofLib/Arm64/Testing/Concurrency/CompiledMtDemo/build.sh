#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Build `mt_demo.elf` (static freestanding AArch64 ET_EXEC) and `build/libmt_demo.a`
# for `elf2lean` atom/placement extraction.

set -euo pipefail
export LC_ALL=C

dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$dir"

ZIG_BIN="${ZIG:-}"
if [[ -z "$ZIG_BIN" ]]; then
  if [[ -x "$HOME/.local/opt/zig-0.17.1/zig" ]]; then
    ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
  else
    ZIG_BIN="zig"
  fi
fi

CFLAGS=(
  -target aarch64-linux-musl
  -mcpu=generic+lse
  -Os
  -fomit-frame-pointer
  -g0
  -fno-pic
  -fno-pie
  -fno-stack-protector
  -fno-asynchronous-unwind-tables
  -fno-unwind-tables
  -fno-vectorize
  -fno-slp-vectorize
  -fno-jump-tables
  -fno-common
  -ffunction-sections
  -fdata-sections
  -fno-ident
  -Wall
  -Wextra
)

mkdir -p build
"$ZIG_BIN" cc "${CFLAGS[@]}" -c mt_demo.c -o build/mt_demo.o

rm -f build/libmt_demo.a
"$ZIG_BIN" ar rcsD build/libmt_demo.a build/mt_demo.o

"$ZIG_BIN" cc \
  -target aarch64-linux-musl \
  -static \
  -nostdlib \
  -no-pie \
  -Wl,--gc-sections \
  -Wl,--build-id=none \
  -Wl,-z,noexecstack \
  -Wl,-e,_start \
  build/mt_demo.o \
  -o mt_demo.elf
