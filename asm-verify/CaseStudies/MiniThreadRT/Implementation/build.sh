#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically build all 10 concurrent freestanding static Linux AArch64
# `ET_EXEC` C binaries in `CaseStudies/MiniThreadRT/Implementation/bin/` using
# Zig 0.17.1 (`-target aarch64-linux-musl -mcpu=generic+lse -Os -static -nostdlib -no-pie`).
#
# Usage:
#   CaseStudies/MiniThreadRT/Implementation/build.sh [--ensure] [--check]

set -euo pipefail
export LC_ALL=C

ensure=0
check=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --ensure)
      ensure=1
      shift
      ;;
    --check)
      check=1
      shift
      ;;
    *)
      echo "Usage: $0 [--ensure] [--check]" >&2
      exit 2
      ;;
  esac
done

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ "$ensure" == 1 && -f "$DIR/SHA256SUMS" ]]; then
  if (cd "$DIR/bin" 2>/dev/null && sha256sum -c "$DIR/SHA256SUMS" >/dev/null 2>&1); then
    exit 0
  fi
fi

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
  -fno-builtin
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
  -Werror
)

PROGS=(
  goroutine_pipe
  pipeline_reverse
  parallel_count
  fanout_crc32
  par_mergesort
  prodcons_queue
  mutex_kv
  lazy_once_crc
  barrier_stencil
  cas_treiber_stack
)

stage="$DIR/.build_stage"
rm -rf "$stage"
mkdir -p "$stage/obj" "$stage/bin" "$DIR/bin"
trap 'rm -rf "$stage"' EXIT

"$ZIG_BIN" cc "${CFLAGS[@]}" -c "$DIR/mt/mt.c" -o "$stage/obj/mt.o"

for name in "${PROGS[@]}"; do
  "$ZIG_BIN" cc "${CFLAGS[@]}" -c "$DIR/c/${name}.c" -o "$stage/obj/${name}.o"
  "$ZIG_BIN" cc \
    -target aarch64-linux-musl \
    -static \
    -nostdlib \
    -no-pie \
    -Wl,--gc-sections \
    -Wl,--build-id=none \
    -Wl,-z,noexecstack \
    -Wl,-e,_start \
    "$stage/obj/mt.o" \
    "$stage/obj/${name}.o" \
    -o "$stage/bin/${name}_c.elf"

  f="$stage/bin/${name}_c.elf"
  typ="$(readelf -h "$f" | awk '/Type:/ {print $2}')"
  mach="$(readelf -h "$f" | awk '/Machine:/ {print $2}')"
  if [[ "$typ" != "EXEC" || "$mach" != "AArch64" ]]; then
    echo "error: $f has Type=$typ Machine=$mach" >&2
    exit 1
  fi
done

if [[ "$check" == 1 ]]; then
  if [[ -f "$DIR/SHA256SUMS" ]]; then
    (cd "$stage/bin" && sha256sum -c "$DIR/SHA256SUMS")
  else
    for name in "${PROGS[@]}"; do
      cmp -s "$DIR/bin/${name}_c.elf" "$stage/bin/${name}_c.elf" || {
        echo "error: ${name}_c.elf differs from freshly built binary" >&2
        exit 1
      }
    done
  fi
  echo "OK: all 10 MiniThreadRT ELF binaries match pinned SHA256SUMS deterministically"
else
  for name in "${PROGS[@]}"; do
    cp "$stage/bin/${name}_c.elf" "$DIR/bin/${name}_c.elf"
  done
  if [[ -f "$DIR/SHA256SUMS" ]]; then
    (cd "$DIR/bin" && sha256sum -c "$DIR/SHA256SUMS")
  else
    (cd "$DIR/bin" && sha256sum *_c.elf)
  fi
fi
