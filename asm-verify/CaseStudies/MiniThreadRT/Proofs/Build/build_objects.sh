#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile `Implementation/mt/mt.c` and the 10 concurrent C
# translation units (`Implementation/c/<prog>.c`) into relocatable archives under
# gitignored `Proofs/Build/build/` (`libmt.a`, `lib<prog>.a`) using the exact
# Zig 0.17.1 flags from `Implementation/build.sh`, and verify that linking them
# reproduces the frozen `Implementation/bin/<prog>_c.elf` binaries bit-for-bit.
#
# Usage:
#   CaseStudies/MiniThreadRT/Proofs/Build/build_objects.sh [mt | <prog> | --all]

set -euo pipefail
export LC_ALL=C

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IMPL_DIR="$(cd "$SCRIPT_DIR/../../Implementation" && pwd)"
BUILD_DIR="$SCRIPT_DIR/build"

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

ALL_PROGS=(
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

TARGET="${1:---all}"

stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
mkdir -p "$BUILD_DIR" "$stage/obj" "$stage/bin"

build_mt() {
  "$ZIG_BIN" cc "${CFLAGS[@]}" -c "$IMPL_DIR/mt/mt.c" -o "$stage/obj/mt.o"
  "$ZIG_BIN" ar rcsD "$stage/libmt.a" "$stage/obj/mt.o"
  mv -f "$stage/libmt.a" "$BUILD_DIR/libmt.a"
}

build_prog() {
  local name="$1"
  "$ZIG_BIN" cc "${CFLAGS[@]}" -c "$IMPL_DIR/c/${name}.c" -o "$stage/obj/${name}.o"
  "$ZIG_BIN" ar rcsD "$stage/lib${name}.a" "$stage/obj/${name}.o"
  mv -f "$stage/lib${name}.a" "$BUILD_DIR/lib${name}.a"

  # Verify linking the compiled objects reproduces the frozen ELF bit-for-bit.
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

  if ! cmp -s "$IMPL_DIR/bin/${name}_c.elf" "$stage/bin/${name}_c.elf"; then
    echo "error: linked ${name}_c.elf differs from frozen Implementation/bin/${name}_c.elf" >&2
    exit 1
  fi
}

case "$TARGET" in
  --all)
    build_mt
    for name in "${ALL_PROGS[@]}"; do
      build_prog "$name"
    done
    if [[ -f "$IMPL_DIR/SHA256SUMS" ]]; then
      (cd "$stage/bin" && sha256sum -c "$IMPL_DIR/SHA256SUMS" >/dev/null)
    fi
    ;;
  mt)
    build_mt
    ;;
  *)
    valid=0
    for name in "${ALL_PROGS[@]}"; do
      if [[ "$name" == "$TARGET" ]]; then
        valid=1
        break
      fi
    done
    if [[ "$valid" != 1 ]]; then
      echo "Usage: $0 [mt | <prog> | --all]" >&2
      exit 2
    fi
    "$ZIG_BIN" cc "${CFLAGS[@]}" -c "$IMPL_DIR/mt/mt.c" -o "$stage/obj/mt.o"
    build_prog "$TARGET"
    ;;
esac
