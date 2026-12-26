#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage the musl `mallocng` allocator objects from the Rust 1.98.1
# `x86_64-unknown-linux-musl` self-contained `libc.a` into `build/libmallocng_x86.a`, renaming
# the duplicate-named wrapper/implementation archive members (`free.lo`, `realloc.lo`) to
# distinct `.o` filenames.

set -eu
export LC_ALL=C

RUSTC_BIN="${RUSTC:-rustc}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"

if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
  SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
else
  SYSROOT="$("$RUSTC_BIN" --print sysroot)"
  HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
fi
RUST_LLVM_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin"
if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1 && [ -x "$RUST_LLVM_BIN/llvm-ar" ]; then
  LLVM_AR_BIN="$RUST_LLVM_BIN/llvm-ar"
fi

SELF_CONTAINED="${RUST_MUSL_X86_SELF_CONTAINED:-$SYSROOT/lib/rustlib/x86_64-unknown-linux-musl/lib/self-contained}"
LIBC_A="$SELF_CONTAINED/libc.a"
if [ ! -f "$LIBC_A" ]; then
  if "$RUSTC_BIN" +stable --version >/dev/null 2>&1; then
    case "$("$RUSTC_BIN" +stable --version)" in
      "rustc 1.98.1 "*)
        STABLE_SYSROOT="$("$RUSTC_BIN" +stable --print sysroot)"
        if [ -f "$STABLE_SYSROOT/lib/rustlib/x86_64-unknown-linux-musl/lib/self-contained/libc.a" ]; then
          LIBC_A="$STABLE_SYSROOT/lib/rustlib/x86_64-unknown-linux-musl/lib/self-contained/libc.a"
        fi
        ;;
    esac
  fi
fi
if [ ! -f "$LIBC_A" ]; then
  echo "error: missing $LIBC_A (install rustup target x86_64-unknown-linux-musl for 1.98.1)" >&2
  exit 1
fi

stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

mkdir -p "$stage_dir/work" "$stage_dir/objs"
(
  cd "$stage_dir/work"
  "$LLVM_AR_BIN" xN 1 "$LIBC_A" free.lo
  mv free.lo "$stage_dir/objs/mallocng_free_wrap.o"

  "$LLVM_AR_BIN" x "$LIBC_A" lite_malloc.lo
  mv lite_malloc.lo "$stage_dir/objs/mallocng_lite_malloc.o"

  "$LLVM_AR_BIN" x "$LIBC_A" donate.lo
  mv donate.lo "$stage_dir/objs/mallocng_donate.o"

  "$LLVM_AR_BIN" xN 2 "$LIBC_A" free.lo
  mv free.lo "$stage_dir/objs/mallocng_free.o"

  "$LLVM_AR_BIN" x "$LIBC_A" malloc.lo
  mv malloc.lo "$stage_dir/objs/mallocng_malloc.o"

  "$LLVM_AR_BIN" x "$LIBC_A" malloc_usable_size.lo
  mv malloc_usable_size.lo "$stage_dir/objs/mallocng_usable_size.o"

  "$LLVM_AR_BIN" xN 1 "$LIBC_A" realloc.lo
  mv realloc.lo "$stage_dir/objs/mallocng_realloc.o"

  "$LLVM_AR_BIN" xN 2 "$LIBC_A" realloc.lo
  mv realloc.lo "$stage_dir/objs/mallocng_realloc_wrap.o"

  "$LLVM_AR_BIN" x "$LIBC_A" replaced.lo
  mv replaced.lo "$stage_dir/objs/mallocng_replaced.o"

  "$LLVM_AR_BIN" x "$LIBC_A" calloc.lo
  mv calloc.lo "$stage_dir/objs/mallocng_calloc.o"

  "$LLVM_AR_BIN" x "$LIBC_A" aligned_alloc.lo
  mv aligned_alloc.lo "$stage_dir/objs/mallocng_aligned_alloc.o"

  "$LLVM_AR_BIN" x "$LIBC_A" posix_memalign.lo
  mv posix_memalign.lo "$stage_dir/objs/mallocng_posix_memalign.o"
)

mkdir -p build
rm -f "build/.libmallocng_x86.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libmallocng_x86.a.$$" \
  "$stage_dir/objs/mallocng_free_wrap.o" \
  "$stage_dir/objs/mallocng_lite_malloc.o" \
  "$stage_dir/objs/mallocng_donate.o" \
  "$stage_dir/objs/mallocng_free.o" \
  "$stage_dir/objs/mallocng_malloc.o" \
  "$stage_dir/objs/mallocng_usable_size.o" \
  "$stage_dir/objs/mallocng_realloc.o" \
  "$stage_dir/objs/mallocng_realloc_wrap.o" \
  "$stage_dir/objs/mallocng_replaced.o" \
  "$stage_dir/objs/mallocng_calloc.o" \
  "$stage_dir/objs/mallocng_aligned_alloc.o" \
  "$stage_dir/objs/mallocng_posix_memalign.o"
mv -f "build/.libmallocng_x86.a.$$" build/libmallocng_x86.a
