#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically stage the self-contained 128-bit integer compiler-rt intrinsics
# (`__udivti3`, `__umodti3`, `__udivmodti4`, `__muloti4`, `__multi3`) from the Rust 1.98.1
# `x86_64-unknown-linux-musl` `libcompiler_builtins-*.rlib` into
# `build/libcompiler_builtins_x86.a`. (Unlike AArch64, x86-64 emits inline `lock` atomics and
# has no outline-atomic or CPU-feature constructor objects in `libcompiler_builtins`.)

set -eu
export LC_ALL=C

RUSTC_BIN="${RUSTC:-rustc}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"
LLVM_NM_BIN="${LLVM_NM:-llvm-nm}"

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
if ! command -v "$LLVM_NM_BIN" >/dev/null 2>&1; then
  if [ -x "$HOME/.local/opt/llvm-22.1.8/bin/llvm-nm" ]; then
    LLVM_NM_BIN="$HOME/.local/opt/llvm-22.1.8/bin/llvm-nm"
  elif [ -x "$RUST_LLVM_BIN/llvm-nm" ]; then
    LLVM_NM_BIN="$RUST_LLVM_BIN/llvm-nm"
  fi
fi

LIBDIR="${RUST_MUSL_X86_LIBDIR:-$SYSROOT/lib/rustlib/x86_64-unknown-linux-musl/lib}"
CB_RLIB=""
for f in "$LIBDIR"/libcompiler_builtins-*.rlib; do
  if [ -f "$f" ]; then
    CB_RLIB="$f"
    break
  fi
done

if [ -z "$CB_RLIB" ]; then
  echo "error: missing libcompiler_builtins-*.rlib under $LIBDIR (install rustup target x86_64-unknown-linux-musl for 1.98.1)" >&2
  exit 1
fi

mkdir -p build
stage_dir="$(TMPDIR="${TMPDIR:-$PWD/build}" mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

mkdir -p "$stage_dir/work" "$stage_dir/objs"
"$LLVM_NM_BIN" --defined-only -g "$CB_RLIB" > "$stage_dir/nm.txt" 2>/dev/null || true

extract_symbol() {
  sym="$1"
  out_name="$2"
  match="$(awk -v sym="$sym" '
    /:$/ { obj = substr($0, 1, length($0) - 1); next }
    NF >= 3 && ($2 == "T" || $2 == "W") && $3 == sym { print obj; exit }
  ' "$stage_dir/nm.txt")"
  if [ -z "$match" ]; then
    echo "error: member defining $sym not found in $CB_RLIB" >&2
    exit 1
  fi
  (
    cd "$stage_dir/work"
    "$LLVM_AR_BIN" x "$CB_RLIB" "$match"
    mv "$match" "$stage_dir/objs/$out_name"
  )
}

extract_symbol "__udivti3" "cb_udivti3.o"
extract_symbol "__umodti3" "cb_umodti3.o"
extract_symbol "__udivmodti4" "cb_udivmodti4.o"
extract_symbol "__muloti4" "cb_muloti4.o"
extract_symbol "__multi3" "cb_multi3.o"

mkdir -p build
rm -f "build/.libcompiler_builtins_x86.a.$$"
"$LLVM_AR_BIN" rcsD "build/.libcompiler_builtins_x86.a.$$" \
  "$stage_dir/objs/cb_udivti3.o" \
  "$stage_dir/objs/cb_umodti3.o" \
  "$stage_dir/objs/cb_udivmodti4.o" \
  "$stage_dir/objs/cb_muloti4.o" \
  "$stage_dir/objs/cb_multi3.o"
mv -f "build/.libcompiler_builtins_x86.a.$$" build/libcompiler_builtins_x86.a
