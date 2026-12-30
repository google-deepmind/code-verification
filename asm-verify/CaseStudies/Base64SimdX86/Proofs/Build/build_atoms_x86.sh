#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Out-of-source x86-64 object archive builder for `CaseStudies/Base64SimdX86` (`elf2lean`).
# Compiles unmodified downloaded upstream `aklomp/base64` v0.6.0 with `zig 0.17.1`,
# verifies the linked static ELF matches `../../Implementation/libbase64_x86_64.elf`
# byte-for-byte (unless `RUST_OBJ2LEAN_PERTURB_BYTES` is active), and packs the objects
# into `build/x86_64/libbase64_x86.a`.

set -eu
export LC_ALL=C

SCRIPT_DIR="$(pwd)"
IMPL_DIR="$(cd "$SCRIPT_DIR/../../Implementation" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

ZIG_BIN="${ZIG:-}"
if [ -z "$ZIG_BIN" ]; then
  if [ -x "$HOME/.local/opt/zig-0.17.1/zig" ]; then
    ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
  else
    ZIG_BIN="zig"
  fi
fi

RUSTC_BIN="${RUSTC:-rustc}"
if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
  RUST_SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
  RUST_HOST="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
else
  RUST_SYSROOT="$("$RUSTC_BIN" --print sysroot)"
  RUST_HOST="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
fi
LLD_BIN="${LLD:-$RUST_SYSROOT/lib/rustlib/$RUST_HOST/bin/gcc-ld/ld.lld}"
if [ ! -x "$LLD_BIN" ]; then
  LLD_BIN="ld.lld"
fi

if [ -z "${BASE64_SRC:-}" ]; then
  BASE64_SRC_LINE="$("$REPO_ROOT/scripts/fetch-upstream-sources.sh" --print-env base64 | grep '^BASE64_SRC=')"
  BASE64_SRC="${BASE64_SRC_LINE#BASE64_SRC=}"
fi
if [ ! -f "$BASE64_SRC/include/libbase64.h" ]; then
  echo "error: missing upstream base64 sources at $BASE64_SRC" >&2
  exit 1
fi

OUT_DIR="$SCRIPT_DIR/build/x86_64"
mkdir -p "$OUT_DIR"

compile_obj() {
  src="$1"
  out="$2"
  shift 2
  "$ZIG_BIN" cc \
    -target x86_64-linux-musl \
    -O2 \
    -g0 \
    -fno-PIC \
    -fno-pie \
    -fno-stack-protector \
    -fno-asynchronous-unwind-tables \
    -fno-ident \
    -ffunction-sections \
    -fdata-sections \
    -ffile-prefix-map="$BASE64_SRC=base64-0.6.0" \
    -ffile-prefix-map="$IMPL_DIR=config" \
    -DBASE64_STATIC_DEFINE \
    -DBASE64_AVX2_USE_ASM=0 \
    -DBASE64_SSSE3_USE_ASM=0 \
    -I"$IMPL_DIR" \
    -I"$BASE64_SRC/include" \
    -I"$BASE64_SRC/lib" \
    "$@" -c "$src" -o "$out"
}

compile_obj "$BASE64_SRC/lib/lib.c"                "$OUT_DIR/lib.o"
compile_obj "$BASE64_SRC/lib/codec_choose.c"       "$OUT_DIR/codec_choose.o"
compile_obj "$BASE64_SRC/lib/tables/tables.c"      "$OUT_DIR/tables.o"
compile_obj "$BASE64_SRC/lib/arch/generic/codec.c" "$OUT_DIR/generic.o"
compile_obj "$BASE64_SRC/lib/arch/ssse3/codec.c"   "$OUT_DIR/ssse3.o"   -mssse3
compile_obj "$BASE64_SRC/lib/arch/avx2/codec.c"    "$OUT_DIR/avx2.o"    -mavx2
compile_obj "$BASE64_SRC/lib/arch/avx/codec.c"     "$OUT_DIR/avx.o"
compile_obj "$BASE64_SRC/lib/arch/avx512/codec.c"  "$OUT_DIR/avx512.o"
compile_obj "$BASE64_SRC/lib/arch/sse41/codec.c"   "$OUT_DIR/sse41.o"
compile_obj "$BASE64_SRC/lib/arch/sse42/codec.c"   "$OUT_DIR/sse42.o"
compile_obj "$BASE64_SRC/lib/arch/neon32/codec.c"  "$OUT_DIR/neon32.o"
compile_obj "$BASE64_SRC/lib/arch/neon64/codec.c"  "$OUT_DIR/neon64.o"

if [ "${RUST_OBJ2LEAN_PERTURB_BYTES:-0}" = "0" ] && [ -f "$IMPL_DIR/libbase64_x86_64.elf" ]; then
  STAGE_ELF="$(mktemp)"
  trap 'rm -f "$STAGE_ELF"' EXIT
  "$LLD_BIN" -static -nostdlib --build-id=none -z noexecstack -z separate-code \
    -e base64_encode \
    -u base64_encode -u base64_decode \
    -u base64_stream_encode_init -u base64_stream_encode -u base64_stream_encode_final \
    -u base64_stream_decode_init -u base64_stream_decode \
    -o "$STAGE_ELF" \
    "$OUT_DIR/lib.o" \
    "$OUT_DIR/codec_choose.o" \
    "$OUT_DIR/tables.o" \
    "$OUT_DIR/generic.o" \
    "$OUT_DIR/ssse3.o" \
    "$OUT_DIR/avx2.o" \
    "$OUT_DIR/avx.o" \
    "$OUT_DIR/avx512.o" \
    "$OUT_DIR/sse41.o" \
    "$OUT_DIR/sse42.o" \
    "$OUT_DIR/neon32.o" \
    "$OUT_DIR/neon64.o"
  if ! cmp -s "$STAGE_ELF" "$IMPL_DIR/libbase64_x86_64.elf"; then
    echo "error: out-of-source link differs from $IMPL_DIR/libbase64_x86_64.elf" >&2
    exit 1
  fi
fi

rm -f "$OUT_DIR/libbase64_x86.a"
"$ZIG_BIN" ar rcsD "$OUT_DIR/libbase64_x86.a" \
  "$OUT_DIR/lib.o" \
  "$OUT_DIR/codec_choose.o" \
  "$OUT_DIR/tables.o" \
  "$OUT_DIR/generic.o" \
  "$OUT_DIR/ssse3.o" \
  "$OUT_DIR/avx2.o" \
  "$OUT_DIR/avx.o" \
  "$OUT_DIR/avx512.o" \
  "$OUT_DIR/sse41.o" \
  "$OUT_DIR/sse42.o" \
  "$OUT_DIR/neon32.o" \
  "$OUT_DIR/neon64.o"
