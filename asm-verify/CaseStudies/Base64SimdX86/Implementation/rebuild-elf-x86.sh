#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically build (or verify byte-for-byte with --check) the static x86-64
# ELF64 library image `CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf`
# from unmodified downloaded upstream `aklomp/base64` v0.6.0 (`HAVE_AVX2=1`,
# `HAVE_SSSE3=1`, plain scalar fallback, runtime `CPUID`/`XGETBV` dispatch, zero libc).

set -euo pipefail
export LC_ALL=C

MODE="rebuild"
if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  cat <<'EOF'
Usage:
  CaseStudies/Base64SimdX86/Implementation/rebuild-elf-x86.sh [--check]

Deterministically compile and link (or verify byte-for-byte with --check)
CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf from downloaded
upstream aklomp/base64 v0.6.0.
EOF
  exit 0
elif [[ "${1:-}" == "--check" ]]; then
  MODE="check"
  shift
fi

if [[ $# -ne 0 ]]; then
  echo "rebuild-elf-x86.sh: unknown argument: $1" >&2
  exit 2
fi

ZIG_BIN="${ZIG:-}"
if [[ -z "$ZIG_BIN" ]]; then
  if [[ -x "$HOME/.local/opt/zig-0.17.1/zig" ]]; then
    ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
  else
    ZIG_BIN="zig"
  fi
fi
zig_ver="$("$ZIG_BIN" version)"
if [[ "$zig_ver" != "0.17.1" ]]; then
  echo "error: expected zig 0.17.1, got $zig_ver ($ZIG_BIN)" >&2
  exit 1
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
if [[ ! -x "$LLD_BIN" ]]; then
  LLD_BIN="ld.lld"
fi

IMPL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$IMPL_DIR/../../.." && pwd)"
OUT_ELF="$IMPL_DIR/libbase64_x86_64.elf"

# Download/verify upstream aklomp/base64 v0.6.0 into `third_party/base64-0.6.0/`
# (or parent root `../third_party/base64-0.6.0/` when exported inside a parent repo).
BASE64_SRC_LINE="$("$REPO_ROOT/scripts/fetch-upstream-sources.sh" --print-env base64 | grep '^BASE64_SRC=')"
BASE64_SRC="${BASE64_SRC_LINE#BASE64_SRC=}"
if [[ ! -f "$BASE64_SRC/include/libbase64.h" ]]; then
  echo "error: missing upstream base64 sources at $BASE64_SRC" >&2
  exit 1
fi

STAGE_DIR="$(mktemp -d)"
trap 'rm -rf "$STAGE_DIR"' EXIT

COMMON_CFLAGS=(
  -target x86_64-linux-musl
  -O2
  -g0
  -fno-PIC
  -fno-pie
  -fno-stack-protector
  -fno-asynchronous-unwind-tables
  -fno-ident
  -ffunction-sections
  -fdata-sections
  -ffile-prefix-map="$BASE64_SRC=base64-0.6.0"
  -ffile-prefix-map="$IMPL_DIR=config"
  -DBASE64_STATIC_DEFINE
  -DBASE64_AVX2_USE_ASM=0
  -DBASE64_SSSE3_USE_ASM=0
  -I"$IMPL_DIR"
  -I"$BASE64_SRC/include"
  -I"$BASE64_SRC/lib"
)

compile_obj() {
  local src="$1" out="$2"
  shift 2
  "$ZIG_BIN" cc "${COMMON_CFLAGS[@]}" "$@" -c "$src" -o "$out"
}

compile_obj "$BASE64_SRC/lib/lib.c"                    "$STAGE_DIR/lib.o"
compile_obj "$BASE64_SRC/lib/codec_choose.c"           "$STAGE_DIR/codec_choose.o"
compile_obj "$BASE64_SRC/lib/tables/tables.c"          "$STAGE_DIR/tables.o"
compile_obj "$BASE64_SRC/lib/arch/generic/codec.c"     "$STAGE_DIR/generic.o"
compile_obj "$BASE64_SRC/lib/arch/ssse3/codec.c"       "$STAGE_DIR/ssse3.o"   -mssse3
compile_obj "$BASE64_SRC/lib/arch/avx2/codec.c"        "$STAGE_DIR/avx2.o"    -mavx2
compile_obj "$BASE64_SRC/lib/arch/avx/codec.c"         "$STAGE_DIR/avx.o"
compile_obj "$BASE64_SRC/lib/arch/avx512/codec.c"      "$STAGE_DIR/avx512.o"
compile_obj "$BASE64_SRC/lib/arch/sse41/codec.c"       "$STAGE_DIR/sse41.o"
compile_obj "$BASE64_SRC/lib/arch/sse42/codec.c"       "$STAGE_DIR/sse42.o"
compile_obj "$BASE64_SRC/lib/arch/neon32/codec.c"      "$STAGE_DIR/neon32.o"
compile_obj "$BASE64_SRC/lib/arch/neon64/codec.c"      "$STAGE_DIR/neon64.o"

BUILT_ELF="$STAGE_DIR/libbase64_x86_64.elf"
"$LLD_BIN" -static -nostdlib --build-id=none -z noexecstack -z separate-code \
  -e base64_encode \
  -u base64_encode -u base64_decode \
  -u base64_stream_encode_init -u base64_stream_encode -u base64_stream_encode_final \
  -u base64_stream_decode_init -u base64_stream_decode \
  -o "$BUILT_ELF" \
  "$STAGE_DIR/lib.o" \
  "$STAGE_DIR/codec_choose.o" \
  "$STAGE_DIR/tables.o" \
  "$STAGE_DIR/generic.o" \
  "$STAGE_DIR/ssse3.o" \
  "$STAGE_DIR/avx2.o" \
  "$STAGE_DIR/avx.o" \
  "$STAGE_DIR/avx512.o" \
  "$STAGE_DIR/sse41.o" \
  "$STAGE_DIR/sse42.o" \
  "$STAGE_DIR/neon32.o" \
  "$STAGE_DIR/neon64.o"

if [[ "$MODE" == "check" ]]; then
  if [[ ! -f "$OUT_ELF" ]]; then
    echo "rebuild-elf-x86.sh --check: missing $OUT_ELF" >&2
    exit 1
  fi
  if ! cmp -s "$BUILT_ELF" "$OUT_ELF"; then
    echo "rebuild-elf-x86.sh --check: $OUT_ELF differs from fresh build:" >&2
    sha256sum "$OUT_ELF" "$BUILT_ELF" >&2
    exit 1
  fi
  echo "rebuild-elf-x86.sh --check: OK ($(sha256sum "$OUT_ELF" | awk '{print $1}'))"
else
  cp "$BUILT_ELF" "$OUT_ELF"
  chmod 0755 "$OUT_ELF"
  echo "rebuild-elf-x86.sh: wrote $OUT_ELF ($(wc -c < "$OUT_ELF") bytes, sha256 $(sha256sum "$OUT_ELF" | awk '{print $1}'))"
fi
