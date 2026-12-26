#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically compile `crypto_acid.c` into minimal static ET_EXEC ELF64
# binaries for both AArch64 and x86-64:
# - `ProofLib/Testing/Effects/Fixtures/crypto_acid_arm64.elf` (Clang -O2, AArch64)
# - `ProofLib/X86/Testing/Effects/Fixtures/crypto_acid_x86.elf` (GCC -O2, x86-64)
#
# Pass `--check` to verify byte-for-byte reproducibility against committed ELFs.

set -euo pipefail

check=0
if [[ "${1:-}" == "--check" ]]; then
  check=1
  shift
fi
if [[ $# -ne 0 ]]; then
  echo "Usage: $0 [--check]" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
X86_DIR="$(cd "$DIR/../../../X86/Testing/Effects" && pwd)/Fixtures"
mkdir -p "$X86_DIR"

STAGE="$DIR/.build_stage_crypto"
rm -rf "$STAGE"
mkdir -p "$STAGE"
trap 'rm -rf "$STAGE"' EXIT

# 1. AArch64 static ET_EXEC ELF64 via Clang -O2 + ld.lld
clang --target=aarch64-linux-gnu \
  -O2 -g0 -nostdlib -static -fno-pie \
  -fno-builtin -fno-vectorize -fno-slp-vectorize -fno-unroll-loops \
  -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables \
  -fuse-ld=lld -Wl,--build-id=none -Wl,-z,max-page-size=4096 \
  -Wl,--entry=chacha20_quarter_round \
  -o "$STAGE/crypto_acid_arm64.elf" "$DIR/crypto_acid.c"

# 2. x86-64 static ET_EXEC ELF64 via GCC -O2 (baseline+SSE2, rep stosb zeroize)
gcc \
  -O2 -g0 -mno-sse3 -mno-avx -nostdlib -static -fno-pie -no-pie \
  -fno-tree-vectorize -fno-unroll-loops -mstringop-strategy=rep_byte \
  -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables \
  -fuse-ld=lld -Wl,--build-id=none -Wl,-z,max-page-size=4096 \
  -Wl,--entry=chacha20_quarter_round \
  -o "$STAGE/crypto_acid_x86.elf" "$DIR/crypto_acid.c"

install_or_check() {
  local src="$1"
  local dst="$2"
  local label="$3"
  if [[ "$check" == 1 ]]; then
    cmp -s "$dst" "$src" || {
      echo "error: $dst differs from freshly built binary" >&2
      exit 1
    }
    echo "OK: $label reproducible ($(sha256sum "$dst" | awk '{print $1}'))"
  else
    cp "$src" "$dst"
    chmod 0755 "$dst"
    echo "BUILT: $label ($(wc -c < "$dst") bytes, sha256 $(sha256sum "$dst" | awk '{print $1}'))"
  fi
}

install_or_check "$STAGE/crypto_acid_arm64.elf" "$DIR/crypto_acid_arm64.elf" "crypto_acid_arm64.elf"
install_or_check "$STAGE/crypto_acid_x86.elf" "$X86_DIR/crypto_acid_x86.elf" "crypto_acid_x86.elf"
