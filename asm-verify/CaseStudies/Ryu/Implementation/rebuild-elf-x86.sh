#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministically link `CaseStudies/Ryu/Implementation/ryu_cli_x86_64.elf` with
# `snapshot-link --stock --arch x86_64` (`rustc` + `zig 0.17.1` + stock musl 1.2.5
# `crt1.o`/`libc.a` + `ld.lld --gc-sections`).
# Pass `--check` to verify byte-for-byte reproducibility against the committed ELF.

set -euo pipefail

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

check=0
if [[ "${1:-}" == "--check" ]]; then
  check=1
  shift
fi
if [[ $# -ne 0 ]]; then
  echo "Usage: $0 [--check]" >&2
  exit 2
fi

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$root"

scripts/fetch-upstream-sources.sh ryu >&2

target_dir="${CARGO_TARGET_DIR:-tools/target}"
cargo build --release --locked --manifest-path tools/Cargo.toml -p snapshot-link >&2

RUSTC_BIN="${RUSTC:-rustc}"
if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
  RUST_SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
  RUST_HOST="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
else
  RUST_SYSROOT="$("$RUSTC_BIN" --print sysroot)"
  RUST_HOST="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
fi
RUST_BIN_DIR="$RUST_SYSROOT/lib/rustlib/$RUST_HOST/bin"
if [[ -z "${LLD:-}" && -x "$RUST_BIN_DIR/gcc-ld/ld.lld" ]]; then
  export LLD="$RUST_BIN_DIR/gcc-ld/ld.lld"
fi
if [[ -z "${LLVM_OBJCOPY:-}" && -x "$RUST_BIN_DIR/llvm-objcopy" ]]; then
  export LLVM_OBJCOPY="$RUST_BIN_DIR/llvm-objcopy"
fi

dest="CaseStudies/Ryu/Implementation"
stage="$dest/.build_stage_x86"
rm -rf "$stage"
mkdir -p "$stage"
trap 'rm -rf "$stage"' EXIT

ZIG="$ZIG_BIN" "$target_dir/release/snapshot-link" --stock --arch x86_64 \
  --config "CaseStudies/Ryu/Proofs/Build/ryu_atoms_x86.toml" \
  --main-c "$dest/ryu_cli.c" \
  --out-dir "$stage/out" \
  --name ryu_cli_x86_64.elf >&2

if [[ "$check" == 1 ]]; then
  cmp -s "$dest/ryu_cli_x86_64.elf" "$stage/out/ryu_cli_x86_64.elf" || {
    echo "error: $dest/ryu_cli_x86_64.elf differs byte-for-byte from freshly built binary" >&2
    exit 1
  }
  echo "OK: $dest/ryu_cli_x86_64.elf is reproducible and up to date"
else
  cp "$stage/out/ryu_cli_x86_64.elf" "$dest/ryu_cli_x86_64.elf"
  cp "$stage/out/stock-link.json" "$dest/stock-link-x86.json"
  sha256sum "$dest/ryu_cli_x86_64.elf"
fi
