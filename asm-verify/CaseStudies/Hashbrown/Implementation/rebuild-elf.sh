#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

set -euo pipefail
export LC_ALL=C

MODE="rebuild"
if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  cat <<'EOF'
Usage:
  CaseStudies/Hashbrown/Implementation/rebuild-elf.sh [--check]

Fetch and SHA-256-verify upstream `hashbrown` v0.17.1 into `third_party/hashbrown-0.17.1/`
via `scripts/fetch-upstream-sources.sh hashbrown`, compile the static `aarch64-unknown-linux-musl`
ELF binary (`hashbrown-cli`), and install it at
`CaseStudies/Hashbrown/Implementation/hashbrown_cli.elf` (or verify byte-for-byte with `--check`).
EOF
  exit 0
elif [[ "${1:-}" == "--check" ]]; then
  MODE="check"
  shift
fi

if [[ $# -ne 0 ]]; then
  echo "rebuild-elf.sh: unknown argument: $1" >&2
  exit 2
fi

IMPL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$IMPL_DIR/../../.." && pwd)"
OUT_ELF="$IMPL_DIR/hashbrown_cli.elf"
CARGO_BIN="${CARGO:-cargo}"

HASHBROWN_UPSTREAM="${HASHBROWN_SRC:-$REPO_ROOT/third_party/hashbrown-0.17.1}"
if [[ ! -f "$HASHBROWN_UPSTREAM/Cargo.toml" ]]; then
  "$REPO_ROOT/scripts/fetch-upstream-sources.sh" hashbrown >&2
fi

stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

mkdir -p "$stage_dir/work/vendor"
cp "$IMPL_DIR/Cargo.toml" "$IMPL_DIR/Cargo.lock" "$IMPL_DIR/build.rs" "$stage_dir/work/"
cp -R "$IMPL_DIR/src" "$IMPL_DIR/.cargo" "$stage_dir/work/"
ln -s "$HASHBROWN_UPSTREAM" "$stage_dir/work/vendor/hashbrown"

(
  cd "$stage_dir/work"
  export CARGO_TARGET_DIR="$stage_dir/work/target"
  if "$CARGO_BIN" +1.98.1 --version >/dev/null 2>&1; then
    "$CARGO_BIN" +1.98.1 build --release --locked --bin hashbrown-cli \
      --target aarch64-unknown-linux-musl
  else
    "$CARGO_BIN" build --release --locked --bin hashbrown-cli \
      --target aarch64-unknown-linux-musl
  fi
)

BUILT_ELF="$stage_dir/work/target/aarch64-unknown-linux-musl/release/hashbrown-cli"
if [[ "$MODE" == "check" ]]; then
  if [[ ! -f "$OUT_ELF" ]]; then
    echo "rebuild-elf.sh --check: missing $OUT_ELF" >&2
    exit 1
  fi
  if ! cmp -s "$BUILT_ELF" "$OUT_ELF"; then
    echo "rebuild-elf.sh --check: $OUT_ELF differs from fresh build:" >&2
    sha256sum "$OUT_ELF" "$BUILT_ELF" >&2
    exit 1
  fi
  echo "rebuild-elf.sh --check: OK ($(sha256sum "$OUT_ELF" | awk '{print $1}'))"
else
  cp "$BUILT_ELF" "$OUT_ELF"
  chmod 0755 "$OUT_ELF"
  echo "rebuild-elf.sh: wrote $OUT_ELF ($(wc -c < "$OUT_ELF") bytes, sha256 $(sha256sum "$OUT_ELF" | awk '{print $1}'))"
fi
