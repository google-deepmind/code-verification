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
  CaseStudies/Hashbrown/Implementation/rebuild-elf-x86.sh [--check]

Deterministically build (or verify byte-for-byte with --check) the static
x86_64-unknown-linux-musl ELF binary CaseStudies/Hashbrown/Implementation/hashbrown_cli_x86_64.elf.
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

IMPL_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$IMPL_DIR/../../.." && pwd)"
HASHBROWN_UPSTREAM="${HASHBROWN_SRC:-$REPO_ROOT/third_party/hashbrown-0.17.1}"
if [[ ! -f "$HASHBROWN_UPSTREAM/Cargo.toml" ]]; then
  "$REPO_ROOT/scripts/fetch-upstream-sources.sh" hashbrown >&2
fi
OUT_ELF="$IMPL_DIR/hashbrown_cli_x86_64.elf"

STAGE_DIR="$(mktemp -d)"
trap 'rm -rf "$STAGE_DIR"' EXIT

mkdir -p "$STAGE_DIR/work/vendor"
cp "$IMPL_DIR/Cargo.toml" "$IMPL_DIR/Cargo.lock" "$IMPL_DIR/build.rs" "$STAGE_DIR/work/"
cp -R "$IMPL_DIR/src" "$IMPL_DIR/.cargo" "$STAGE_DIR/work/"
ln -s "$HASHBROWN_UPSTREAM" "$STAGE_DIR/work/vendor/hashbrown"

(
  cd "$STAGE_DIR/work"
  export CARGO_TARGET_DIR="$STAGE_DIR/work/target"
  cargo +1.98.1 build --release --locked --bin hashbrown-cli --target x86_64-unknown-linux-musl
)

BUILT_ELF="$STAGE_DIR/work/target/x86_64-unknown-linux-musl/release/hashbrown-cli"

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
