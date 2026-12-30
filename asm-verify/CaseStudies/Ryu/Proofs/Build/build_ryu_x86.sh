#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Host-independent out-of-source x86-64 builder for `CaseStudies/Ryu` (`rust-obj2lean` & `snapshot-link`).
# Copies `../../Implementation/{Cargo.toml,Cargo.lock,.cargo,src}` into a staging directory with
# `vendor/ryu` symlinked to `third_party/ryu-1.0.23`, compiles `ryu-verified` + `ryu` for
# `x86_64-unknown-linux-gnu` with pinned flags (zero host-path `RUSTFLAGS`), and packs
# `ryu_verified.o` and `ryu.o` into `build/x86_64/libryu_x86.a`.

set -eu
export LC_ALL=C

CARGO_BIN="${CARGO:-cargo}"
RUSTC_BIN="${RUSTC:-rustc}"
LLVM_AR_BIN="${LLVM_AR:-llvm-ar}"
if ! command -v "$LLVM_AR_BIN" >/dev/null 2>&1; then
  if "$RUSTC_BIN" +1.98.1 --version >/dev/null 2>&1; then
    SYSROOT="$("$RUSTC_BIN" +1.98.1 --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" +1.98.1 -vV | sed -n 's/^host: //p')"
  else
    SYSROOT="$("$RUSTC_BIN" --print sysroot)"
    HOST_TRIPLE="$("$RUSTC_BIN" -vV | sed -n 's/^host: //p')"
  fi
  if [ -x "$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin/llvm-ar" ]; then
    LLVM_AR_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin/llvm-ar"
  fi
fi

IMPL_DIR="../../Implementation"
REPO_ROOT="$(cd ../../../.. && pwd)"
RYU_UPSTREAM="${RYU_SRC:-$(dirname "$REPO_ROOT")/third_party/ryu-1.0.23}"

stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

mkdir -p "$stage_dir/work/vendor" "$stage_dir/objs"
cp "$IMPL_DIR/Cargo.toml" "$IMPL_DIR/Cargo.lock" "$stage_dir/work/"
cp -R "$IMPL_DIR/src" "$IMPL_DIR/.cargo" "$stage_dir/work/"
cat >> "$stage_dir/work/.cargo/config.toml" <<'EOF'

[target.x86_64-unknown-linux-gnu]
rustflags = [
    "-C", "codegen-units=1",
    "-C", "relocation-model=static",
    "-C", "target-cpu=x86-64",
    "-C", "no-vectorize-slp",
    "-C", "no-vectorize-loops",
    "-C", "llvm-args=-disable-loop-idiom-all",
    "-C", "llvm-args=-enable-shrink-wrap=false",
]
EOF
ln -s "$RYU_UPSTREAM" "$stage_dir/work/vendor/ryu"

(
  cd "$stage_dir/work"
  export CARGO_TARGET_DIR="$stage_dir/work/target"
  unset RUSTFLAGS
  if "$CARGO_BIN" +1.98.1 --version >/dev/null 2>&1; then
    "$CARGO_BIN" +1.98.1 build --release --locked --target x86_64-unknown-linux-gnu
  else
    "$CARGO_BIN" build --release --locked --target x86_64-unknown-linux-gnu
  fi
)

deps_dir="$stage_dir/work/target/x86_64-unknown-linux-gnu/release/deps"

extract_rlib_obj() {
  rlib_glob="$1"
  out_name="$2"
  rlib_file=""
  for f in "$deps_dir"/$rlib_glob; do
    if [ -f "$f" ]; then
      rlib_file="$f"
      break
    fi
  done
  if [ -z "$rlib_file" ]; then
    echo "error: missing $rlib_glob in $deps_dir" >&2
    exit 1
  fi
  rlib_member=""
  for m in $("$LLVM_AR_BIN" t "$rlib_file"); do
    case "$m" in
      *.o)
        rlib_member="$m"
        break
        ;;
    esac
  done
  if [ -z "$rlib_member" ]; then
    echo "error: no .o member in $rlib_file" >&2
    exit 1
  fi
  (
    cd "$stage_dir/objs"
    "$LLVM_AR_BIN" x "$rlib_file" "$rlib_member"
    mv "$rlib_member" "$out_name"
  )
}

extract_rlib_obj "libryu_verified-*.rlib" "ryu_verified.o"
extract_rlib_obj "libryu-*.rlib" "ryu.o"

mkdir -p build/x86_64
rm -f build/x86_64/libryu_x86.a
"$LLVM_AR_BIN" rcsD build/x86_64/libryu_x86.a \
  "$stage_dir/objs/ryu_verified.o" \
  "$stage_dir/objs/ryu.o"
