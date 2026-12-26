#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Compile `../../Implementation/ryu_cli.c` with the exact `snapshot-link --stock --arch x86_64 --main-c`
# flags so `build/x86_64/main.o` matches the `.text` `main` object linked into `ryu_cli_x86_64.elf`.

set -eu
export LC_ALL=C

if [ -n "${ZIG:-}" ]; then
  ZIG_BIN="$ZIG"
elif [ -x "$HOME/.local/opt/zig-0.17.1/zig" ]; then
  ZIG_BIN="$HOME/.local/opt/zig-0.17.1/zig"
else
  ZIG_BIN="zig"
fi
stage_dir="$(mktemp -d)"
trap 'rm -rf "$stage_dir"' EXIT

cp ../../Implementation/ryu_cli.c "$stage_dir/main.c"
(
  cd "$stage_dir"
  "$ZIG_BIN" cc -target x86_64-linux-musl -mcpu=x86_64 -O2 -fno-sanitize=all -fno-pie -no-pie -static \
    -g0 -c main.c -o main.o
)

mkdir -p build/x86_64
cp "$stage_dir/main.o" build/x86_64/main.o
