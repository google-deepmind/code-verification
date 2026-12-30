#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Download, checksum-verify, and unpack the upstream third-party sources into `third_party/`.
#
# No full upstream archive is trusted without verification: every upstream input is pinned here
# by URL and SHA-256 (archives), or by tag, commit and a SHA-256 over the tracked tree (git
# checkouts). A download that fails, or whose content differs from the pin (a moved tag, a
# re-rolled tarball, a compromised mirror), is a hard error: we only ever compile the code we
# verified.
#
# Usage:
#   scripts/fetch-upstream-sources.sh [--force] [--print-env] [TARGET...]
#
#   TARGET           musl musl-string hashbrown ryu base64 sail-arm sail-x86 fp-tools (plus additional
#                    campaign and specification-audit targets when
#                    `scripts/dev/fetch-campaign-sources.sh` is present), or `all`.
#                    Default: all configured non-opt-in targets.
#   --force          ignore stamps: re-verify the cache and re-unpack every target.
#   --print-env      print `NAME_SRC=<path>` on stdout.
#   -h, --help       show this help message and exit.
#
# Examples:
#   scripts/fetch-upstream-sources.sh
#   scripts/fetch-upstream-sources.sh musl hashbrown
#   scripts/fetch-upstream-sources.sh sail-arm fp-tools
#
# Archives are cached content-addressed in `$ARM64_UPSTREAM_CACHE` (default
# `${XDG_CACHE_HOME:-~/.cache}/arm64-verification-engine`), shared by all worktrees, and
# re-verified before every unpack. Archive targets are unpacked into the gitignored
# `third_party/<pkg>-<version>/` directories. A stamp `third_party/<pkg>-<version>/.fetched-<key>`
# (key = SHA-256 over the archive pin and the target's install function) makes re-runs a no-op.
set -euo pipefail
export LC_ALL=C

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In standalone checkouts, unpack into `$ROOT/third_party`. When embedded under a
# parent repository export whose root owns `../third_party` (and `$ROOT/third_party`
# is absent), unpack into the parent root `../third_party` so downloaded sources
# never nest under a subdirectory `third_party/`.
if [ -n "${THIRD_PARTY_ROOT:-}" ]; then
  TP_ROOT="$THIRD_PARTY_ROOT"
elif [ ! -d "$ROOT/third_party" ] && [ -d "$(dirname "$ROOT")/third_party" ]; then
  TP_ROOT="$(dirname "$ROOT")/third_party"
else
  TP_ROOT="$ROOT/third_party"
fi
CACHE="${ARM64_UPSTREAM_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/arm64-verification-engine}"

FORCE="${FORCE:-0}"
PRINT_ENV="${PRINT_ENV:-0}"
TARGETS=()

log() { echo "fetch-upstream-sources: $*" >&2; }
die() { log "error: $*"; exit 1; }

# ---------------------------------------------------------------------------
# Archive & Git helpers
# ---------------------------------------------------------------------------

# fetch_archive URL SHA256 [MIRROR_URL...]: download (or reuse from the cache) and verify; sets
# ARCHIVE to the path of the verified cached file. Sets a global rather than printing, so that
# `die` exits the script instead of a command-substitution subshell.
#
# The URLs are tried in order until one yields content matching SHA256; the pin, not the
# host, is what is trusted, so a mirror adds availability but no trust. The cache file name is
# derived from the primary URL so the cache key does not depend on which URL served the bytes.
fetch_archive() {
  local url="$1" sha="$2"
  shift 2
  local file="$CACHE/archives/$sha-${url##*/}"
  mkdir -p "$CACHE/archives"
  if [ ! -f "$file" ]; then
    local tmp candidate got
    tmp="$(mktemp "$file.XXXXXX.part")"
    for candidate in "$url" "$@"; do
      log "downloading $candidate"
      # Short connect timeout so a dead host fails over to the next URL quickly.
      if ! curl -fsSL --retry 1 --connect-timeout 15 -o "$tmp" "$candidate"; then
        log "download of $candidate failed"
        continue
      fi
      if echo "$sha  $tmp" | sha256sum --check --status; then
        mv -f "$tmp" "$file"
        break
      fi
      got="$(sha256sum "$tmp" | cut -d' ' -f1)"
      log "checksum mismatch for $candidate: expected sha256 $sha, got $got (discarded)"
    done
    if [ ! -f "$file" ]; then
      rm -f "$tmp"
      die "could not download $url (or any mirror) with sha256 $sha"
    fi
  fi
  if ! echo "$sha  $file" | sha256sum --check --status; then
    local got
    got="$(sha256sum "$file" | cut -d' ' -f1)"
    rm -f "$file"
    die "checksum mismatch for $url: expected sha256 $sha, got $got (removed from cache)"
  fi
  ARCHIVE="$file"
}

# with_stamp TARGET SHA256 INSTALL_FN DIR: run INSTALL_FN (which prints the installed paths,
# relative to DIR under `third_party/`) unless the stamp exists and all those paths do. The stamp
# key covers both the archive SHA-256 and the source of INSTALL_FN (`declare -f`), so editing a
# target's install list (for example adding a file to copy) invalidates the stamp; keying on
# the archive alone would accept the old stamp and silently never install the new file.
with_stamp() {
  local target="$1" sha="$2" install_fn="$3"
  local dir="$4"
  local key
  key="$(printf '%s\n%s\n' "$sha" "$(declare -f "$install_fn")" | sha256sum | cut -d' ' -f1)"
  local stamp="$dir/.fetched-$key"
  if [ "$FORCE" = 0 ] && [ -f "$stamp" ]; then
    local ok=1 f
    while IFS= read -r f; do
      [ -e "$dir/$f" ] || { ok=0; break; }
    done < "$stamp"
    [ "$ok" = 1 ] && return 0
  fi
  mkdir -p "$dir"
  rm -f "$dir"/.fetched-*
  # Not a command substitution: a failing `die` inside INSTALL_FN must exit the script.
  "$install_fn" "$dir" > "$stamp.tmp"
  mv -f "$stamp.tmp" "$stamp"
  log "$target: verified and unpacked ($(wc -l < "$stamp") files)"
}

# unpack ARCHIVE DEST: extract ARCHIVE (top-level directory stripped) into a fresh DEST.
unpack() {
  rm -rf "$2"
  mkdir -p "$2"
  tar -xf "$1" -C "$2" --strip-components=1
}

# install_rel SRC_DIR DST_DIR REL...: copy each REL (a glob relative to SRC_DIR) to the same
# relative path under DST_DIR, printing the destination paths.
install_rel() {
  local src="$1" dst="$2" pat f
  shift 2
  for pat in "$@"; do
    local matched=0
    for f in "$src"/$pat; do
      [ -e "$f" ] || continue
      matched=1
      local rel="${f#"$src"/}"
      mkdir -p "$dst/$(dirname "$rel")"
      cp -f "$f" "$dst/$rel"
      echo "$rel"
    done
    [ "$matched" = 1 ] || die "upstream archive has no file matching \`$pat\`"
  done
}

# tree_sha256 DIR: SHA-256 over the path, type and content of every file git tracks in DIR.
tree_sha256() {
  (
    cd "$1"
    local mode _obj _stage path
    local -a files=()
    {
      while IFS=$' \t' read -r -d '' mode _obj _stage path; do
        case "$mode" in
          120000) printf 'symlink %s  %s\n' "$(readlink -- "$path")" "$path" ;;
          160000) printf 'gitlink %s  %s\n' "$_obj" "$path" ;;
          *) files+=("$path") ;;
        esac
      done < <(git ls-files -s -z)
      printf '%s\0' "${files[@]}" | xargs -0 sha256sum --
    } | LC_ALL=C sort | sha256sum | cut -d' ' -f1
  )
}

# fetch_git NAME REPO_URL TAG COMMIT TREE_SHA256 ENV_VAR
fetch_git() {
  local name="$1" url="$2" tag="$3" commit="$4" tree="$5" env_var="$6"
  local dest="$CACHE/git/$name-$commit"
  local stamp="$dest/.git/arm64-verified-$tree"
  if [ "$FORCE" = 1 ] || [ ! -f "$stamp" ]; then
    mkdir -p "$CACHE/git"
    local tmp
    tmp="$(mktemp -d "$CACHE/git/.$name.XXXXXX")"
    log "cloning $url at $tag"
    git -c init.defaultBranch=main init -q "$tmp"
    git -C "$tmp" config core.autocrlf false
    if ! git -C "$tmp" fetch -q --depth 1 "$url" "+refs/tags/$tag:refs/tags/$tag"; then
      rm -rf "$tmp"
      die "fetching $url tag $tag failed"
    fi
    git -C "$tmp" -c advice.detachedHead=false checkout -q "refs/tags/$tag^{commit}"
    local got_commit got_tree
    got_commit="$(git -C "$tmp" rev-parse HEAD)"
    if [ "$got_commit" != "$commit" ]; then
      rm -rf "$tmp"
      die "$name tag $tag resolves to $got_commit, expected $commit (was the tag moved?)"
    fi
    got_tree="$(tree_sha256 "$tmp")"
    if [ "$got_tree" != "$tree" ]; then
      rm -rf "$tmp"
      die "$name $tag tree checksum mismatch: expected sha256 $tree, got $got_tree"
    fi
    touch "$tmp/.git/arm64-verified-$tree"
    if [ -e "$dest" ]; then
      rm -rf "$dest.stale"
      mv -T "$dest" "$dest.stale" 2>/dev/null || true
      rm -rf "$dest.stale"
    fi
    mv -T "$tmp" "$dest" 2>/dev/null || rm -rf "$tmp"  # lost a race: identical content
    log "$name: verified $tag ($commit)"
  fi
  [ "$PRINT_ENV" = 1 ] && echo "$env_var=$dest"
  return 0
}

lock_and() {  # serialize concurrent runs in one worktree (e.g. two `lake` processes)
  if command -v flock >/dev/null; then
    mkdir -p "$ROOT/.lake"
    exec 9>"$ROOT/.lake/fetch-upstream-sources.lock"
    flock 9
  fi
  "$@"
}

# ---------------------------------------------------------------------------
# Release targets (`musl`, `hashbrown`, `ryu`, `sail-arm`, `sail-x86`, `fp-tools`)
# ---------------------------------------------------------------------------

# --- musl 1.2.5 (`third_party/musl-1.2.5`) -------------------------------------
MUSL_URL="${MUSL_URL:-https://musl.libc.org/releases/musl-1.2.5.tar.gz}"
# Debian's `.orig.tar.gz` is the byte-identical upstream release tarball (same SHA-256).
MUSL_MIRROR_URL="${MUSL_MIRROR_URL:-https://deb.debian.org/debian/pool/main/m/musl/musl_1.2.5.orig.tar.gz}"
MUSL_SHA256="a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4"
install_musl() {
  local dir="$1" up="$1/upstream"
  fetch_archive "$MUSL_URL" "$MUSL_SHA256" "$MUSL_MIRROR_URL"
  unpack "$ARCHIVE" "$up"
  # Verify expected `src/string/` files exist in `upstream/`.
  local s
  for s in \
    src/string/aarch64/memcpy.S \
    src/string/aarch64/memset.S \
    src/string/memcmp.c \
    src/string/bcmp.c \
    src/string/strlen.c \
    src/string/strncmp.c
  do
    [ -f "$up/$s" ] || die "musl archive has no \`$s\`"
    echo "upstream/$s"
  done
}

ensure_musl() {
  with_stamp musl "$MUSL_SHA256" install_musl "$TP_ROOT/musl-1.2.5"
}

# --- hashbrown 0.17.1 (`third_party/hashbrown-0.17.1`) -------------------------
# Pinned to upstream tag `v0.17.1` (`c62a63a61b7caf2de8f9ecb7b06a66b0ab6bdf3d`), verified by
# commit SHA and tree SHA-256, and unpacked into the gitignored `third_party/hashbrown-0.17.1/`.
HASHBROWN_REPO="https://github.com/rust-lang/hashbrown.git"
HASHBROWN_TAG="v0.17.1"
HASHBROWN_COMMIT="c62a63a61b7caf2de8f9ecb7b06a66b0ab6bdf3d"
HASHBROWN_TREE_SHA256="32c63abe2b8df08d35a7befabb9d8683d56277bb16348e7b1d3a1cbe47523ae0"
install_hashbrown() {
  local dir="$1"
  local cache_dir="$CACHE/git/hashbrown-$HASHBROWN_COMMIT"
  local f rel
  rm -rf "$dir/src" "$dir/benches" "$dir/Cargo.toml" "$dir/LICENSE-MIT" "$dir/LICENSE-APACHE"
  while IFS= read -r -d '' f; do
    rel="${f#"$cache_dir"/}"
    mkdir -p "$dir/$(dirname "$rel")"
    cp -f "$f" "$dir/$rel"
    echo "$rel"
  done < <(find "$cache_dir/Cargo.toml" "$cache_dir/LICENSE-MIT" "$cache_dir/LICENSE-APACHE" \
    "$cache_dir/src" "$cache_dir/benches" -type f -print0 | LC_ALL=C sort -z)
}
fetch_hashbrown() {
  PRINT_ENV=0 fetch_git hashbrown "$HASHBROWN_REPO" "$HASHBROWN_TAG" \
    "$HASHBROWN_COMMIT" "$HASHBROWN_TREE_SHA256" HASHBROWN_SRC
  with_stamp hashbrown "$HASHBROWN_TREE_SHA256" install_hashbrown \
    "$TP_ROOT/hashbrown-0.17.1"
  [ "$PRINT_ENV" = 1 ] && echo "HASHBROWN_SRC=$TP_ROOT/hashbrown-0.17.1"
  return 0
}

# --- ryu 1.0.23 (`third_party/ryu-1.0.23`) ------------------------------------
RYU_URL="https://static.crates.io/crates/ryu/ryu-1.0.23.crate"
RYU_SHA256="9774ba4a74de5f7b1c1451ed6cd5285a32eddb5cccb8cc655a4e50009e06477f"
install_ryu() {
  local dir="$1" up="$1/.unpack-tmp"
  fetch_archive "$RYU_URL" "$RYU_SHA256"
  unpack "$ARCHIVE" "$up"
  install_rel "$up" "$dir" \
    Cargo.toml LICENSE-APACHE LICENSE-BOOST \
    'src/*.rs' 'src/buffer/*.rs' 'src/pretty/*.rs'
  rm -rf "$up"
}
fetch_ryu() {
  with_stamp ryu "$RYU_SHA256" install_ryu "$TP_ROOT/ryu-1.0.23"
  [ "$PRINT_ENV" = 1 ] && echo "RYU_SRC=$TP_ROOT/ryu-1.0.23"
  return 0
}

# --- aklomp/base64 0.6.0 (`third_party/base64-0.6.0`) --------------------------
BASE64_URL="https://github.com/aklomp/base64/archive/refs/tags/v0.6.0.tar.gz"
BASE64_SHA256="2e84a02a0119c0c5baf0cd73e4b35ee5cd8878dca57309442ef21b0a8349660a"
install_base64() {
  local dir="$1" up="$1/.unpack-tmp"
  fetch_archive "$BASE64_URL" "$BASE64_SHA256"
  unpack "$ARCHIVE" "$up"
  install_rel "$up" "$dir" \
    LICENSE include/libbase64.h \
    'lib/*.c' 'lib/*.h' \
    'lib/tables/*.c' 'lib/tables/*.h' \
    'lib/arch/*/*.c' 'lib/arch/generic/*.h' \
    'lib/arch/generic/32/*.c' 'lib/arch/generic/64/*.c'
  rm -rf "$up"
}
fetch_base64() {
  with_stamp base64 "$BASE64_SHA256" install_base64 "$TP_ROOT/base64-0.6.0"
  [ "$PRINT_ENV" = 1 ] && echo "BASE64_SRC=$TP_ROOT/base64-0.6.0"
  return 0
}

# --- sail-arm (rems-project/sail-arm @ 1bf2e55 + rems-project/sail @ 0.17.1) --
# Official Sail Armv9.4-A C snapshot (`arm-v9.4-a/snapshots/c/armv9.c.gz`) and Sail 0.17.1 C
# runtime (`lib/`) used by `tools/run-trusted-tests` for differential ISA validation.
SAIL_ARMV9_URL="https://raw.githubusercontent.com/rems-project/sail-arm/1bf2e5574ba9d704639a28401b6a387dcb113cae/arm-v9.4-a/snapshots/c/armv9.c.gz"
SAIL_ARMV9_SHA256="44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e"
SAIL_RTS_URL="https://github.com/rems-project/sail/archive/refs/tags/0.17.1.tar.gz"
SAIL_RTS_SHA256="b874093312c13dd4eb9ca7ad45083c3278b7ebd26736d6310b6a3faa73e0c281"
SAIL_CACHE_ID="${SAIL_ARMV9_SHA256:0:16}-${SAIL_RTS_SHA256:0:16}"
fetch_sail_arm() {
  local dest="$CACHE/sail-armv9/src-$SAIL_CACHE_ID"
  local stamp="$dest/.unpacked"
  local rts_files=(sail.h sail.c rts.h rts.c elf.h elf.c sail_failure.h sail_failure.c sail_state.h sail_coverage.h)
  local ok=1 f
  if [ "$FORCE" = 0 ] && [ -f "$stamp" ] && [ -f "$dest/armv9.c" ]; then
    for f in "${rts_files[@]}"; do
      [ -f "$dest/$f" ] || { ok=0; break; }
    done
  else
    ok=0
  fi
  if [ "$ok" = 0 ]; then
    fetch_archive "$SAIL_ARMV9_URL" "$SAIL_ARMV9_SHA256"
    local armv9_gz="$ARCHIVE"
    fetch_archive "$SAIL_RTS_URL" "$SAIL_RTS_SHA256"
    local sail_tar="$ARCHIVE"
    mkdir -p "$CACHE/sail-armv9"
    local tmp
    tmp="$(mktemp -d "$CACHE/sail-armv9/.src.XXXXXX")"
    gzip -dc "$armv9_gz" > "$tmp/armv9.c"
    mkdir -p "$tmp/sail-rts"
    tar -xzf "$sail_tar" -C "$tmp/sail-rts" --strip-components=1
    for f in "${rts_files[@]}"; do
      [ -f "$tmp/sail-rts/lib/$f" ] || { rm -rf "$tmp"; die "sail 0.17.1 archive missing lib/$f"; }
      cp -f "$tmp/sail-rts/lib/$f" "$tmp/$f"
    done
    rm -rf "$tmp/sail-rts"
    touch "$tmp/.unpacked"
    rm -rf "$dest"
    mv -T "$tmp" "$dest" 2>/dev/null || rm -rf "$tmp"
    log "sail-arm: verified and unpacked Armv9.4-A C snapshot + Sail 0.17.1 runtime"
  fi
  mkdir -p "$TP_ROOT"
  ln -sfn "$dest" "$TP_ROOT/sail-armv9"
  [ "$PRINT_ENV" = 1 ] && echo "SAIL_ARMV9_SRC=$dest"
  return 0
}

# --- sail-x86 (shina-lab/sail-x86 @ 1829cb6ecc5f + rems-project/sail 0.20.3-binary) ---
# MIT-licensed formal Sail x86-64 ISA model (`shina-lab/sail-x86`) plus the prebuilt standalone
# Sail 0.20.3 compiler binary (bundling `z3` and the Sail 0.20.3 C runtime under `share/sail/lib/`)
# used by `tools/sail-x86` for differential x86-64 ISA validation.
SAIL_X86_COMMIT="1829cb6ecc5f924b0fd920582953a2402357a12a"
SAIL_X86_URL="https://github.com/shina-lab/sail-x86/archive/${SAIL_X86_COMMIT}.tar.gz"
SAIL_X86_SHA256="39a07cb6d2e3e5a214fded97043a97237848fb5dbff3fde8222ec715a249967f"
SAIL_X86_CACHE_ID="${SAIL_X86_SHA256:0:16}"
SAIL_BIN_VER="0.20.3"
SAIL_BIN_X86_64_URL="https://github.com/rems-project/sail/releases/download/${SAIL_BIN_VER}-binary/sail-Linux-x86_64.tar.gz"
SAIL_BIN_X86_64_SHA256="8d7cd75624ece407d7001ad32905a13ae111d5cc1a055404f21510e113207e3f"
SAIL_BIN_AARCH64_URL="https://github.com/rems-project/sail/releases/download/${SAIL_BIN_VER}-binary/sail-Linux-aarch64.tar.gz"
SAIL_BIN_AARCH64_SHA256="bdb1d68ca6b3a9eb74c409e42e54f71e77418debe3376dabdaabf3b6cd2bcf2d"
fetch_sail_x86() {
  local dest="$CACHE/sail-x86/src-$SAIL_X86_CACHE_ID"
  local stamp="$dest/.unpacked"
  if [ "$FORCE" = 1 ] || [ ! -f "$stamp" ] || [ ! -f "$dest/LICENSE" ] || [ ! -f "$dest/model/x86.sail_project" ]; then
    fetch_archive "$SAIL_X86_URL" "$SAIL_X86_SHA256"
    mkdir -p "$CACHE/sail-x86"
    local tmp
    tmp="$(mktemp -d "$CACHE/sail-x86/.src.XXXXXX")"
    unpack "$ARCHIVE" "$tmp"
    [ -f "$tmp/LICENSE" ] || { rm -rf "$tmp"; die "sail-x86 archive missing LICENSE"; }
    touch "$tmp/.unpacked"
    rm -rf "$dest"
    mv -T "$tmp" "$dest" 2>/dev/null || rm -rf "$tmp"
    log "sail-x86: verified and unpacked shina-lab/sail-x86 (${SAIL_X86_COMMIT:0:12})"
  fi

  local host_arch sail_bin_url sail_bin_sha sail_bin_dir sail_bin_stamp
  host_arch="$(uname -m)"
  case "$host_arch" in
    x86_64|amd64)
      sail_bin_url="$SAIL_BIN_X86_64_URL"
      sail_bin_sha="$SAIL_BIN_X86_64_SHA256"
      host_arch="x86_64"
      ;;
    aarch64|arm64)
      sail_bin_url="$SAIL_BIN_AARCH64_URL"
      sail_bin_sha="$SAIL_BIN_AARCH64_SHA256"
      host_arch="aarch64"
      ;;
    *)
      die "sail-x86: unsupported host architecture \`$host_arch\` for Sail ${SAIL_BIN_VER} binary"
      ;;
  esac
  sail_bin_dir="$CACHE/sail-x86/sail-${SAIL_BIN_VER}-${host_arch}-${sail_bin_sha:0:16}"
  sail_bin_stamp="$sail_bin_dir/.unpacked"
  if [ "$FORCE" = 1 ] || [ ! -f "$sail_bin_stamp" ] || [ ! -x "$sail_bin_dir/bin/sail" ] || [ ! -f "$sail_bin_dir/share/sail/lib/sail.c" ]; then
    fetch_archive "$sail_bin_url" "$sail_bin_sha"
    mkdir -p "$CACHE/sail-x86"
    local tmp_bin
    tmp_bin="$(mktemp -d "$CACHE/sail-x86/.sail-bin.XXXXXX")"
    unpack "$ARCHIVE" "$tmp_bin"
    [ -x "$tmp_bin/bin/sail" ] || { rm -rf "$tmp_bin"; die "sail ${SAIL_BIN_VER} archive missing bin/sail"; }
    touch "$tmp_bin/.unpacked"
    rm -rf "$sail_bin_dir"
    mv -T "$tmp_bin" "$sail_bin_dir" 2>/dev/null || rm -rf "$tmp_bin"
    log "sail-x86: verified and unpacked Sail ${SAIL_BIN_VER} (${host_arch}) toolchain"
  fi

  mkdir -p "$TP_ROOT"
  ln -sfn "$dest" "$TP_ROOT/sail-x86"
  if [ "$PRINT_ENV" = 1 ]; then
    echo "SAIL_X86_SRC=$dest"
    echo "SAIL_X86_TOOLCHAIN=$sail_bin_dir"
  fi
  return 0
}

# --- fp-tools (SoftFloat 3e, TestFloat 3e, IBM FPgen, Linaro RISU) ------------
SOFTFLOAT3_URL="https://github.com/ucb-bar/berkeley-softfloat-3/archive/a0c6494cdc11865811dec815d5c0049fba9d82a8.tar.gz"
SOFTFLOAT3_SHA256="1f719bcc8878be9627f6cfc44a0d6dbddf32bacc70ac81193bcbf2c62f97cbe9"
TESTFLOAT3_URL="https://github.com/ucb-bar/berkeley-testfloat-3/archive/a9c849f1b0eb0264b626d9686ffae167d996e3be.tar.gz"
TESTFLOAT3_SHA256="54852fd1d11f0109011e54d69952cda097d3c49709ce46e4800353a6e8c764c3"
FPGEN_URL="https://github.com/sergev/ieee754-test-suite/archive/12e883a0c7b826976a8f1243318ac4b7626a0ffc.tar.gz"
FPGEN_SHA256="176d02b796d1df2511642a4cfb1eb01b14a4785d1a9c5e256740c73660fdd8df"
RISU_URL="https://github.com/Xaltotun/risu/archive/4bc854b249d9375771a07e4f1f45618b2779a58e.tar.gz"
RISU_SHA256="6329f2e9d0f9407ca54454bb63a323b624375966931804e28b62b7f8fa25ee87"
FP_TOOLS_CACHE_ID="${SOFTFLOAT3_SHA256:0:12}-${TESTFLOAT3_SHA256:0:12}-${FPGEN_SHA256:0:12}-${RISU_SHA256:0:12}"
fetch_fp_tools() {
  local base="$CACHE/fp-tools"
  local stamp="$base/.fetched-$FP_TOOLS_CACHE_ID"
  if [ "$FORCE" = 1 ] || [ ! -f "$stamp" ] || [ ! -f "$base/softfloat3/source/include/softfloat.h" ] || [ ! -f "$base/testfloat3/source/testfloat_gen.c" ] || [ ! -f "$base/risu/aarch64.risu" ]; then
    fetch_archive "$SOFTFLOAT3_URL" "$SOFTFLOAT3_SHA256"
    local sf_tar="$ARCHIVE"
    fetch_archive "$TESTFLOAT3_URL" "$TESTFLOAT3_SHA256"
    local tf_tar="$ARCHIVE"
    fetch_archive "$FPGEN_URL" "$FPGEN_SHA256"
    local fp_tar="$ARCHIVE"
    fetch_archive "$RISU_URL" "$RISU_SHA256"
    local risu_tar="$ARCHIVE"
    mkdir -p "$base"
    unpack "$sf_tar" "$base/softfloat3"
    cp -f "$base/softfloat3/source/8086-SSE/s_bf16UIToCommonNaN.c" \
          "$base/softfloat3/source/8086-SSE/s_commonNaNToBF16UI.c" \
          "$base/softfloat3/source/ARM-VFPv2/"
    sed -i '/#define defaultNaNF32UI/i #define softfloat_isSigNaNBF16UI( uiA ) ((((uiA) \& 0x7FC0) == 0x7F80) \&\& ((uiA) \& 0x003F))\nvoid softfloat_bf16UIToCommonNaN( uint_fast16_t uiA, struct commonNaN *zPtr );\nuint_fast16_t softfloat_commonNaNToBF16UI( const struct commonNaN *aPtr );' \
          "$base/softfloat3/source/ARM-VFPv2/specialize.h"
    unpack "$tf_tar" "$base/testfloat3"
    unpack "$fp_tar" "$base/fpgen"
    unpack "$risu_tar" "$base/risu"
    touch "$stamp"
    log "fp-tools: verified and unpacked SoftFloat 3e, TestFloat 3e, IBM FPgen, and Linaro RISU"
  fi
  mkdir -p "$TP_ROOT"
  ln -sfn "$base" "$TP_ROOT/fp-tools"
  [ "$PRINT_ENV" = 1 ] && echo "FP_TOOLS_DIR=$base"
  return 0
}

run_release_target() {
  case "$1" in
    musl|musl-string) ensure_musl ;;
    hashbrown) fetch_hashbrown ;;
    ryu) fetch_ryu ;;
    base64) fetch_base64 ;;
    sail-arm) fetch_sail_arm ;;
    sail-x86) fetch_sail_x86 ;;
    fp-tools) fetch_fp_tools ;;
    *) return 1 ;;
  esac
}

if [ "${FETCH_UPSTREAM_LIB_ONLY:-0}" = 1 ]; then
  return 0
fi

ORIG_ARGS=("$@")
NEED_CAMPAIGN_SCRIPT=0
SAW_ALL=0

while [ $# -gt 0 ]; do
  case "$1" in
    --force) FORCE=1 ;;
    --print-env) PRINT_ENV=1 ;;
    --tree-sha256) tree_sha256 "$2"; exit 0 ;;
    -h|--help) sed -n '2,/^set -euo/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    all) SAW_ALL=1 ;;
    -*) die "unknown option \`$1\`" ;;
    musl|musl-string|hashbrown|ryu|base64|sail-arm|sail-x86|fp-tools) TARGETS+=("$1") ;;
    *)
      NEED_CAMPAIGN_SCRIPT=1
      TARGETS+=("$1")
      ;;
  esac
  shift
done

CAMPAIGN_SCRIPT="$ROOT/scripts/dev/fetch-campaign-sources.sh"
if [ "$SAW_ALL" = 1 ] || [ ${#TARGETS[@]} -eq 0 ] || [ "$NEED_CAMPAIGN_SCRIPT" = 1 ]; then
  if [ -x "$CAMPAIGN_SCRIPT" ]; then
    exec "$CAMPAIGN_SCRIPT" "${ORIG_ARGS[@]}"
  fi
  if [ "$NEED_CAMPAIGN_SCRIPT" = 1 ]; then
    for t in "${TARGETS[@]}"; do
      case "$t" in
        musl|musl-string|hashbrown|ryu|base64|sail-arm|sail-x86|fp-tools) ;;
        *) die "unknown target \`$t\`" ;;
      esac
    done
  fi
  DEFAULT_TARGETS=(musl hashbrown ryu base64 sail-arm sail-x86 fp-tools)
  TARGETS=("${DEFAULT_TARGETS[@]}")
fi

main() {
  local t
  for t in "${TARGETS[@]}"; do
    run_release_target "$t" || die "unknown target \`$t\`"
  done
}

lock_and main
