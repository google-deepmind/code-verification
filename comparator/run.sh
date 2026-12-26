#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Runs Lean 4.35's built-in `lake comparator` (`Compare.compareAt`, `Axioms.checkAxioms`, and
# sandboxed kernel replay) across all headline theorems in `comparator/computational.json` and
# `comparator/symbolic.json` (or explicit `CONFIG.json ...` arguments), computing independent
# zero-cut shards directly from compiled Lean `.olean` environments via `comparator/ShardConfigs.lean`.
#
# What stock `lake comparator` owns vs what this script owns:
#   - Stock `lake comparator` (`--challenge-from-export` / `--solution-from-export`):
#     `LeanExport.parseStream`, syntactic statement + transitive constant equality (`Compare.compareAt`),
#     axiom cone verification (`Axioms.checkAxioms`), and sandboxed official C++ `leanchecker --from-export`
#     (plus any `external_kernels` passed in the shard config).
#   - Owned by `comparator/run.sh`:
#     1. `lake build` of challenge modules FIRST, followed immediately by official Lean 4.35
#        `leanexport` of `ComparatorChallenge.*` inside a read-only `bwrap` sandbox BEFORE building any
#        solution modules, recording in-memory SHA-256 digests of every `challenge.<cid>.ndjson` stream
#        and trusted comparator script/config.
#     2. Sandboxed `lake build` of solution modules inside `bwrap` (with `comparator/`, `challenge/`,
#        comparator tools, all workspace & dependency `lakefile.{lean,toml}`, manifests, toolchains,
#        `include_lake_file` targets, `.lake/config/` directories, and pre-built `ComparatorChallenge`
#        `.olean`s mounted read-only, host `LAKE_CACHE_DIR` isolated via CoW `--tmp-overlay` or a
#        disposable copy, and `$log_dir` / pre-exported `challenge.*.ndjson` masked via `--tmpfs`),
#        followed by fail-closed SHA-256 verification, sandboxed `lean --run` sharding
#        (`ShardConfigs.lean` inside `bwrap` with `$repo_root` read-only, `$work_dir` writable,
#        `$export_dir` masked, reusing Step-1 `LEAN_PATH` with zero post-build `lake env`),
#        solution NDJSON export inside read-only `bwrap`, and `lake comparator` from an empty working
#        directory, with SHA-256 re-verification before and after replay.
#     3. Optional fast-fail `con-ron --verified` pre-screen across all shards inside read-only `bwrap`
#        BEFORE running single-threaded official `leanchecker` (when `--kernel=con-ron` is selected),
#        aborting all remaining shards immediately on the first failure in either phase.
#     4. A `bwrap-timed` wrapper around `COMPARATOR_BWRAP` that prepends `/usr/bin/time -v` inside `bwrap`
#        to capture per-kernel peak RSS, and an independent post-run check of the actual `<sid>.lake_config.json`
#        files passed to `lake comparator`.
#
# Environment knobs & CLI flags:
#   --kernel=<mode> / COMPARATOR_EXTERNAL_KERNEL=official|con-ron|none|nl-fast|nanoda|lean-paranoid|config
#                                                             (default: official)
#   COMPARATOR_SOLUTION_EXPORTER=olean-export|leanexport      (default: olean-export)
#   COMPARATOR_SHARD_MODE=closure|theorem|none                (default: closure)
#   COMPARATOR_PARALLEL_SHARDS=<N>                            (optional concurrency cap)
#   COMPARATOR_RAM_BUDGET_GIB=<GiB>                           (optional RAM scheduler cap)
#   COMPARATOR_JOBS=<N>                                       (optional threads per external kernel)
#   COMPARATOR_KEEP_EXPORTS=1                                 (retain NDJSON files after run)
#   COMPARATOR_ALLOW_UNSANDBOXED_SOLUTION_BUILD=1             (opt-out of bwrap around solution `lake build`;
#                                                              default 0 / sandboxed; SHA-256 checks still run)
#
# Usage:
#   comparator/run.sh                                  # shard in Lean, olean-export, then official lake comparator
#   comparator/run.sh --kernel=con-ron comparator/symbolic.json  # add fast con-ron --verified pre-screen
#   comparator/run.sh [--kernel=<mode>] CONFIG.json... # check explicit comparator config(s)

set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
cd "$repo_root"
run_helpers="$repo_root/comparator/run_helpers.py"
[[ -f "$run_helpers" ]] || { echo "::error::missing helper script $run_helpers" >&2; exit 1; }

cli_kernel=""
cfg_args=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --kernel=*)
      cli_kernel="${1#--kernel=}"
      shift
      ;;
    --kernel)
      [[ $# -ge 2 ]] || { echo "::error::--kernel requires an argument" >&2; exit 1; }
      cli_kernel="$2"
      shift 2
      ;;
    *)
      cfg_args+=("$1")
      shift
      ;;
  esac
done

: "${COMPARATOR_BWRAP:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_LEANEXPORT:?run comparator/install-tools.sh and source its env file}"
COMPARATOR_BWRAP="$(realpath "$COMPARATOR_BWRAP")"
COMPARATOR_LEANEXPORT="$(realpath "$COMPARATOR_LEANEXPORT")"
sandbox_mode="${COMPARATOR_SANDBOX_MODE:-unknown}"
export COMPARATOR_BWRAP

ext_kernel_mode="${cli_kernel:-${COMPARATOR_EXTERNAL_KERNEL:-official}}"
case "$ext_kernel_mode" in
  official|default|leanchecker)
    ext_kernel_mode="none"
    ;;
  paranoid)
    ext_kernel_mode="lean-paranoid"
    ;;
esac
sol_exporter="${COMPARATOR_SOLUTION_EXPORTER:-olean-export}"

if [[ "$sol_exporter" == "olean-export" ]]; then
  : "${COMPARATOR_OLEAN_EXPORT:?run comparator/install-tools.sh and source its env file (or set COMPARATOR_SOLUTION_EXPORTER=leanexport)}"
  COMPARATOR_OLEAN_EXPORT="$(realpath "$COMPARATOR_OLEAN_EXPORT")"
elif [[ "$sol_exporter" != "leanexport" ]]; then
  echo "::error::unsupported COMPARATOR_SOLUTION_EXPORTER=$sol_exporter (expected olean-export or leanexport)" >&2
  exit 1
fi

lean_prefix="$(lean --print-prefix)"
lean_prefix="$(cd "$lean_prefix" && pwd -P)"
export PATH="$lean_prefix/bin:$PATH"

con_ron_bin="${COMPARATOR_CON_RON:-}"
if [[ "$ext_kernel_mode" == "con-ron" ]]; then
  : "${COMPARATOR_CON_RON:?run comparator/install-tools.sh and source its env file (or pass --kernel=official)}"
  con_ron_bin="$(realpath "$COMPARATOR_CON_RON")"
fi

nl_fast_bin="${COMPARATOR_NANO_LEAN:-}"
if [[ "$ext_kernel_mode" == "nl-fast" ]]; then
  : "${COMPARATOR_NANO_LEAN:?run comparator/install-tools.sh and source its env file}"
  nl_fast_bin="$(realpath "$COMPARATOR_NANO_LEAN")"
fi

nanoda_bin="${COMPARATOR_NANODA:-$lean_prefix/bin/nanoda_bin}"
if [[ "$ext_kernel_mode" == "nanoda" ]]; then
  [[ -x "$nanoda_bin" ]] || { echo "::error::nanoda_bin not found at $nanoda_bin" >&2; exit 1; }
  nanoda_bin="$(realpath "$nanoda_bin")"
fi

lean_paranoid_bin="$lean_prefix/bin/leanchecker-paranoid"
if [[ "$ext_kernel_mode" == "lean-paranoid" ]]; then
  [[ -x "$lean_paranoid_bin" ]] || { echo "::error::leanchecker-paranoid not found at $lean_paranoid_bin" >&2; exit 1; }
  lean_paranoid_bin="$(realpath "$lean_paranoid_bin")"
fi

log_dir="${COMPARATOR_LOG_DIR:-$(mktemp -d "${TMPDIR:-/var/tmp}/comparator-logs.XXXXXX")}"
mkdir -p "$log_dir"
log_dir="$(cd "$log_dir" && pwd -P)"
export_dir="$log_dir/exports"
work_dir="$log_dir/work"

# Clean stale per-shard state/verdict/log files in case `$COMPARATOR_LOG_DIR` is reused across runs.
rm -rf "$export_dir" "$work_dir"
rm -f \
  "$log_dir"/*.rc \
  "$log_dir"/*.export_rc \
  "$log_dir"/*.export_s \
  "$log_dir"/*.lake_comparator_s \
  "$log_dir"/*.prescreen_rc \
  "$log_dir"/*.prescreen_s \
  "$log_dir"/*.prescreen_rss_kb \
  "$log_dir"/*.decls \
  "$log_dir"/*.proc_rss_kb \
  "$log_dir"/*.log \
  "$log_dir"/timing_summary.json
mkdir -p "$export_dir" "$work_dir"

nproc_count="$(nproc 2> /dev/null || echo 16)"
default_exp_jobs="$nproc_count"
[[ "$default_exp_jobs" -le 32 ]] || default_exp_jobs=32
export_jobs="${COMPARATOR_EXPORT_JOBS:-$default_exp_jobs}"

# Try 1 GiB soft stack limit first (matching legacy comparator), falling back to 512 MiB (`leantar`).
ulimit -S -s 1048576 2> /dev/null || ulimit -S -s 524288 2> /dev/null || true

comparator_home="$repo_root/.lake/comparator-home"
mkdir -p "$comparator_home"

# `build_env` sets `HOME=$comparator_home` so Lake/Lean never pollute the caller's `$HOME`.
# Link read-only toolchain installs from the caller's `$HOME/.local/opt/` (e.g. `llvm-22.1.8`,
# `aarch64-musl-sysroot-22.1.8`, `zig-*`) into `$comparator_home/.local/opt/` and preserve default
# `$HOME`-relative cache/toolchain locations when unset so `VerifiedLibraries` / `elf2lean` can
# still locate pinned toolchains under `env -i`.
orig_home="${HOME:-}"
if [[ -n "$orig_home" && -d "$orig_home/.local/opt" ]]; then
  mkdir -p "$comparator_home/.local/opt"
  for opt_entry in "$orig_home/.local/opt"/llvm-* "$orig_home/.local/opt"/aarch64-musl-sysroot-* "$orig_home/.local/opt"/zig-*; do
    if [[ -e "$opt_entry" ]]; then
      ln -sfn "$(realpath "$opt_entry")" "$comparator_home/.local/opt/$(basename "$opt_entry")"
    fi
  done
fi
if [[ -z "${ARM64_UPSTREAM_CACHE:-}" && -n "$orig_home" ]]; then
  default_upstream_cache="${XDG_CACHE_HOME:-$orig_home/.cache}/arm64-verification-engine"
  if [[ -d "$default_upstream_cache" ]]; then
    ARM64_UPSTREAM_CACHE="$(realpath "$default_upstream_cache")"
  fi
fi
if [[ -z "${RUSTUP_HOME:-}" && -n "$orig_home" && -d "$orig_home/.rustup" ]]; then
  RUSTUP_HOME="$(realpath "$orig_home/.rustup")"
fi
if [[ -z "${CARGO_HOME:-}" && -n "$orig_home" && -d "$orig_home/.cargo" ]]; then
  CARGO_HOME="$(realpath "$orig_home/.cargo")"
fi

# Resolve Lake build concurrency via the bundled engine policy (present in both internal and
# public exports), preserving caller-configured `LAKE_JOBS`/`LEAN_JOBS`/`LEAN_NUM_THREADS` if
# the policy script is unavailable.
lean_num_threads=""
if [[ -r "$repo_root/asm-verify/scripts/lean-mem-policy" ]]; then
  lean_num_threads="$(sh "$repo_root/asm-verify/scripts/lean-mem-policy" --jobs 2>/dev/null || true)"
fi
if [[ ! "$lean_num_threads" =~ ^[1-9][0-9]*$ ]]; then
  lean_num_threads=""
  caller_threads=""
  if [[ -n "${LEAN_NUM_THREADS:-}" && "${LEAN_NUM_THREADS:-}" != "${LEAN_SLOT_SET_NUM_THREADS:-}" ]]; then
    caller_threads="$LEAN_NUM_THREADS"
  fi
  for ov in "${LAKE_JOBS:-}" "${LEAN_JOBS:-}" "$caller_threads"; do
    if [[ "$ov" =~ ^[1-9][0-9]*$ ]]; then
      lean_num_threads="$ov"
      break
    fi
  done
  lean_num_threads="${lean_num_threads:-8}"
fi

build_env=(
  "PATH=$PATH"
  "HOME=$comparator_home"
  "LEAN_ABORT_ON_PANIC=1"
  "LEAN_NUM_THREADS=$lean_num_threads"
  "LAKE_RESTORE_ARTIFACTS=true"
  "LAKE_ARTIFACT_CACHE=false"
  "LAKE_ROOT_ARTIFACT_CACHE=true"
)
for var in LEAN_MAX_MEM_MB LAKE_CACHE_DIR CI GITHUB_ACTIONS ZIG LLVM_LIBUNWIND_DIR BV_SMT LIBSIGNAL_SRC LIBSIGNAL_NO_CLONE ARM64_UPSTREAM_CACHE RUSTUP_HOME CARGO_HOME TMPDIR; do
  if [[ -n "${!var:-}" ]]; then
    build_env+=("$var=${!var}")
  fi
done
if [[ -f "$repo_root/.GeneratedLean/.rustExports.stamp" ]]; then
  build_env+=("LAKE_TRUST_CACHED_RUST_EXPORTS=true")
fi

# Read-only namespace-isolated `bwrap` wrapper matching `Lake.Check.buildSandboxArgs` (`Check.lean`)
# when `COMPARATOR_SANDBOX_MODE=strict` (or the opted-in container shim when `container-shim`).
run_bwrap_ro() {
  local exe="$1"
  shift
  env -i "$COMPARATOR_BWRAP" \
    --ro-bind / / \
    --tmpfs /home \
    --tmpfs /root \
    --tmpfs /run/user \
    --tmpfs /tmp \
    --dir /tmp/home \
    --dev /dev \
    --proc /proc \
    --clearenv \
    --tmpfs /run \
    --tmpfs /var \
    --ro-bind "$repo_root" "$repo_root" \
    --ro-bind "$lean_prefix" "$lean_prefix" \
    --ro-bind "$exe" "$exe" \
    --ro-bind "$work_dir" "$work_dir" \
    --ro-bind "$export_dir" "$export_dir" \
    --setenv PATH "$lean_prefix/bin:/usr/bin:/bin" \
    --setenv LEAN_PATH "$lean_path" \
    --setenv LEAN_ABORT_ON_PANIC 1 \
    --setenv HOME /tmp/home \
    --unshare-all \
    --die-with-parent \
    --new-session \
    --chdir "$repo_root" \
    -- "$exe" "$@"
}

timer=()
if [[ -x /usr/bin/time ]]; then
  timer=(/usr/bin/time -v)
fi

t_suite0=$SECONDS
is_default_headlines=0
if [[ ${#cfg_args[@]} -eq 0 ]]; then
  is_default_headlines=1
fi

if [[ "${COMPARATOR_ALLOW_UNSANDBOXED_SOLUTION_BUILD:-0}" == "1" ]]; then
  solution_build_sandbox="unsandboxed"
  echo "comparator/run.sh: WARNING: running solution lake build unsandboxed (opted in via COMPARATOR_ALLOW_UNSANDBOXED_SOLUTION_BUILD=1); challenge SHA-256 verification remains enforced." >&2
elif [[ "$sandbox_mode" == "strict" || "$sandbox_mode" == "container-shim" ]]; then
  solution_build_sandbox="bwrap-$sandbox_mode"
else
  solution_build_sandbox="bwrap"
fi

echo "comparator: starting (stack $(ulimit -s) KiB, kernel $(uname -r), sandbox_mode=$sandbox_mode, solution_build_sandbox=$solution_build_sandbox, external_kernel=$ext_kernel_mode, exporter=$sol_exporter, logs in $log_dir)"

# Run `ShardConfigs.lean` inside `bwrap` with `$repo_root` read-only, `$work_dir` writable,
# `$export_dir` masked via `--tmpfs`, zero network, and direct `lean --run` (never `lake env`),
# so reading untrusted solution `.olean`s cannot mutate the repo or touch challenge streams.
lean_path=""
run_shard_configs() {
  local sc_bwrap_args=(
    --ro-bind / /
    --tmpfs /home
    --tmpfs /root
    --tmpfs /run/user
    --tmpfs /tmp
    --dir /tmp/home
    --dev /dev
    --proc /proc
    --clearenv
    --tmpfs /run
    --tmpfs /var
    --ro-bind "$repo_root" "$repo_root"
    --ro-bind "$lean_prefix" "$lean_prefix"
    --bind "$work_dir" "$work_dir"
    --tmpfs "$export_dir"
  )
  if [[ -f "$work_dir/challenge.sha256" ]]; then
    sc_bwrap_args+=(--ro-bind "$work_dir/challenge.sha256" "$work_dir/challenge.sha256")
  fi
  local cfg_p cfg_real
  for cfg_p in "${cfg_args[@]}"; do
    if [[ -e "$cfg_p" ]]; then
      cfg_real="$(realpath "$cfg_p")"
      if [[ "$cfg_real" != "$repo_root" && "$cfg_real" != "$repo_root/"* ]]; then
        sc_bwrap_args+=(--ro-bind "$cfg_real" "$cfg_real")
        if [[ "$cfg_p" == /* && "$cfg_p" != "$cfg_real" ]]; then
          sc_bwrap_args+=(--ro-bind "$cfg_p" "$cfg_p")
        fi
      fi
    fi
  done
  sc_bwrap_args+=(
    --setenv PATH "$lean_prefix/bin:/usr/bin:/bin"
    --setenv LEAN_ABORT_ON_PANIC 1
    --setenv HOME /tmp/home
    --setenv TMPDIR /tmp
  )
  if [[ -n "$lean_path" ]]; then
    sc_bwrap_args+=(--setenv LEAN_PATH "$lean_path")
  fi
  local env_var
  for env_var in COMPARATOR_PARALLEL_SHARDS COMPARATOR_RAM_BUDGET_GIB COMPARATOR_JOBS COMPARATOR_SHARD_MODE; do
    if [[ -n "${!env_var:-}" ]]; then
      sc_bwrap_args+=(--setenv "$env_var" "${!env_var}")
    fi
  done
  env -i "$COMPARATOR_BWRAP" \
    "${sc_bwrap_args[@]}" \
    --unshare-all \
    --die-with-parent \
    --new-session \
    --chdir "$repo_root" \
    -- "$lean_prefix/bin/lean" --run "$repo_root/comparator/ShardConfigs.lean" "$@"
}

# 0. Strictly validate input configs via `comparator/ShardConfigs.lean` inside `bwrap` (no `.olean`s
#    loaded yet, invoking `lean --run` directly without evaluating `lakefile.lean`).
targets_json="$(run_shard_configs --validate-targets "${cfg_args[@]}")"
mapfile -t challenge_build_targets < <(python3 "$run_helpers" targets-field "$targets_json" challenge_modules)
mapfile -t solution_build_targets < <(python3 "$run_helpers" targets-field "$targets_json" solution_modules)
[[ ${#challenge_build_targets[@]} -gt 0 ]] || { echo "::error::no challenge_modules resolved" >&2; exit 1; }
[[ ${#solution_build_targets[@]} -gt 0 ]] || { echo "::error::no solution_modules resolved" >&2; exit 1; }

# Merge split `Arm64` (`Arm64/` + `Arm64/Testing/`) and `ProofLib` (`ProofLib/Core/` +
# `ProofLib/Arm64/`) `.olean` trees into `$work_dir/merged_lean_path` (already `--ro-bind`
# mounted inside `run_bwrap_ro`) so `ShardConfigs.lean`, `leanexport`, and `olean-export`
# resolve modules across both halves of each split package root.
merge_split_root() {
  local merged="$1" root="$2"
  shift 2
  python3 "$run_helpers" merge-split-root "$merged" "$root" "$@"
}

raw_lean_path=""
capture_raw_lean_path() {
  raw_lean_path="$(env HOME="$comparator_home" lake env printenv LEAN_PATH)"
}

build_merged_lean_path() {
  local merged="$work_dir/merged_lean_path"
  [[ -n "$raw_lean_path" ]] || { echo "::error::raw_lean_path was not captured before solution build" >&2; exit 1; }
  rm -rf "$merged"
  mkdir -p "$merged"
  merge_split_root "$merged" Arm64 \
    "$repo_root/asm-verify/Arm64/.lake/build/lib/lean" \
    "$repo_root/asm-verify/Arm64/Testing/.lake/build/lib/lean"
  merge_split_root "$merged" ProofLib \
    "$repo_root/asm-verify/ProofLib/Core/.lake/build/lib/lean" \
    "$repo_root/asm-verify/ProofLib/Arm64/.lake/build/lib/lean"
  merge_split_root "$merged" VerifiedLibraries \
    "$repo_root/asm-verify/VerifiedLibraries/Core/.lake/build/lib/lean" \
    "$repo_root/asm-verify/VerifiedLibraries/Arm64/.lake/build/lib/lean"
  lean_path="$merged:$raw_lean_path"
}

# 1. Build ONLY `challenge_module`s FIRST, capture `LEAN_PATH` once before solution build, and
#    immediately export every referenced challenge module via official Lean 4.35 `leanexport`
#    inside read-only `bwrap` BEFORE building any solution modules.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge-build] pre-warming ${challenge_build_targets[*]}..."
env -i "${build_env[@]}" lake build --no-ansi "${challenge_build_targets[@]}"
capture_raw_lean_path
build_merged_lean_path

challenge_plan="$work_dir/challenge_plan.json"
run_shard_configs --challenge-plan --out "$challenge_plan" "${cfg_args[@]}"

mapfile -t chal_rows < <(python3 "$run_helpers" challenge-rows "$challenge_plan")
declare -A chal_mod_to_id=()
declare -A chal_sha256=()
chal_hash_specs=()
: > "$work_dir/challenge.sha256"
for row in "${chal_rows[@]}"; do
  cid="${row%%$'\t'*}"
  cmod="${row#*$'\t'}"
  chal_mod_to_id["$cmod"]="$cid"
  mapfile -t ctargets < <(python3 "$run_helpers" challenge-targets "$challenge_plan" "$cid")
  cndjson="$export_dir/challenge.$cid.ndjson"
  t0=$SECONDS
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] official leanexport $cmod (${#ctargets[@]} root consts) in bwrap..."
  run_bwrap_ro "$COMPARATOR_LEANEXPORT" "$cmod" -- "${ctargets[@]}" > "$cndjson" 2> "$log_dir/challenge.$cid.log"
  chmod 0444 "$cndjson"
  csha="$(python3 "$run_helpers" sha256-file --no-symlinks "$cndjson")"
  chal_sha256["$cid"]="$csha"
  chal_hash_specs+=("${csha}=${cndjson}")
  printf '%s  %s\n' "$csha" "challenge.$cid.ndjson" >> "$work_dir/challenge.sha256"
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] exported in $((SECONDS - t0))s (sha256=${csha:0:16}...)"
done
chmod 0444 "$work_dir/challenge.sha256"

# Record in-memory SHA-256 digests of trusted comparator scripts, input configs, and all workspace
# & dependency lakefiles/manifests/toolchains before running the solution build, so tampering is
# detected fail-closed even if the solution build is unsandboxed.
run_helpers_sha256="$(python3 "$run_helpers" sha256-file "$run_helpers")"
trusted_file_hash_specs=(
  "${run_helpers_sha256}=${run_helpers}"
  "$(python3 "$run_helpers" sha256-file "$repo_root/comparator/run.sh")=$repo_root/comparator/run.sh"
  "$(python3 "$run_helpers" sha256-file "$repo_root/comparator/ShardConfigs.lean")=$repo_root/comparator/ShardConfigs.lean"
)
effective_cfgs=("${cfg_args[@]}")
if [[ ${#effective_cfgs[@]} -eq 0 ]]; then
  effective_cfgs=("$repo_root/comparator/computational.json" "$repo_root/comparator/symbolic.json")
fi
for cfg_p in "${effective_cfgs[@]}"; do
  cfg_sha="$(python3 "$run_helpers" sha256-file "$cfg_p")"
  trusted_file_hash_specs+=("${cfg_sha}=${cfg_p}")
done
mapfile -t workspace_lake_files < <(python3 "$run_helpers" list-workspace-lake-files "$repo_root")
for lf_p in "${workspace_lake_files[@]}"; do
  lf_sha="$(python3 "$run_helpers" sha256-file "$lf_p")"
  trusted_file_hash_specs+=("${lf_sha}=${lf_p}")
done

verify_trusted_files() {
  if command -v sha256sum > /dev/null 2>&1; then
    printf '%s  %s\n' "$run_helpers_sha256" "$run_helpers" | sha256sum --check --status \
      || { echo "::error::comparator/run_helpers.py SHA-256 mismatch" >&2; exit 1; }
  fi
  python3 "$run_helpers" verify-hashes --label "comparator file" "${trusted_file_hash_specs[@]}"
}

verify_challenge_checksums() {
  python3 "$run_helpers" verify-hashes --no-symlinks --label "challenge stream" "${chal_hash_specs[@]}"
}

# 2. Build `solution_module`s (inside `bwrap` by default with `comparator/`, `challenge/`,
#    comparator tools, root Lake config files, and `ComparatorChallenge` `.olean`s read-only and
#    `$log_dir` masked via `--tmpfs`), verify pre-exported challenge & comparator checksums, then
#    compute exact Lean-environment zero-cut shards via `ShardConfigs.lean`.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") solution-build] pre-warming ${solution_build_targets[*]} (sandbox=$solution_build_sandbox)..."
if [[ "$solution_build_sandbox" == "unsandboxed" ]]; then
  env -i "${build_env[@]}" lake build --no-ansi "${solution_build_targets[@]}"
else
  rsb_args=(
    --bwrap "$COMPARATOR_BWRAP"
    --repo-root "$repo_root"
    --lean-prefix "$lean_prefix"
    --log-dir "$log_dir"
    --export-dir "$export_dir"
    --work-dir "$work_dir"
  )
  for ev in "${build_env[@]}"; do
    rsb_args+=(--env "$ev")
  done
  for cfg_p in "${cfg_args[@]}"; do
    rsb_args+=(--cfg "$cfg_p")
  done
  for tpath in "$COMPARATOR_BWRAP" "$COMPARATOR_LEANEXPORT" "${COMPARATOR_OLEAN_EXPORT:-}" "$con_ron_bin" "$nl_fast_bin" "$nanoda_bin" "$lean_paranoid_bin"; do
    if [[ -n "$tpath" ]]; then
      rsb_args+=(--tool "$tpath")
    fi
  done
  python3 "$run_helpers" run-solution-build "${rsb_args[@]}" -- "${solution_build_targets[@]}"
fi

verify_trusted_files
verify_challenge_checksums
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") integrity] verified SHA-256 of ${#chal_hash_specs[@]} pre-exported challenge stream(s) and ${#trusted_file_hash_specs[@]} comparator file(s) after solution build"

build_merged_lean_path

resolved_plan="$work_dir/resolved_plan.json"
run_shard_configs \
  --work-dir "$work_dir" \
  --out-plan "$resolved_plan" \
  --external-kernel "$ext_kernel_mode" \
  --con-ron-bin "$con_ron_bin" \
  --nl-fast-bin "$nl_fast_bin" \
  --nanoda-bin "$nanoda_bin" \
  --lean-paranoid-bin "$lean_paranoid_bin" \
  --nproc "$nproc_count" \
  "${cfg_args[@]}"

mapfile -t shard_ids < <(python3 "$run_helpers" plan-shard-ids "$resolved_plan")
parallel_shards="$(python3 "$run_helpers" plan-field "$resolved_plan" parallel_shards)"
ram_budget_gib="$(python3 "$run_helpers" plan-field "$resolved_plan" ram_budget_gib)"
ext_jobs="$(python3 "$run_helpers" plan-field "$resolved_plan" external_kernel_jobs)"

# Link every shard to its pre-exported challenge stream (exported BEFORE solution build!).
shard_link_specs=()
for sid in "${shard_ids[@]}"; do
  cmod="$(python3 "$run_helpers" shard-field "$resolved_plan" "$sid" challenge_module)"
  cid="${chal_mod_to_id[$cmod]:-}"
  if [[ -z "$cid" || ! -f "$export_dir/challenge.$cid.ndjson" ]]; then
    echo "::error::$sid: missing pre-exported challenge stream for challenge_module '$cmod'" >&2
    exit 1
  fi
  ln -sf "challenge.$cid.ndjson" "$export_dir/$sid.challenge.ndjson"
  shard_link_specs+=("${sid}:${cid}:${chal_sha256[$cid]}")
done

verify_shard_challenge_links() {
  python3 "$run_helpers" verify-challenge-links "$export_dir" "${shard_link_specs[@]}"
}

# Helper: kill all active background workers in an associative map immediately on first failure.
abort_active_workers() {
  local -n _pids_ref="$1"
  local p
  for p in "${!_pids_ref[@]}"; do
    kill -TERM "$p" 2> /dev/null || true
    pkill -TERM -P "$p" 2> /dev/null || true
  done
  for p in "${!_pids_ref[@]}"; do
    wait "$p" 2> /dev/null || true
  done
  _pids_ref=()
}

# 3. Export each zero-cut Solution shard inside read-only `bwrap` (early abort on first failure).
export_par="$parallel_shards"
[[ "$export_par" -le 4 ]] || export_par=4
[[ "$export_par" -le "${#shard_ids[@]}" ]] || export_par="${#shard_ids[@]}"
[[ "$export_par" -ge 1 ]] || export_par=1
per_exp_jobs="$(( export_jobs / export_par ))"
[[ "$per_exp_jobs" -ge 4 ]] || per_exp_jobs=4

declare -A exp_pid_sid=()
failed=0
aborted_reason=""

reap_one_export() {
  local finished_pid="" rc=0
  set +e
  wait -p finished_pid -n "${!exp_pid_sid[@]}"
  rc=$?
  set -e
  if [[ -n "$finished_pid" ]]; then
    local fsid="${exp_pid_sid[$finished_pid]:-unknown}"
    unset 'exp_pid_sid[$finished_pid]'
    if [[ "$rc" -ne 0 ]]; then
      failed=1
      aborted_reason="export failed on shard $fsid (exit $rc)"
    fi
  fi
}

for sid in "${shard_ids[@]}"; do
  while [[ "${#exp_pid_sid[@]}" -ge "$export_par" ]]; do
    reap_one_export
    if [[ "$failed" -ne 0 ]]; then
      echo "::error::early abort during export: $aborted_reason" >&2
      abort_active_workers exp_pid_sid
      break 2
    fi
  done
  (
    smod="$(python3 "$run_helpers" shard-field "$resolved_plan" "$sid" solution_module)"
    mapfile -t stargets < <(python3 "$run_helpers" shard-field "$resolved_plan" "$sid" export_targets)
    sndjson="$export_dir/$sid.solution.ndjson"
    elog="$log_dir/$sid.export.log"

    t_exp0=$SECONDS
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] exporting solution $smod (${#stargets[@]} root consts, exporter=$sol_exporter) in bwrap..."
    if [[ "$sol_exporter" == "olean-export" ]]; then
      oe_args=(-q -j "$per_exp_jobs")
      for c in "${stargets[@]}"; do
        oe_args+=(-c "$c")
      done
      if ! run_bwrap_ro "$COMPARATOR_OLEAN_EXPORT" "${oe_args[@]}" -- "$smod" > "$sndjson" 2> "$elog"; then
        cat "$elog" >&2
        echo "::error::$sid: olean-export failed" >&2
        echo 1 > "$log_dir/$sid.export_rc"
        exit 1
      fi
    else
      if ! run_bwrap_ro "$COMPARATOR_LEANEXPORT" "$smod" -- "${stargets[@]}" > "$sndjson" 2> "$elog"; then
        cat "$elog" >&2
        echo "::error::$sid: leanexport failed" >&2
        echo 1 > "$log_dir/$sid.export_rc"
        exit 1
      fi
    fi

    exp_s="$((SECONDS - t_exp0))"
    echo "$exp_s" > "$log_dir/$sid.export_s"
    ndjson_mb="$(du -m "$sndjson" | awk '{print $1}')"
    echo 0 > "$log_dir/$sid.export_rc"
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] exported ${ndjson_mb} MiB in ${exp_s}s"
  ) &
  exp_pid_sid[$!]="$sid"
done

while [[ "${#exp_pid_sid[@]}" -gt 0 ]]; do
  reap_one_export
  if [[ "$failed" -ne 0 ]]; then
    echo "::error::early abort during export: $aborted_reason" >&2
    abort_active_workers exp_pid_sid
    break
  fi
done

for sid in "${shard_ids[@]}"; do
  if [[ "$failed" -eq 0 && "$(cat "$log_dir/$sid.export_rc" 2> /dev/null || echo 1)" != "0" ]]; then
    failed=1
  fi
done

if [[ "$failed" -eq 0 ]]; then
  verify_trusted_files
  verify_challenge_checksums
  verify_shard_challenge_links
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") integrity] verified SHA-256 of ${#chal_hash_specs[@]} challenge stream(s), ${#shard_link_specs[@]} shard link(s), and ${#trusted_file_hash_specs[@]} comparator file(s) before replay"
fi

# Wrap `COMPARATOR_BWRAP` so each sandboxed kernel runs under `/usr/bin/time -v` inside `bwrap`.
bwrap_timed="$work_dir/bwrap-timed"
{
  echo '#!/usr/bin/env bash'
  echo 'set -euo pipefail'
  printf 'real_bwrap=%q\n' "$COMPARATOR_BWRAP"
  cat <<'EOF'
bwrap_opts=()
cmd_opts=()
seen_sep=0
for arg in "$@"; do
  if [[ "$seen_sep" -eq 1 ]]; then
    cmd_opts+=("$arg")
  elif [[ "$arg" == "--" ]]; then
    seen_sep=1
  else
    bwrap_opts+=("$arg")
  fi
done
if [[ -x /usr/bin/time && "${#cmd_opts[@]}" -gt 0 && "${cmd_opts[0]}" != "/usr/bin/true" ]]; then
  exec "$real_bwrap" "${bwrap_opts[@]}" -- /usr/bin/time -v "${cmd_opts[@]}"
else
  exec "$real_bwrap" "${bwrap_opts[@]}" -- "${cmd_opts[@]}"
fi
EOF
} > "$bwrap_timed"
chmod +x "$bwrap_timed"

# 4a. Fast-fail `con-ron --verified` pre-screen across ALL shards FIRST (when `--kernel=con-ron`),
#     before starting single-threaded official `leanchecker`, aborting immediately on first failure.
prescreen_wall_s=0
if [[ "$failed" -eq 0 ]]; then
  mapfile -t prescreen_rows < <(
    python3 "$run_helpers" schedule-shards --prescreen "$resolved_plan" "$export_dir" "$ram_budget_gib"
  )

  if [[ "${#prescreen_rows[@]}" -gt 0 ]]; then
    t_ps0=$SECONDS
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") pre-screen] running fast con-ron --verified across ${#prescreen_rows[@]} shard(s) BEFORE official leanchecker (parallel_shards=$parallel_shards, ram_budget=${ram_budget_gib}GiB)..."
    declare -A ps_pid_cost=()
    declare -A ps_pid_sid=()
    ps_running_cost=0

    reap_one_prescreen() {
      local finished_pid="" rc=0
      set +e
      wait -p finished_pid -n "${!ps_pid_cost[@]}"
      rc=$?
      set -e
      if [[ -n "$finished_pid" ]]; then
        local fsid="${ps_pid_sid[$finished_pid]:-unknown}"
        ps_running_cost="$(( ps_running_cost - ps_pid_cost[$finished_pid] ))"
        unset 'ps_pid_cost[$finished_pid]'
        unset 'ps_pid_sid[$finished_pid]'
        if [[ "$rc" -ne 0 ]]; then
          failed=1
          aborted_reason="con-ron pre-screen failed on shard $fsid (exit $rc)"
        fi
      fi
    }

    for row in "${prescreen_rows[@]}"; do
      sid="${row%% *}"
      cost="${row#* }"
      while [[ "${#ps_pid_cost[@]}" -ge "$parallel_shards" ]] \
          || { [[ "${#ps_pid_cost[@]}" -gt 0 ]] && [[ "$(( ps_running_cost + cost ))" -gt "$ram_budget_gib" ]]; }; do
        reap_one_prescreen
        if [[ "$failed" -ne 0 ]]; then
          echo "::error::early abort during con-ron pre-screen: $aborted_reason" >&2
          abort_active_workers ps_pid_cost
          break 2
        fi
      done
      (
        t_k0=$SECONDS
        pslog="$log_dir/$sid.prescreen.log"
        sndjson="$export_dir/$sid.solution.ndjson"
        mapfile -t ps_cmd < <(python3 "$run_helpers" shard-field "$resolved_plan" "$sid" prescreen_cmd)
        ps_exe="${ps_cmd[0]}"
        ps_args=("${ps_cmd[@]:1}")
        echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] pre-screen: ${ps_exe##*/} ${ps_args[*]}..."
        set +e
        COMPARATOR_BWRAP="$bwrap_timed" run_bwrap_ro "$ps_exe" "${ps_args[@]}" "$sndjson" > "$pslog" 2>&1
        rc=$?
        set -e
        elapsed="$((SECONDS - t_k0))"
        echo "$rc" > "$log_dir/$sid.prescreen_rc"
        echo "$elapsed" > "$log_dir/$sid.prescreen_s"
        if [[ "$rc" -eq 0 ]]; then
          echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] con-ron --verified PASS in ${elapsed}s"
        else
          cat "$pslog" >&2
          echo "::error::$sid: con-ron --verified FAILED (exit $rc) in ${elapsed}s" >&2
        fi
        exit "$rc"
      ) &
      new_pid=$!
      ps_pid_cost[$new_pid]="$cost"
      ps_pid_sid[$new_pid]="$sid"
      ps_running_cost="$(( ps_running_cost + cost ))"
    done

    while [[ "${#ps_pid_cost[@]}" -gt 0 ]]; do
      reap_one_prescreen
      if [[ "$failed" -ne 0 ]]; then
        echo "::error::early abort during con-ron pre-screen: $aborted_reason" >&2
        abort_active_workers ps_pid_cost
        break
      fi
    done
    prescreen_wall_s="$((SECONDS - t_ps0))"
  fi
fi

# 4b. Run Lean 4.35's built-in `lake comparator` (`Compare.compareAt`, `Axioms.checkAxioms`, and
#     sandboxed official `leanchecker --from-export`) on every shard, largest NDJSON first,
#     aborting immediately on first failure.
official_wall_s=0
if [[ "$failed" -eq 0 ]]; then
  t_off0=$SECONDS
  mapfile -t sched_rows < <(
    python3 "$run_helpers" schedule-shards "$resolved_plan" "$export_dir" "$ram_budget_gib"
  )
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") lake-comparator] running ${#sched_rows[@]} zero-cut shard(s) (parallel_shards=$parallel_shards, ram_budget=${ram_budget_gib}GiB, ext_kernel=$ext_kernel_mode, ext_jobs=$ext_jobs)..."

  declare -A pid_cost=()
  declare -A pid_sid=()
  running_cost=0

  reap_one_scheduled() {
    local finished_pid="" rc=0
    set +e
    wait -p finished_pid -n "${!pid_cost[@]}"
    rc=$?
    set -e
    if [[ -n "$finished_pid" ]]; then
      local fsid="${pid_sid[$finished_pid]:-unknown}"
      running_cost="$(( running_cost - pid_cost[$finished_pid] ))"
      unset 'pid_cost[$finished_pid]'
      unset 'pid_sid[$finished_pid]'
      if [[ "$rc" -ne 0 ]]; then
        failed=1
        aborted_reason="lake comparator failed on shard $fsid (exit $rc)"
      fi
    fi
  }

  for row in "${sched_rows[@]}"; do
    sid="${row%% *}"
    cost="${row#* }"
    while [[ "${#pid_cost[@]}" -ge "$parallel_shards" ]] \
        || { [[ "${#pid_cost[@]}" -gt 0 ]] && [[ "$(( running_cost + cost ))" -gt "$ram_budget_gib" ]]; }; do
      reap_one_scheduled
      if [[ "$failed" -ne 0 ]]; then
        echo "::error::early abort during lake comparator: $aborted_reason" >&2
        abort_active_workers pid_cost
        break 2
      fi
    done
    (
      t_lc0=$SECONDS
      slog="$log_dir/$sid.log"
      rss_file="$log_dir/$sid.proc_rss_kb"
      shard_subpid="$BASHPID"
      python3 "$run_helpers" monitor-rss "$shard_subpid" "$rss_file" &
      mon_pid=$!

      # Run `lake comparator` from an empty working directory (no `lakefile.lean` / `.lake/`) so it
      # never evaluates workspace or dependency lakefiles outside the sandbox.
      comparator_cwd="$work_dir/comparator-cwd"
      mkdir -p "$comparator_cwd"
      set +e
      env HOME="$comparator_home" COMPARATOR_BWRAP="$bwrap_timed" \
        "${timer[@]}" python3 "$run_helpers" run-comparator --cwd "$comparator_cwd" "$sid" "$work_dir/$sid.lake_config.json" "$export_dir/$sid.challenge.ndjson" "$export_dir/$sid.solution.ndjson" 2>&1 | tee "$slog"
      pipe_status=("${PIPESTATUS[@]}")
      rc="${pipe_status[0]}"
      pipe_rc="${pipe_status[1]:-0}"
      kill "$mon_pid" 2> /dev/null || true
      wait "$mon_pid" 2> /dev/null || true
      set -e
      if [[ "$rc" -eq 0 && "$pipe_rc" -ne 0 ]]; then
        rc="$pipe_rc"
      fi
      echo "$rc" > "$log_dir/$sid.rc"
      echo "$((SECONDS - t_lc0))" > "$log_dir/$sid.lake_comparator_s"
      exit "$rc"
    ) &
    new_pid=$!
    pid_cost[$new_pid]="$cost"
    pid_sid[$new_pid]="$sid"
    running_cost="$(( running_cost + cost ))"
  done

  while [[ "${#pid_cost[@]}" -gt 0 ]]; do
    reap_one_scheduled
    if [[ "$failed" -ne 0 ]]; then
      echo "::error::early abort during lake comparator: $aborted_reason" >&2
      abort_active_workers pid_cost
      break
    fi
  done
  official_wall_s="$((SECONDS - t_off0))"
fi

# 5. Re-verify pre-exported challenge stream SHA-256 digests after replay, collect per-shard
#    telemetry, measure exact exported declaration overlap across shards (when >1), and verify
#    verdicts fail-closed.
summary=""
if [[ "$failed" -eq 0 ]]; then
  verify_trusted_files
  verify_challenge_checksums
  verify_shard_challenge_links
  summary="$(python3 "$run_helpers" summarize \
    --solution-build-sandbox "$solution_build_sandbox" \
    "$resolved_plan" "$log_dir" "$export_dir" "$work_dir" \
    "$sandbox_mode" "$prescreen_wall_s" "$official_wall_s" "$((SECONDS - t_suite0))")" || failed=1
fi

# 6. Independent fail-closed completeness check: reads the ACTUAL `<sid>.lake_config.json` files
#    passed to `lake comparator` (not just `resolved_plan.json`) and asserts challenge-module &
#    permitted_axioms rules on default headline runs.
if [[ "$failed" -eq 0 ]]; then
  python3 "$run_helpers" verify-coverage -- \
    "$resolved_plan" "$work_dir" "$is_default_headlines" "${cfg_args[@]}"
fi

if [[ "${COMPARATOR_KEEP_EXPORTS:-0}" != "1" ]]; then
  rm -rf "$export_dir"
fi

total_wall="$((SECONDS - t_suite0))"
echo
echo "$summary"
echo
echo "Sandbox mode: $sandbox_mode (solution build: $solution_build_sandbox)"
echo "Total comparator wall time: ${total_wall}s (con-ron pre-screen: ${prescreen_wall_s}s, lake comparator + official leanchecker: ${official_wall_s}s)"

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo
    echo "### Comparator (\`lake comparator\`, external_kernel=\`$ext_kernel_mode\`, sandbox_mode=\`$sandbox_mode\`, solution_build_sandbox=\`$solution_build_sandbox\`, \`comparator/README.md\`)"
    echo
    echo "$summary"
    echo
    echo "Total wall time: **${total_wall}s** (\`con-ron\` pre-screen: ${prescreen_wall_s}s, \`lake comparator\` + official \`leanchecker\`: ${official_wall_s}s)"
  } >> "$GITHUB_STEP_SUMMARY"
fi

exit "$failed"
