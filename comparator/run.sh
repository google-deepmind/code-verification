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
#     1. Unsandboxed `lake build` of challenge modules FIRST, followed immediately by official Lean 4.35
#        `leanexport` of `ComparatorChallenge.*` inside a read-only `bwrap` sandbox BEFORE building any
#        solution modules.
#     2. Unsandboxed `lake build` of solution modules, Lean `.olean`-based sharding (`ShardConfigs.lean`),
#        and solution NDJSON export inside a read-only `bwrap` sandbox (`olean-export` by default;
#        official `leanexport` via `COMPARATOR_SOLUTION_EXPORTER=leanexport`).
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

# Resolve Lake build concurrency via the bundled engine policy (present in both internal and
# public exports), preserving caller-configured `LAKE_JOBS`/`LEAN_JOBS`/`LEAN_NUM_THREADS` if
# the policy script is unavailable.
lean_num_threads=""
if [[ -r "$repo_root/arm64-semantics/scripts/lean-mem-policy" ]]; then
  lean_num_threads="$(sh "$repo_root/arm64-semantics/scripts/lean-mem-policy" --jobs 2>/dev/null || true)"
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
for var in LEAN_MAX_MEM_MB LAKE_CACHE_DIR CI GITHUB_ACTIONS ZIG LIBSIGNAL_SRC LIBSIGNAL_NO_CLONE ARM64_UPSTREAM_CACHE RUSTUP_HOME CARGO_HOME TMPDIR; do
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

echo "comparator: starting (stack $(ulimit -s) KiB, kernel $(uname -r), sandbox_mode=$sandbox_mode, external_kernel=$ext_kernel_mode, exporter=$sol_exporter, logs in $log_dir)"

# 0. Strictly validate input configs via `comparator/ShardConfigs.lean` (no `.olean`s loaded yet).
targets_json="$(env HOME="$comparator_home" lake env lean --run "$repo_root/comparator/ShardConfigs.lean" --validate-targets "${cfg_args[@]}")"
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

build_merged_lean_path() {
  local raw_lp merged="$work_dir/merged_lean_path"
  raw_lp="$(env HOME="$comparator_home" lake env printenv LEAN_PATH)"
  rm -rf "$merged"
  mkdir -p "$merged"
  merge_split_root "$merged" Arm64 \
    "$repo_root/arm64-semantics/Arm64/.lake/build/lib/lean" \
    "$repo_root/arm64-semantics/Arm64/Testing/.lake/build/lib/lean"
  merge_split_root "$merged" ProofLib \
    "$repo_root/arm64-semantics/ProofLib/Core/.lake/build/lib/lean" \
    "$repo_root/arm64-semantics/ProofLib/Arm64/.lake/build/lib/lean"
  lean_path="$merged:$raw_lp"
}

run_shard_configs() {
  env HOME="$comparator_home" COMPARATOR_MERGED_LEAN_PATH="$lean_path" \
    lake env bash -c 'LEAN_PATH="$COMPARATOR_MERGED_LEAN_PATH" exec lean --run "$@"' \
    comparator-shard-configs "$repo_root/comparator/ShardConfigs.lean" "$@"
}

# 1. Build ONLY `challenge_module`s FIRST, then immediately export every referenced challenge module
#    via official Lean 4.35 `leanexport` inside read-only `bwrap` BEFORE building any solution modules.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge-build] pre-warming ${challenge_build_targets[*]}..."
env -i "${build_env[@]}" lake build --no-ansi "${challenge_build_targets[@]}"
build_merged_lean_path

challenge_plan="$work_dir/challenge_plan.json"
run_shard_configs --challenge-plan --out "$challenge_plan" "${cfg_args[@]}"

mapfile -t chal_rows < <(python3 "$run_helpers" challenge-rows "$challenge_plan")
declare -A chal_mod_to_id=()
for row in "${chal_rows[@]}"; do
  cid="${row%%$'\t'*}"
  cmod="${row#*$'\t'}"
  chal_mod_to_id["$cmod"]="$cid"
  mapfile -t ctargets < <(python3 "$run_helpers" challenge-targets "$challenge_plan" "$cid")
  cndjson="$export_dir/challenge.$cid.ndjson"
  t0=$SECONDS
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] official leanexport $cmod (${#ctargets[@]} root consts) in bwrap..."
  run_bwrap_ro "$COMPARATOR_LEANEXPORT" "$cmod" -- "${ctargets[@]}" > "$cndjson" 2> "$log_dir/challenge.$cid.log"
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] exported in $((SECONDS - t0))s"
done

# 2. Build `solution_module`s and compute exact Lean-environment zero-cut shards via `ShardConfigs.lean`.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") solution-build] pre-warming ${solution_build_targets[*]}..."
env -i "${build_env[@]}" lake build --no-ansi "${solution_build_targets[@]}"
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
for sid in "${shard_ids[@]}"; do
  cmod="$(python3 "$run_helpers" shard-field "$resolved_plan" "$sid" challenge_module)"
  cid="${chal_mod_to_id[$cmod]:-}"
  if [[ -z "$cid" || ! -f "$export_dir/challenge.$cid.ndjson" ]]; then
    echo "::error::$sid: missing pre-exported challenge stream for challenge_module '$cmod'" >&2
    exit 1
  fi
  ln -sf "challenge.$cid.ndjson" "$export_dir/$sid.challenge.ndjson"
done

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

      set +e
      env HOME="$comparator_home" COMPARATOR_BWRAP="$bwrap_timed" \
        "${timer[@]}" python3 "$run_helpers" run-comparator "$sid" "$work_dir/$sid.lake_config.json" "$export_dir/$sid.challenge.ndjson" "$export_dir/$sid.solution.ndjson" 2>&1 | tee "$slog"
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

# 5. Collect per-shard telemetry, measure exact exported declaration overlap across shards (when >1),
#    and verify verdicts fail-closed.
summary=""
if [[ "$failed" -eq 0 ]]; then
  summary="$(python3 "$run_helpers" summarize \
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
echo "Sandbox mode: $sandbox_mode"
echo "Total comparator wall time: ${total_wall}s (con-ron pre-screen: ${prescreen_wall_s}s, lake comparator + official leanchecker: ${official_wall_s}s)"

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo
    echo "### Comparator (\`lake comparator\`, external_kernel=\`$ext_kernel_mode\`, sandbox_mode=\`$sandbox_mode\`, \`comparator/README.md\`)"
    echo
    echo "$summary"
    echo
    echo "Total wall time: **${total_wall}s** (\`con-ron\` pre-screen: ${prescreen_wall_s}s, \`lake comparator\` + official \`leanchecker\`: ${official_wall_s}s)"
  } >> "$GITHUB_STEP_SUMMARY"
fi

exit "$failed"
