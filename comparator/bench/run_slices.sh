#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Reproducible slice check & replay benchmark (`comparator/bench/`).
#
# Modes:
#   comparator/bench/run_slices.sh --ci              # ShardConfigs unit-test + S1 (challenge-checked) + S4 (self-comparison benchmark)
#   comparator/bench/run_slices.sh --all             # ShardConfigs unit-test + S1 + S4 + S3 (self-comparison benchmark)
#   comparator/bench/run_slices.sh SLICE.json ...    # explicit slice config(s)
#
# Note on slice roles:
#   - `s1_sym_model.json` compares 10 real symbolic headline theorems against
#     `ComparatorChallenge.Symbolic.ModelSecurity` (challenge-checked statement fidelity + kernel replay).
#   - `s4_arm64_sha256.json` and `s3_arm64_mlkem.json` set `challenge_module == solution_module`
#     deliberately: they are self-comparison replay-speed benchmarks for ARM64 crypto proofs, NOT
#     statement-fidelity checks.
#
# Every slice runs `comparator/run.sh` (`bwrap`-sandboxed official `leanexport` on
# `challenge_module` + `olean-export` on `solution_module` + `con-ron --verified` pre-screen +
# Lean 4.35's `lake comparator` with official `leanchecker`), followed by an `nl-fast` replay check.

set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)"
cd "$repo_root"

: "${COMPARATOR_BWRAP:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_LEANEXPORT:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_OLEAN_EXPORT:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_CON_RON:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_NANO_LEAN:?run comparator/install-tools.sh and source its env file}"

lake env lean --run "$repo_root/comparator/ShardConfigs.lean" --unit-test

slices=()
if [[ $# -eq 0 || "${1:-}" == "--ci" ]]; then
  slices=(
    "comparator/bench/s1_sym_model.json"
    "comparator/bench/s4_arm64_sha256.json"
  )
elif [[ "${1:-}" == "--all" ]]; then
  slices=(
    "comparator/bench/s1_sym_model.json"
    "comparator/bench/s4_arm64_sha256.json"
    "comparator/bench/s3_arm64_mlkem.json"
  )
else
  slices=("$@")
fi

log_dir="${COMPARATOR_SLICE_LOG_DIR:-$(mktemp -d "${TMPDIR:-/var/tmp}/comparator-slices.XXXXXX")}"
mkdir -p "$log_dir"
lean_prefix="$(lean --print-prefix)"
export PATH="$lean_prefix/bin:$PATH"
ulimit -S -s 1048576 2> /dev/null || ulimit -S -s 524288 2> /dev/null || true

table="| Slice | Mode | Decls | Export (s) | Parse+Cmp (s) | con-ron (s / GiB) | Official leanchecker (s / GiB) | nl-fast (s / GiB) | Verdict |"$'\n'
table+="| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |"

for cfg in "${slices[@]}"; do
  read -r sid mode_label < <(python3 - "$cfg" <<'PY'
import json, pathlib, re, sys
p = pathlib.Path(sys.argv[1])
d = json.loads(p.read_text(encoding="utf-8"))
s = d.get("slice_id") or p.stem
sid = re.sub(r"[^A-Za-z0-9_]+", "_", s).strip("_")
mode = "self-comparison_benchmark" if d.get("challenge_module") == d.get("solution_module") else "challenge-checked"
print(f"{sid} {mode}")
PY
)
  mode_pretty="${mode_label//_/ }"
  sdir="$log_dir/$sid"
  mkdir -p "$sdir"

  t_run0=$SECONDS
  COMPARATOR_LOG_DIR="$sdir/run" COMPARATOR_KEEP_EXPORTS=1 "$repo_root/comparator/run.sh" --kernel=con-ron "$cfg"
  exp_s="$(cat "$sdir/run/$sid.export_s" 2> /dev/null || echo "$((SECONDS - t_run0))")"
  ndjson="$sdir/run/exports/$sid.solution.ndjson"
  decls="$(cat "$sdir/run/$sid.decls" 2> /dev/null || echo "?")"

  read -r parse_s cr_cell lc_cell < <(python3 - "$sdir/run/timing_summary.json" "$sid" <<'PY'
import json, pathlib, sys
p = pathlib.Path(sys.argv[1])
sid = sys.argv[2]
if not p.is_file():
    print("? ? ?")
    sys.exit(0)
rows = json.loads(p.read_text(encoding="utf-8")).get("shards", [])
r = next((x for x in rows if x.get("id") == sid), rows[0] if rows else {})
ps = f"{r['parse_and_compare_s']}s" if r.get("parse_and_compare_s") is not None else "?"
cr_rss = r["ext_kernel_rss_gib"] if r.get("ext_kernel_rss_gib") is not None else "?"
lc_rss = r["official_leanchecker_rss_gib"] if r.get("official_leanchecker_rss_gib") is not None else "?"
cr = f"{r['ext_kernel_s']}s/{cr_rss}GiB" if r.get("ext_kernel_s") is not None else "-"
lc = f"{r['official_leanchecker_s']}s/{lc_rss}GiB" if r.get("official_leanchecker_s") is not None else "?"
print(f"{ps} {cr} {lc}")
PY
  )

  t2=$SECONDS
  nl_time_log="$sdir/nl_fast.time"
  if [[ -x /usr/bin/time ]]; then
    /usr/bin/time -v -o "$nl_time_log" "$COMPARATOR_NANO_LEAN" -q --fallback --no-cache --import-threads 4 "$ndjson" | tee "$sdir/nl_fast.out"
  else
    "$COMPARATOR_NANO_LEAN" -q --fallback --no-cache --import-threads 4 "$ndjson" | tee "$sdir/nl_fast.out"
  fi
  nl_s="$((SECONDS - t2))"
  nl_rss="$(awk -F': ' '/Maximum resident set size/ { printf "%.2fGiB", $2 / 1048576 }' "$nl_time_log" 2> /dev/null || true)"
  nl_cell="${nl_s}s/${nl_rss:-?}"
  if [[ "${COMPARATOR_KEEP_EXPORTS:-0}" != "1" ]]; then
    rm -rf "$sdir/run/exports"
  fi

  table+=$'\n'"| \`$cfg\` | $mode_pretty | $decls | ${exp_s}s | $parse_s | $cr_cell | $lc_cell | $nl_cell | PASS |"
done

echo
echo "$table"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo
    echo "### Comparator Slices (\`lake comparator\` + \`comparator/bench/\`, sandbox_mode=\`${COMPARATOR_SANDBOX_MODE:-unknown}\`)"
    echo
    echo "$table"
  } >> "$GITHUB_STEP_SUMMARY"
fi
