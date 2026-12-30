#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

"""Compile scratch fixtures and run the symbolic specification isolation control suite.

Usage (from repository root or any directory):
    python3 Symbolic/scripts/test_fixtures/symbolic_spec_isolation/run_controls.py \
      --root <WORKTREE> \
      --report-out /tmp/ssi_controls_verbatim.txt

Fixture sources are stored alongside this script as `*.lean.fixture` so repository-wide `.lean`
linters (`check_symbolic_deps.py`, `check_lib_roots.py`, `check_no_axiom_decls.py`, Lake globs)
do not treat synthetic negative controls as tracked library modules. Staging and `.olean`
compilation run in a temporary overlay directory; `<WORKTREE>/.lake` and tracked files are
untouched.
"""
import argparse
import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Callable


FIXTURES_DIR = pathlib.Path(__file__).resolve().parent
SCRIPTS_DIR = FIXTURES_DIR.parents[1]
DEFAULT_REPO = SCRIPTS_DIR.parents[1]


FIXTURE_SOURCES_IN_ORDER = [
    "ScratchFixture/P3Wrapper.lean",
    "ScratchFixture/P3Root.lean",
    "ScratchFixture/P10DeniedMod.lean",
    "ScratchFixture/P10ProofMod.lean",
    "ScratchFixture/P10Root.lean",
    "ScratchFixture/PF5DeniedParent.lean",
    "ScratchFixture/PF5Realizer.lean",
    "ScratchFixture/PF5Caller.lean",
    "ScratchFixture/PRow87DeniedRealizer.lean",
    "ScratchFixture/PRow87CleanRealizer.lean",
    "ScratchFixture/PRow87CallerPureCore.lean",
    "ScratchFixture/PRow87CallerDeniedParent.lean",
    "ScratchFixture/PRow87CallerBadVal.lean",
    "ScratchFixture/PRow87CallerAxiom.lean",
    "ScratchFixture/PRow87CallerUserDecl.lean",
]


def stage_fixture_sources(fixtures_dir: pathlib.Path, tmp_dir: pathlib.Path) -> pathlib.Path:
    """Copy `*.lean.fixture` (or fallback `*.lean`) sources into `tmp_dir / 'fixture_src'`."""
    src_root = tmp_dir / "fixture_src"
    src_root.mkdir(parents=True, exist_ok=True)
    for rel_src in FIXTURE_SOURCES_IN_ORDER:
        cand_fixture = fixtures_dir / f"{rel_src}.fixture"
        cand_lean = fixtures_dir / rel_src
        if cand_fixture.is_file():
            src_file = cand_fixture
        elif cand_lean.is_file():
            src_file = cand_lean
        else:
            raise RuntimeError(f"missing fixture source: {cand_fixture}")
        dst_file = src_root / rel_src
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src_file, dst_file)
    return src_root


_FIXTURE_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\b"
)


def _strip_lean_comments_simple(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments from Lean fixture headers."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            nl = text.find("\n", i)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _compute_fixture_deps(staged_src_dir: pathlib.Path) -> dict[str, set[str]]:
    """Map each staged fixture relative path to its intra-fixture import dependencies."""
    mod_to_rel = {
        rel.removesuffix(".lean").replace("/", "."): rel for rel in FIXTURE_SOURCES_IN_ORDER
    }
    deps: dict[str, set[str]] = {}
    for rel in FIXTURE_SOURCES_IN_ORDER:
        txt = _strip_lean_comments_simple((staged_src_dir / rel).read_text(encoding="utf-8"))
        dep_rels = {
            mod_to_rel[m.group(1)]
            for line in txt.splitlines()
            if (m := _FIXTURE_IMPORT_RE.match(line))
            and m.group(1) in mod_to_rel
            and mod_to_rel[m.group(1)] != rel
        }
        deps[rel] = dep_rels
    return deps


def prepare_overlay_and_compile(
    repo_root: pathlib.Path,
    fixtures_dir: pathlib.Path,
    lean_bin: str,
    lean_path: str,
    merged_arm64: pathlib.Path | None,
    tmp_dir: pathlib.Path,
    max_workers: int = 1,
) -> pathlib.Path:
    """Build an isolated `LEAN_PATH` overlay and compile all `ScratchFixture/*` fixtures into it."""
    staged_src_dir = stage_fixture_sources(fixtures_dir, tmp_dir)
    overlay = tmp_dir / "overlay_lib"
    overlay.mkdir(parents=True, exist_ok=True)

    lp_parts = [str(overlay)]
    if merged_arm64 is not None:
        lp_parts.append(str(merged_arm64))
    lp_parts.append(lean_path)
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lp_parts)
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env.setdefault("LEAN_NUM_THREADS", "2")

    def _compile_one(rel_src: str) -> None:
        src_file = staged_src_dir / rel_src
        out_olean = overlay / pathlib.Path(rel_src).with_suffix(".olean")
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            lean_bin,
            "-R",
            str(staged_src_dir),
            "-o",
            str(out_olean),
            str(src_file),
        ]
        proc = subprocess.run(
            cmd, cwd=str(repo_root), env=env, capture_output=True, text=True, check=False
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"failed compiling fixture {rel_src} (rc={proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )

    if max_workers <= 1:
        for rel_src in FIXTURE_SOURCES_IN_ORDER:
            _compile_one(rel_src)
        return overlay

    deps = _compute_fixture_deps(staged_src_dir)
    pending = list(FIXTURE_SOURCES_IN_ORDER)
    done: set[str] = set()
    in_flight: dict[concurrent.futures.Future[None], str] = {}
    first_err: BaseException | None = None

    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        while pending or in_flight:
            if first_err is None:
                still_pending: list[str] = []
                for rel in pending:
                    if deps[rel] <= done:
                        in_flight[pool.submit(_compile_one, rel)] = rel
                    else:
                        still_pending.append(rel)
                pending = still_pending
            if not in_flight:
                if first_err is not None:
                    break
                raise RuntimeError(f"cyclic fixture imports among: {pending}")
            finished, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in finished:
                rel = in_flight.pop(fut)
                try:
                    fut.result()
                except BaseException as exc:
                    if first_err is None:
                        first_err = exc
                        pending.clear()
                        for other in in_flight:
                            other.cancel()
                else:
                    done.add(rel)
    if first_err is not None:
        raise first_err
    return overlay


class _ControlScheduler:
    """Dependency-aware parallel runner that preserves deterministic registration order."""

    def __init__(self) -> None:
        self._tasks: list[tuple[int, str, str | None, Callable[[], str]]] = []
        self._labels: set[str] = set()

    def add(self, label: str, fn: Callable[[], str], *, after: str | None = None) -> None:
        if label in self._labels:
            raise ValueError(f"duplicate control label: {label}")
        self._labels.add(label)
        self._tasks.append((len(self._tasks), label, after, fn))

    def run(self, max_workers: int) -> list[str]:
        for _, label, after, _ in self._tasks:
            if after is not None and after not in self._labels:
                raise ValueError(f"control {label!r} depends on unknown label {after!r}")
        parents = {after for _, _, after, _ in self._tasks if after is not None}
        pending = sorted(self._tasks, key=lambda t: (0 if t[1] in parents else 1, t[0]))
        blocks: dict[int, str] = {}
        done: set[str] = set()
        if max_workers <= 1:
            while pending:
                progressed = False
                next_pending = []
                for item in pending:
                    idx, label, after, fn = item
                    if after is None or after in done:
                        blocks[idx] = fn()
                        done.add(label)
                        progressed = True
                    else:
                        next_pending.append(item)
                if not progressed:
                    raise RuntimeError(
                        f"cyclic control dependencies among {[t[1] for t in next_pending]}"
                    )
                pending = next_pending
            return [blocks[i] for i in range(len(self._tasks))]

        in_flight: dict[concurrent.futures.Future[str], tuple[int, str]] = {}
        first_err: BaseException | None = None
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            while pending or in_flight:
                if first_err is None:
                    still_pending = []
                    for item in pending:
                        idx, label, after, fn = item
                        if after is None or after in done:
                            in_flight[pool.submit(fn)] = (idx, label)
                        else:
                            still_pending.append(item)
                    pending = still_pending
                if not in_flight:
                    if first_err is not None:
                        break
                    raise RuntimeError(
                        f"cyclic control dependencies among {[t[1] for t in pending]}"
                    )
                finished, _ = concurrent.futures.wait(
                    in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
                )
                for fut in finished:
                    idx, label = in_flight.pop(fut)
                    try:
                        blocks[idx] = fut.result()
                    except BaseException as exc:
                        if first_err is None:
                            first_err = exc
                            pending.clear()
                            for other in in_flight:
                                other.cancel()
                    else:
                        done.add(label)
        if first_err is not None:
            raise first_err
        return [blocks[i] for i in range(len(self._tasks))]


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Run symbolic specification isolation positive and negative controls."
    )
    ap.add_argument("--root", default=str(DEFAULT_REPO), help="Repository/worktree root.")
    ap.add_argument(
        "--scripts-dir",
        default=str(SCRIPTS_DIR),
        help="Directory containing check_symbolic_spec_isolation.py and SymbolicSpecIsolation.lean.",
    )
    ap.add_argument(
        "--report-out",
        default=None,
        help="Optional path to write full verbatim control transcript.",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=None,
        help=(
            "Max parallel worker threads for fixture compilation and control cases "
            "(default: $SSI_CONTROLS_JOBS or min(4, max(1, ncpu // 4)))."
        ),
    )
    args = ap.parse_args()

    if args.jobs is not None:
        jobs = args.jobs
    else:
        env_jobs = os.environ.get("SSI_CONTROLS_JOBS", "").strip()
        if env_jobs:
            try:
                jobs = int(env_jobs)
            except ValueError:
                sys.stderr.write(f"[run-controls] error: invalid SSI_CONTROLS_JOBS={env_jobs!r}\n")
                return 2
        else:
            jobs = min(4, max(1, (os.cpu_count() or 1) // 4))
    if jobs < 1:
        sys.stderr.write(f"[run-controls] error: --jobs must be >= 1, got {jobs}\n")
        return 2

    repo_root = pathlib.Path(args.root).resolve()
    scripts_dir = pathlib.Path(args.scripts_dir).resolve()
    ssi_py = scripts_dir / "check_symbolic_spec_isolation.py"
    sys.path.insert(0, str(scripts_dir))
    import check_symbolic_spec_isolation as ssi  # type: ignore[import-not-found]

    deny_a = scripts_dir / "symbolic_spec_forbidden_modules.txt"
    allow_stmt = repo_root / "Symbolic" / "scripts" / "symbolic_spec_allowed_asmcore_consts.txt"
    if not allow_stmt.is_file():
        allow_stmt = scripts_dir / "symbolic_spec_allowed_asmcore_consts.txt"

    for req in (ssi_py, deny_a, allow_stmt):
        if not req.is_file():
            sys.stderr.write(f"[run-controls] error: required file missing: {req}\n")
            return 2

    deny_args = ["--deny-file", str(deny_a)]
    allow_args = ["--allow-file", str(allow_stmt)]

    lean_bin, lean_path = ssi.query_lake_env(repo_root)
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="ssi_controls_"))
    report_blocks: list[str] = []

    try:
        t0 = time.monotonic()
        merged_arm64 = ssi.build_merged_arm64_dir(repo_root, tmp_dir)
        overlay = prepare_overlay_and_compile(
            repo_root, FIXTURES_DIR, lean_bin, lean_path, merged_arm64, tmp_dir, max_workers=jobs
        )
        compile_s = time.monotonic() - t0
        print(
            f"[run-controls] compiled {len(FIXTURE_SOURCES_IN_ORDER)} fixtures in {compile_s:.2f}s (jobs={jobs})",
            flush=True,
        )
        ssi_lean = scripts_dir / "SymbolicSpecIsolation.lean"
        if ssi_lean.is_file():
            ssi.ensure_compiled_ssi_binary(lean_bin, ssi_lean)

        scheduler = _ControlScheduler()
        print_lock = threading.Lock()

        def run_case(
            label: str,
            cli_args: list[str],
            exp_rc: int,
            must_contain: list[str],
            must_not_contain: list[str] | None = None,
            override_root: pathlib.Path | None = None,
            include_overlay: bool = True,
            after: str | None = None,
            post_check: Callable[[], None] | None = None,
            extra_env: dict[str, str] | None = None,
            disp_cmd_prefix: str = "",
            immediate: bool = False,
        ) -> None:
            def _exec() -> str:
                eff_root = override_root if override_root is not None else repo_root
                cmd = [
                    sys.executable,
                    str(ssi_py),
                    "--root",
                    str(eff_root),
                ]
                if include_overlay:
                    cmd.extend(["--extra-lean-path", str(overlay)])
                cmd.extend(cli_args)
                case_env = os.environ.copy()
                case_env["LEAN_ABORT_ON_PANIC"] = "1"
                if jobs > 1:
                    case_env.setdefault("LEAN_NUM_THREADS", "2")
                if extra_env:
                    case_env.update(extra_env)
                t_case = time.monotonic()
                proc = subprocess.run(
                    cmd, cwd=str(eff_root), env=case_env, capture_output=True, text=True, check=False
                )
                elapsed = time.monotonic() - t_case
                out = proc.stdout
                err = proc.stderr
                combined = out + ("\n" + err if err else "")
                disp_cmd = (
                    f"{disp_cmd_prefix}python3 Symbolic/scripts/check_symbolic_spec_isolation.py "
                    + " ".join(cli_args)
                )
                block = (
                    f"=== CONTROL {label} (expected_rc={exp_rc}, actual_rc={proc.returncode}) ===\n"
                    f"$ {disp_cmd}\n"
                    f"{out.rstrip()}\n"
                    f"[stderr] {err.strip()}\n"
                )
                if proc.returncode != exp_rc:
                    raise RuntimeError(
                        f"{label}: expected rc={exp_rc}, got rc={proc.returncode}\n{combined}"
                    )
                for needle in must_contain:
                    if needle not in combined:
                        raise RuntimeError(
                            f"{label}: missing expected substring {needle!r} in output:\n{combined}"
                        )
                for forbidden in must_not_contain or []:
                    if forbidden in combined:
                        raise RuntimeError(
                            f"{label}: unexpected forbidden substring {forbidden!r} in output:\n{combined}"
                        )
                if post_check is not None:
                    post_check()
                with print_lock:
                    print(f"[run-controls] PASS {label} (rc={proc.returncode}, {elapsed:.1f}s)", flush=True)
                return block

            if immediate:
                report_blocks.append(_exec())
            else:
                scheduler.add(label, _exec, after=after)

        # P1a: Trusted symbolic CLI statement modules pass with exact allow-list closure.
        run_case(
            "P1a_statement_roots_pass",
            [
                *deny_args,
                *allow_args,
                "--all-module-consts",
                "--summary-only",
                "Symbolic.Specifications.Refinement.Statement",
                "--import",
                "Symbolic.Specifications.Security.AsmSecure",
            ],
            0,
            [
                "SUMMARY_STATUS=PASS",
                "SUMMARY_MACHINE_FREE=yes",
                "SUMMARY_ROOTS_FAILING=0",
                "SUMMARY_UNREACHED_ALLOW=0",
            ],
            include_overlay=False,
        )

        # P3: Root referencing Arm64.State through a wrapper fails under the forbidden list.
        run_case(
            "P3_forbidden_via_wrapper_fail",
            [
                *deny_args,
                "--no-allow",
                "ScratchFixture.P3Root",
                "ScratchFixture.P3Root.p3_uses_part_a_via_wrapper",
            ],
            1,
            [
                "SUMMARY_STATUS=FAIL",
                "ScratchFixture.P3Wrapper.WrappedStatePred -> Arm64.State [Arm64.Trusted.Linux.State]",
            ],
        )

        # P10: When `simp` in a proof module realizes `eq_1` for a denied constant, a root that
        # uses `eq_1` fails with `eq_1` attributed to the denied parent's module.
        p10_deny = tmp_dir / "p10_deny.txt"
        p10_deny.write_text("ScratchFixture.P10DeniedMod\n", encoding="utf-8")
        run_case(
            "P10_realized_eq_of_denied_const_fail",
            [
                "--deny-file",
                str(p10_deny),
                "--no-allow",
                "ScratchFixture.P10Root",
                "ScratchFixture.P10Root.p10_uses_realized_eq",
            ],
            1,
            [
                "SUMMARY_STATUS=FAIL",
                "ScratchFixture.P10DeniedMod.secretOffset.eq_1 [ScratchFixture.P10DeniedMod]",
            ],
        )

        # PF5c: Allow-listed realized lemma (`PF5DeniedParent.parentFn.eq_1`) of a denied parent,
        # realized in a module with `Arm64.State` in its proof value, must still taint `PF5Caller`.
        gitlink_sha, _ = ssi.read_repo_engine_gitlink(repo_root)
        pf5_extra_deny = tmp_dir / "pf5_extra_deny.txt"
        pf5_extra_deny.write_text("ScratchFixture.PF5DeniedParent\n", encoding="utf-8")
        pf5_extra_allow = tmp_dir / "pf5_extra_allow.txt"
        pf5_extra_allow.write_text(
            f"# read at engine submodule {gitlink_sha[:12]}\n"
            "ScratchFixture.PF5DeniedParent.parentFn : pf5 allowed denied-module parent\n"
            "ScratchFixture.PF5DeniedParent.parentFn.eq_1 : pf5 allowed realized lemma in candidate mod\n",
            encoding="utf-8",
        )
        run_case(
            "PF5c_allowed_denied_parent_realized_root_mode_fail",
            [
                *deny_args,
                "--deny-file",
                str(pf5_extra_deny),
                *allow_args,
                "--allow-file",
                str(pf5_extra_allow),
                "--subset-allow",
                "ScratchFixture.PF5Caller",
                "ScratchFixture.PF5Caller.pf5_caller",
            ],
            1,
            [
                "MACHINE_FREE=no",
                "ScratchFixture.PF5Caller.pf5_caller -> ScratchFixture.PF5DeniedParent.parentFn.eq_1 -> Arm64.State [Arm64.Trusted.Linux.State]",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        # Parent attribution controls for `_simp_<digits>` declarations (PRow87a–e).
        prow87_extra_deny = tmp_dir / "prow87_extra_deny.txt"
        prow87_extra_deny.write_text("ScratchFixture.PRow87DeniedRealizer\n", encoding="utf-8")
        prow87_deny_args = [*deny_args, "--deny-file", str(prow87_extra_deny)]

        # (a) Core parent with pure value realized in a denied module stays clean.
        run_case(
            "PRow87a_core_parent_pure_root_clean",
            [
                *prow87_deny_args,
                "--no-allow",
                "ScratchFixture.PRow87CallerPureCore",
                "ScratchFixture.PRow87CallerPureCore.prow87_pure_core",
            ],
            0,
            [
                "MACHINE_FREE=yes",
                "SUMMARY_STATUS=PASS",
            ],
        )

        # (b) Denied parent realized in a clean module is tainted.
        run_case(
            "PRow87b_denied_parent_root_fail",
            [
                *prow87_deny_args,
                "--no-allow",
                "ScratchFixture.PRow87CallerDeniedParent",
                "ScratchFixture.PRow87CallerDeniedParent.prow87_denied_parent",
            ],
            1,
            [
                "MACHINE_FREE=no",
                "ScratchFixture.PRow87DeniedRealizer.deniedParentThm._simp_8702 [ScratchFixture.PRow87DeniedRealizer]",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        # (c) Core parent whose value mentions `Arm64.State` is tainted.
        run_case(
            "PRow87c_bad_value_root_fail",
            [
                *prow87_deny_args,
                "--no-allow",
                "ScratchFixture.PRow87CallerBadVal",
                "ScratchFixture.PRow87CallerBadVal.prow87_bad_val",
            ],
            1,
            [
                "MACHINE_FREE=no",
                "Classical.not_not._simp_8703 -> Arm64.State [Arm64.Trusted.Linux.State]",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        # (d) `axiom Classical.not_not._simp_8704` (no declRange, `.axiomInfo`) in a denied module
        # is tainted.
        run_case(
            "PRow87d_axiom_simp_suffix_root_fail",
            [
                *prow87_deny_args,
                "--no-allow",
                "ScratchFixture.PRow87CallerAxiom",
                "ScratchFixture.PRow87CallerAxiom.prow87_axiom",
            ],
            1,
            [
                "MACHINE_FREE=no",
                "Classical.not_not._simp_8704 [ScratchFixture.PRow87DeniedRealizer]",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        # (e) User-written `theorem Nat.add_comm._simp_7` (has declRange) in a denied module is
        # tainted.
        run_case(
            "PRow87e_user_decl_declrange_root_fail",
            [
                *prow87_deny_args,
                "--no-allow",
                "ScratchFixture.PRow87CallerUserDecl",
                "ScratchFixture.PRow87CallerUserDecl.prow87_user_decl",
            ],
            1,
            [
                "MACHINE_FREE=no",
                "Nat.add_comm._simp_7 [ScratchFixture.PRow87DeniedRealizer]",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        # PN5: Lean child timeout sends `SIGKILL` and exits with `rc=2`.
        run_case(
            "PN5_child_timeout_fail",
            [
                *deny_args,
                *allow_args,
                "--subset-allow",
                "--timeout-sec",
                "0.001",
                "--all-module-consts",
                "Symbolic.Specifications.Refinement.Statement",
            ],
            2,
            ["lean child timed out after 0.001s"],
        )

        # PN6: Symlinked native cache directory fails closed (`rc=2`).
        pn6_tmp_parent = tmp_dir / "pn6_tmpdir"
        pn6_tmp_parent.mkdir(parents=True, exist_ok=True)
        pn6_target = tmp_dir / "pn6_real_dir"
        pn6_target.mkdir(parents=True, exist_ok=True)
        os.symlink(pn6_target, pn6_tmp_parent / f"ssi_native_cache_{os.getuid()}")
        run_case(
            "PN6_symlink_native_cache_fail",
            [
                "--deny-file",
                str(deny_a),
                "--no-allow",
                "Init.Core",
                "Bool.true",
            ],
            2,
            ["unsafe native cache directory"],
            include_overlay=False,
            extra_env={"TMPDIR": str(pn6_tmp_parent)},
            disp_cmd_prefix="TMPDIR=<symlinked-cache> ",
        )

        # PN7: Stale forbidden-module pattern fails closed (`rc=1`) before invoking Lean.
        stale_deny = tmp_dir / "pn7_stale_deny.txt"
        stale_deny.write_text("ScratchFixture.DeletedNonexistentModule\n", encoding="utf-8")
        run_case(
            "PN7_stale_deny_pattern_fail",
            [
                "--deny-file",
                str(stale_deny),
                "--no-allow",
                "Init.Core",
                "Bool.true",
            ],
            1,
            [
                "STALE_DENY_PATTERN: ScratchFixture.DeletedNonexistentModule",
                "SUMMARY_STALE_DENY_PATTERNS=1",
                "SUMMARY_STATUS=FAIL",
            ],
        )

        t_cases = time.monotonic()
        report_blocks.extend(scheduler.run(jobs))
        cases_s = time.monotonic() - t_cases
        print(
            f"[run-controls] executed {len(report_blocks)} control cases in {cases_s:.1f}s (jobs={jobs})",
            flush=True,
        )

        full_report = "\n".join(report_blocks)
        if args.report_out:
            out_p = pathlib.Path(args.report_out).resolve()
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(full_report, encoding="utf-8")
            print(f"[run-controls] wrote verbatim report ({len(full_report)} bytes) to {out_p}")
        print("[run-controls] ALL CONTROLS (P1a, P3, P10, PF5c, PRow87a–e, PN5–PN7) PASSED")
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
