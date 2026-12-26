#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

"""Standalone Python helpers for `comparator/run.sh`.

Replaces all inline `python3` heredocs and `-c` snippets in `comparator/run.sh`
with a single importable module so `ProcessPoolExecutor` works reliably across
all Python multiprocessing start methods (`fork`, `forkserver`, and `spawn` on
Python 3.14+ Linux and macOS).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
import multiprocessing
import os
import pathlib
import pty
import re
import select
import shutil
import signal
import subprocess
import sys
import time
from typing import Any, Mapping, Sequence

RE_STR = re.compile(rb'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"([^"\\]*)"\}\}\r?$')
RE_NUM = re.compile(rb'^\{"in":(\d+),"num":\{"pre":(\d+),"(?:i|num)":(\d+)\}\}\r?$')
RE_DECL = re.compile(rb'^\{"(axiom|def|thm|opaque)":\{"name":(\d+),')
NEEDLES = (
    b'\n{"in":',
    b'\n{"thm":',
    b'\n{"def":',
    b'\n{"axiom":',
    b'\n{"opaque":',
    b'\n{"quot":',
    b'\n{"inductive":',
)

RE_INCLUDE_LAKE_FILE = re.compile(r'include_lake_file\s+"([^"]+)"')
WORKSPACE_WALK_SKIP_DIRS = frozenset({".git", "target", "node_modules", "build"})
STD_PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
DEFAULT_CONFIG_PATHS = ("comparator/computational.json", "comparator/symbolic.json")
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
SANDBOX_MASKED_ROOTS = frozenset({"/", "/home", "/root", "/run", "/run/user", "/var", "/tmp", "/dev", "/proc"})
SANDBOX_TMPFS_MASKED_PREFIXES = ("/home", "/root", "/var", "/run")
SANDBOX_RO_ENV_DIRS = (
    "LIBSIGNAL_SRC",
    "ARM64_UPSTREAM_CACHE",
    "RUSTUP_HOME",
    "CARGO_HOME",
    "LLVM_LIBUNWIND_DIR",
    "BV_SMT",
)


def _load_json_file(path: pathlib.Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _find_by_id(items: Sequence[dict[str, Any]], item_id: str, kind: str) -> dict[str, Any]:
    for item in items:
        if item.get("id") == item_id:
            return item
    raise SystemExit(f"comparator/run_helpers.py: unknown {kind} id {item_id!r}")


# ---------------------------------------------------------------------------
# Plan & config extraction helpers
# ---------------------------------------------------------------------------


def extract_targets_field(targets_json: str, field: str) -> list[str]:
    data = json.loads(targets_json)
    values = data[field]
    if not isinstance(values, list):
        raise SystemExit(f"comparator/run_helpers.py: expected list for {field!r}")
    return [str(v) for v in values]


def extract_challenge_rows(challenge_plan_path: pathlib.Path) -> list[str]:
    plan = _load_json_file(challenge_plan_path)
    return [f"{c['id']}\t{c['challenge_module']}" for c in plan["challenges"]]


def extract_challenge_targets(challenge_plan_path: pathlib.Path, cid: str) -> list[str]:
    plan = _load_json_file(challenge_plan_path)
    challenge = _find_by_id(plan["challenges"], cid, "challenge")
    return [str(t) for t in challenge["export_targets"]]


def extract_plan_shard_ids(resolved_plan_path: pathlib.Path) -> list[str]:
    plan = _load_json_file(resolved_plan_path)
    return [str(s["id"]) for s in plan["shards"]]


def extract_plan_field(resolved_plan_path: pathlib.Path, field: str) -> str:
    plan = _load_json_file(resolved_plan_path)
    return str(plan[field])


def extract_shard_field(resolved_plan_path: pathlib.Path, sid: str, field: str) -> list[str]:
    plan = _load_json_file(resolved_plan_path)
    shard = _find_by_id(plan["shards"], sid, "shard")
    if field == "prescreen_cmd":
        ps = shard.get("prescreen_kernel")
        if not isinstance(ps, dict) or "cmd" not in ps:
            raise SystemExit(f"comparator/run_helpers.py: shard {sid!r} has no prescreen_kernel.cmd")
        return [str(arg) for arg in ps["cmd"]]
    val = shard[field]
    if isinstance(val, list):
        return [str(v) for v in val]
    return [str(val)]


# ---------------------------------------------------------------------------
# Split `.olean` root merging
# ---------------------------------------------------------------------------


def merge_split_root(merged: pathlib.Path, root: str, dirs: Sequence[pathlib.Path]) -> None:
    abs_dirs = [os.path.abspath(str(d)) for d in dirs]
    merged_str = str(merged)

    def link_checked(src: str, dst: str, label: str) -> None:
        if os.path.lexists(dst):
            if os.path.realpath(dst) == os.path.realpath(src):
                return
            raise SystemExit(f"comparator/run.sh: multiple halves of `{root}` contain {label}")
        os.symlink(src, dst)

    has_any = False
    for d in abs_dirs:
        if os.path.isdir(os.path.join(d, root)):
            has_any = True
            break
        if os.path.isdir(d) and any(e.startswith(f"{root}.") for e in os.listdir(d)):
            has_any = True
            break

    if not has_any:
        return

    os.makedirs(os.path.join(merged_str, root), exist_ok=True)
    for d in abs_dirs:
        if os.path.isdir(d):
            for name in os.listdir(d):
                if name.startswith(f"{root}."):
                    link_checked(os.path.join(d, name), os.path.join(merged_str, name), name)
        sub_root = os.path.join(d, root)
        if os.path.isdir(sub_root):
            for dirpath, _dirnames, filenames in os.walk(sub_root):
                rel_dir = os.path.relpath(dirpath, sub_root)
                dst_dir = (
                    os.path.join(merged_str, root)
                    if rel_dir == "."
                    else os.path.join(merged_str, root, rel_dir)
                )
                os.makedirs(dst_dir, exist_ok=True)
                for fn in filenames:
                    rel_file = fn if rel_dir == "." else os.path.join(rel_dir, fn)
                    link_checked(os.path.join(dirpath, fn), os.path.join(dst_dir, fn), rel_file)


# ---------------------------------------------------------------------------
# RAM-aware shard scheduling
# ---------------------------------------------------------------------------


def schedule_shards(
    resolved_plan_path: pathlib.Path,
    export_dir: pathlib.Path,
    ram_budget_gib: int,
    *,
    prescreen: bool = False,
) -> list[tuple[str, int]]:
    plan = _load_json_file(resolved_plan_path)
    budget = max(8, int(ram_budget_gib))
    # `con-ron --verified --jobs=8` peaks around ~1.2x-2.0x NDJSON size (lower than
    # single-threaded `leanchecker`'s ~1.4x-2.05x + `LeanExport.parseStream` ~1.35x).
    ram_multiplier = 2.0 if prescreen else 2.2
    rows: list[tuple[int, str, int]] = []
    for shard in plan["shards"]:
        if prescreen and not shard.get("prescreen_kernel"):
            continue
        sid = shard["id"]
        sz_bytes = (export_dir / f"{sid}.solution.ndjson").stat().st_size
        sz_gib = sz_bytes / float(1024**3)
        est_gib = min(budget, max(2, int(math.ceil(sz_gib * ram_multiplier))))
        rows.append((sz_bytes, sid, est_gib))
    rows.sort(reverse=True)
    return [(sid, est_gib) for _, sid, est_gib in rows]


# ---------------------------------------------------------------------------
# Process-tree RSS monitor & PTY-timestamped `lake comparator` runner
# ---------------------------------------------------------------------------


def sample_proc_tree_rss_kb(root_pid: int) -> tuple[int, int]:
    children: dict[int, list[int]] = {}
    rss: dict[int, int] = {}
    try:
        entries = list(os.scandir("/proc"))
    except OSError:
        return 0, 0
    for entry in entries:
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            txt = pathlib.Path(f"/proc/{pid}/status").read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        ppid = 0
        vmrss = 0
        for line in txt.splitlines():
            if line.startswith("PPid:"):
                ppid = int(line.split()[1])
            elif line.startswith("VmRSS:"):
                vmrss = int(line.split()[1])
        children.setdefault(ppid, []).append(pid)
        rss[pid] = vmrss

    stack = [root_pid]
    seen: set[int] = set()
    total = 0
    best = 0
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        r = rss.get(cur, 0)
        total += r
        if r > best:
            best = r
        stack.extend(children.get(cur, ()))
    return total, best


def _write_text_atomic(out_file: pathlib.Path, content: str) -> None:
    tmp_file = out_file.with_name(f".{out_file.name}.tmp.{os.getpid()}")
    try:
        tmp_file.write_text(content, encoding="utf-8")
        os.replace(tmp_file, out_file)
    finally:
        if tmp_file.exists():
            try:
                tmp_file.unlink()
            except OSError:
                pass


def monitor_rss(root_pid: int, out_file: pathlib.Path, interval_s: float = 1.0) -> None:
    stop = False

    def _handle_stop(_signum: int, _frame: Any) -> None:
        nonlocal stop
        stop = True

    signal.signal(signal.SIGTERM, _handle_stop)
    signal.signal(signal.SIGINT, _handle_stop)

    peak_tree_kb = 0
    peak_single_kb = 0
    try:
        while not stop:
            t_kb, s_kb = sample_proc_tree_rss_kb(root_pid)
            if t_kb > peak_tree_kb:
                peak_tree_kb = t_kb
            if s_kb > peak_single_kb:
                peak_single_kb = s_kb
            _write_text_atomic(out_file, f"{peak_tree_kb} {peak_single_kb}\n")
            if stop:
                break
            time.sleep(interval_s)
    except BaseException:
        pass


def run_lake_comparator(
    sid: str,
    cfg: str,
    chal: str,
    sol: str,
    *,
    cwd: pathlib.Path | None = None,
) -> int:
    t0 = time.monotonic()
    cfg_arg = os.path.abspath(cfg) if cwd is not None else cfg
    chal_arg = os.path.abspath(chal) if cwd is not None else chal
    sol_arg = os.path.abspath(sol) if cwd is not None else sol
    popen_kwargs: dict[str, Any] = {
        "stdin": subprocess.DEVNULL,
        "stdout": None,
        "stderr": None,
        "close_fds": True,
    }
    if cwd is not None:
        cwd.mkdir(parents=True, exist_ok=True)
        popen_kwargs["cwd"] = str(cwd)
    mfd, sfd = pty.openpty()
    try:
        popen_kwargs["stdout"] = sfd
        popen_kwargs["stderr"] = sfd
        proc = subprocess.Popen(
            [
                "lake",
                "comparator",
                f"--config={cfg_arg}",
                f"--challenge-from-export={chal_arg}",
                f"--solution-from-export={sol_arg}",
            ],
            **popen_kwargs,
        )
    except BaseException:
        os.close(mfd)
        raise
    finally:
        os.close(sfd)

    buf = b""
    try:
        while True:
            try:
                r, _, _ = select.select([mfd], [], [], 0.25)
            except OSError:
                break
            if r:
                try:
                    chunk = os.read(mfd, 4096)
                except OSError:
                    chunk = b""
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    dt = time.monotonic() - t0
                    sys.stdout.write(
                        f"[{dt:7.2f}s {sid}] " + line.decode("utf-8", "replace").rstrip("\r") + "\n"
                    )
                    sys.stdout.flush()
            elif proc.poll() is not None:
                while select.select([mfd], [], [], 0)[0]:
                    try:
                        chunk = os.read(mfd, 4096)
                    except OSError:
                        break
                    if not chunk:
                        break
                    buf += chunk
                    while b"\n" in buf:
                        line, buf = buf.split(b"\n", 1)
                        dt = time.monotonic() - t0
                        sys.stdout.write(
                            f"[{dt:7.2f}s {sid}] " + line.decode("utf-8", "replace").rstrip("\r") + "\n"
                        )
                        sys.stdout.flush()
                break
        if buf:
            dt = time.monotonic() - t0
            sys.stdout.write(
                f"[{dt:7.2f}s {sid}] " + buf.decode("utf-8", "replace").rstrip("\r") + "\n"
            )
            sys.stdout.flush()
    finally:
        os.close(mfd)
    return proc.wait()


# ---------------------------------------------------------------------------
# Parallel NDJSON declaration scanner & summary renderer
# ---------------------------------------------------------------------------


def _scan_ndjson_chunk(
    args: tuple[str, int, int],
) -> tuple[list[tuple[int, int, str]], list[tuple[str, int | None]], int]:
    """Top-level picklable worker scanning a byte range of an exported NDJSON stream."""
    path_str, start, end = args
    name_defs: list[tuple[int, int, str]] = []
    raw_decls: list[tuple[str, int | None]] = []
    decl_lines = 0
    with open(path_str, "rb") as fh:
        if start > 0:
            fh.seek(start - 1)
            fh.readline()
            actual_start = fh.tell()
        else:
            actual_start = 0
        if actual_start >= end:
            return name_defs, raw_decls, decl_lines
        buf = b"\n" + fh.read(end - actual_start)
        if not buf.endswith(b"\n"):
            buf += fh.readline()

    hits: list[int] = []
    for needle in NEEDLES:
        pos = 0
        while True:
            i = buf.find(needle, pos)
            if i == -1:
                break
            hits.append(i + 1)
            pos = i + len(needle)
    hits.sort()

    for s in hits:
        e = buf.find(b"\n", s)
        raw = buf[s:e] if e != -1 else buf[s:]
        if raw.startswith(b'{"in":'):
            ms = RE_STR.match(raw)
            if ms:
                name_defs.append((int(ms.group(1)), int(ms.group(2)), ms.group(3).decode("utf-8")))
                continue
            mn = RE_NUM.match(raw)
            if mn:
                name_defs.append((int(mn.group(1)), int(mn.group(2)), mn.group(3).decode("ascii")))
                continue
            obj = json.loads(raw)
            idx = obj["in"]
            if "str" in obj:
                name_defs.append((idx, obj["str"]["pre"], obj["str"]["str"]))
            elif "num" in obj:
                v = obj["num"]
                name_defs.append((idx, v["pre"], str(v.get("i", v.get("num", "")))))
        else:
            decl_lines += 1
            md = RE_DECL.match(raw)
            if md:
                raw_decls.append((md.group(1).decode("ascii"), int(md.group(2))))
                continue
            obj = json.loads(raw)
            for k in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
                if k in obj:
                    v = obj[k]
                    if isinstance(v, dict) and isinstance(v.get("name"), int):
                        raw_decls.append((k, v["name"]))
                    elif k == "inductive" and isinstance(v, dict) and "types" in v:
                        for t in v["types"]:
                            raw_decls.append((k, t["name"]))
                    elif k == "quot":
                        raw_decls.append(("quot", None))
                    break
    return name_defs, raw_decls, decl_lines


def _build_ndjson_tasks(path: pathlib.Path, chunk_bytes: int) -> list[tuple[str, int, int]]:
    sz = path.stat().st_size
    if sz == 0:
        return []
    step = max(1, chunk_bytes)
    return [(str(path), off, min(sz, off + step)) for off in range(0, sz, step)]


def scan_ndjson_decls(
    path: pathlib.Path,
    executor: concurrent.futures.Executor | None = None,
    *,
    chunk_mb: int = 32,
    chunk_bytes: int | None = None,
) -> tuple[set[tuple[str, str]], int]:
    """Scan an exported NDJSON stream and return `(decl_set, decl_line_count)`."""
    step = chunk_bytes if chunk_bytes is not None else chunk_mb * 1024 * 1024
    tasks = _build_ndjson_tasks(path, step)
    if not tasks:
        return set(), 0

    results = (
        executor.map(_scan_ndjson_chunk, tasks)
        if executor is not None
        else map(_scan_ndjson_chunk, tasks)
    )

    names: dict[int, str] = {}
    all_raw_decls: list[tuple[str, int | None]] = []
    total_decl_lines = 0
    for name_defs, raw_decls, decl_lines in results:
        total_decl_lines += decl_lines
        for idx, pre, seg in name_defs:
            pstr = names.get(pre, "")
            names[idx] = f"{pstr}.{seg}" if pstr else seg
        all_raw_decls.extend(raw_decls)

    decls: set[tuple[str, str]] = set()
    for k, ni in all_raw_decls:
        if ni is None:
            decls.add((k, k))
        else:
            decls.add((k, names.get(ni, str(ni))))
    return decls, total_decl_lines


def _scan_needed_ndjsons(
    sids: Sequence[str],
    export_dir: pathlib.Path,
    *,
    chunk_mb: int = 32,
    chunk_bytes: int | None = None,
    mp_start_method: str | None = None,
    max_workers: int | None = None,
) -> dict[str, tuple[set[tuple[str, str]], int]]:
    if not sids:
        return {}

    step = chunk_bytes if chunk_bytes is not None else chunk_mb * 1024 * 1024
    total_chunks = sum(
        len(_build_ndjson_tasks(export_dir / f"{sid}.solution.ndjson", step)) for sid in sids
    )
    if total_chunks == 0:
        return {sid: (set(), 0) for sid in sids}

    scan_workers = max_workers if max_workers is not None else min(16, max(2, os.cpu_count() or 2))
    explicit_method = mp_start_method is not None

    if mp_start_method == "sequential" or (not explicit_method and total_chunks <= 1):
        return {
            sid: scan_ndjson_decls(
                export_dir / f"{sid}.solution.ndjson",
                executor=None,
                chunk_mb=chunk_mb,
                chunk_bytes=chunk_bytes,
            )
            for sid in sids
        }

    mp_ctx = multiprocessing.get_context(mp_start_method) if mp_start_method else None
    try:
        with concurrent.futures.ProcessPoolExecutor(
            max_workers=scan_workers, mp_context=mp_ctx
        ) as ex:
            return {
                sid: scan_ndjson_decls(
                    export_dir / f"{sid}.solution.ndjson",
                    executor=ex,
                    chunk_mb=chunk_mb,
                    chunk_bytes=chunk_bytes,
                )
                for sid in sids
            }
    except (PermissionError, OSError):
        if explicit_method:
            raise
        # Restricted sandboxes (e.g. missing `/dev/shm` semaphores) fall back sequentially.
        return {
            sid: scan_ndjson_decls(
                export_dir / f"{sid}.solution.ndjson",
                executor=None,
                chunk_mb=chunk_mb,
                chunk_bytes=chunk_bytes,
            )
            for sid in sids
        }


def summarize_run(
    resolved_plan_path: pathlib.Path,
    log_dir: pathlib.Path,
    export_dir: pathlib.Path,
    work_dir: pathlib.Path,
    sandbox_mode: str,
    prescreen_wall_s: int,
    official_wall_s: int,
    total_wall_s: int,
    *,
    chunk_mb: int = 32,
    chunk_bytes: int | None = None,
    mp_start_method: str | None = None,
    max_workers: int | None = None,
    solution_build_sandbox: str | None = None,
) -> tuple[str, bool]:
    """Collect per-shard telemetry, scan exported NDJSONs, write `timing_summary.json`.

    Returns `(markdown_summary, ok)`.
    """
    plan = _load_json_file(resolved_plan_path)

    need_scan_sids: list[str] = []
    if len(plan["shards"]) >= 2:
        need_scan_sids = [
            sh["id"]
            for sh in plan["shards"]
            if (export_dir / f"{sh['id']}.solution.ndjson").is_file()
        ]
    else:
        for sh in plan["shards"]:
            sid = sh["id"]
            pslog_path = log_dir / f"{sid}.prescreen.log"
            slog_path = log_dir / f"{sid}.log"
            comb = (
                (pslog_path.read_text(encoding="utf-8", errors="replace") if pslog_path.is_file() else "")
                + "\n"
                + (slog_path.read_text(encoding="utf-8", errors="replace") if slog_path.is_file() else "")
            )
            if not re.search(r"con-ron: accepted (\d+) declarations \(--verified\)", comb):
                if (export_dir / f"{sid}.solution.ndjson").is_file():
                    need_scan_sids.append(sid)

    scanned_ndjson = _scan_needed_ndjsons(
        need_scan_sids,
        export_dir,
        chunk_mb=chunk_mb,
        chunk_bytes=chunk_bytes,
        mp_start_method=mp_start_method,
        max_workers=max_workers,
    )

    lines = [
        "| Shard | NDJSON (MiB) | Theorems | Decls | Export (s) | Parse+Cmp (s) | Ext Kernel (s / GiB) | Official `leanchecker` (s / GiB) | Shard Tree RSS (GiB) | Verdict |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    shard_metrics: list[dict[str, Any]] = []
    any_failed = False

    for sh in plan["shards"]:
        sid = sh["id"]
        slog_path = log_dir / f"{sid}.log"
        slog = slog_path.read_text(encoding="utf-8", errors="replace") if slog_path.is_file() else ""
        pslog_path = log_dir / f"{sid}.prescreen.log"
        pslog = pslog_path.read_text(encoding="utf-8", errors="replace") if pslog_path.is_file() else ""
        sol_path = export_dir / f"{sid}.solution.ndjson"
        ndjson_mb = round(sol_path.stat().st_size / (1024 * 1024), 1) if sol_path.is_file() else None
        n_thms = len(sh["theorem_names"])
        req_ext = list(sh.get("expects_external_kernel") or [])
        has_prescreen = sh.get("prescreen_kernel") is not None

        exp_s_txt = (log_dir / f"{sid}.export_s").read_text().strip() if (log_dir / f"{sid}.export_s").is_file() else "?"
        lc_s_txt = (
            (log_dir / f"{sid}.lake_comparator_s").read_text().strip()
            if (log_dir / f"{sid}.lake_comparator_s").is_file()
            else "?"
        )
        rc_txt = (log_dir / f"{sid}.rc").read_text().strip() if (log_dir / f"{sid}.rc").is_file() else "1"
        ps_rc_txt = (
            (log_dir / f"{sid}.prescreen_rc").read_text().strip()
            if (log_dir / f"{sid}.prescreen_rc").is_file()
            else ("0" if not has_prescreen else "1")
        )
        ps_s_txt = (
            (log_dir / f"{sid}.prescreen_s").read_text().strip()
            if (log_dir / f"{sid}.prescreen_s").is_file()
            else None
        )

        m_acc = re.search(r"con-ron: accepted (\d+) declarations \(--verified\)", pslog + "\n" + slog)
        decls = int(m_acc.group(1)) if m_acc else None
        if decls is None and sid in scanned_ndjson:
            decls = scanned_ndjson[sid][1]
        if decls is not None:
            (log_dir / f"{sid}.decls").write_text(f"{decls}\n", encoding="utf-8")

        # Parse per-kernel start/accept timestamps and inner-`bwrap` `/usr/bin/time -v` Max RSS.
        kernel_start: dict[str, float] = {}
        kernel_wall: dict[str, float] = {}
        kernel_rss_kb: dict[str, int] = {}
        first_kernel_ts: float | None = None
        pending_rss_kb: int | None = None
        outer_rss_kb = 0

        for line in slog.splitlines():
            m_ts = re.match(r"^\[\s*([0-9.]+)s\s+\S+\]\s*(.*)$", line)
            if m_ts:
                ts = float(m_ts.group(1))
                body = m_ts.group(2)
                m_run = re.match(r"^Running (.+) kernel on solution$", body)
                if m_run:
                    kname = m_run.group(1)
                    kernel_start[kname] = ts
                    pending_rss_kb = None
                    if first_kernel_ts is None:
                        first_kernel_ts = ts
                    continue
                m_rss_in = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", body)
                if m_rss_in:
                    pending_rss_kb = int(m_rss_in.group(1))
                    continue
                m_ok = re.match(r"^(.+) kernel (accepts|rejected) the solution$", body)
                if m_ok:
                    kname = m_ok.group(1)
                    if kname in kernel_start:
                        kernel_wall[kname] = round(ts - kernel_start[kname], 2)
                    if pending_rss_kb is not None:
                        kernel_rss_kb[kname] = pending_rss_kb
                    pending_rss_kb = None
            else:
                m_rss_out = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", line)
                if m_rss_out:
                    outer_rss_kb = max(outer_rss_kb, int(m_rss_out.group(1)))

        # Parse pre-screen kernel timing & RSS from `<sid>.prescreen.log`.
        ps_rss_kb: int | None = None
        ps_wall_s: float | None = None
        if has_prescreen:
            m_ps_rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", pslog)
            if m_ps_rss:
                ps_rss_kb = int(m_ps_rss.group(1))
            m_ps_el = re.search(r"Elapsed \(wall clock\) time.*?:\s*(?:(\d+):)?(\d+):([0-9.]+)", pslog)
            if m_ps_el:
                hrs = int(m_ps_el.group(1) or 0)
                mins = int(m_ps_el.group(2))
                secs = float(m_ps_el.group(3))
                ps_wall_s = round(hrs * 3600 + mins * 60 + secs, 2)
            elif ps_s_txt is not None and ps_s_txt.isdigit():
                ps_wall_s = float(ps_s_txt)

        proc_tree_kb = 0
        if (log_dir / f"{sid}.proc_rss_kb").is_file():
            parts = (log_dir / f"{sid}.proc_rss_kb").read_text().split()
            if parts:
                proc_tree_kb = int(parts[0])
        all_rss_kbs = [proc_tree_kb, outer_rss_kb] + list(kernel_rss_kb.values())
        if ps_rss_kb is not None:
            all_rss_kbs.append(ps_rss_kb)
        tree_rss_kb = max(all_rss_kbs)
        tree_rss_gib = round(tree_rss_kb / 1048576.0, 2) if tree_rss_kb > 0 else None

        ext_s: float | None = None
        ext_rss_gib: float | None = None
        if has_prescreen:
            ext_s = ps_wall_s
            if ps_rss_kb is not None:
                ext_rss_gib = round(ps_rss_kb / 1048576.0, 2)
        elif req_ext:
            k0 = req_ext[0]
            ext_s = kernel_wall.get(k0)
            if k0 in kernel_rss_kb:
                ext_rss_gib = round(kernel_rss_kb[k0] / 1048576.0, 2)

        off_s = kernel_wall.get("Lean default")
        off_rss_gib = (
            round(kernel_rss_kb["Lean default"] / 1048576.0, 2)
            if "Lean default" in kernel_rss_kb
            else None
        )
        parse_cmp_s = round(first_kernel_ts, 2) if first_kernel_ts is not None else None

        prescreen_ok = (not has_prescreen) or (
            ps_rc_txt == "0" and "con-ron: accepted " in pslog and "(--verified)" in pslog
        )
        lake_ext_req = [] if has_prescreen else req_ext
        shard_ok = (
            prescreen_ok
            and rc_txt == "0"
            and "] Lean default kernel accepts the solution" in slog
            and "] Your solution is okay!" in slog
            and all(f"] {k} kernel accepts the solution" in slog for k in lake_ext_req)
        )

        ext_cell = "-"
        if req_ext:
            ext_cell = f"{ext_s if ext_s is not None else '?'}s / {ext_rss_gib if ext_rss_gib is not None else '?'} GiB"
        off_cell = f"{off_s if off_s is not None else '?'}s / {off_rss_gib if off_rss_gib is not None else '?'} GiB"

        verdict_labels = [f"`{k}`" for k in req_ext] + ["`leanchecker`"]
        if shard_ok:
            (work_dir / f"{sid}.passed").write_text("1\n", encoding="utf-8")
            mode_tag = " [self-comparison benchmark]" if sh.get("is_self_comparison") else ""
            verdict_str = f"PASS ({' + '.join(verdict_labels)}){mode_tag}"
        else:
            any_failed = True
            sys.stderr.write(
                f"::error::{sid}: verification failed (prescreen_rc={ps_rc_txt}, lake_rc={rc_txt}); see {slog_path}\n"
            )
            verdict_str = f"**FAIL (ps={ps_rc_txt}, lc={rc_txt})**"

        lines.append(
            f"| `{sid}` | {ndjson_mb if ndjson_mb is not None else '?'} | {n_thms} | {decls if decls is not None else '?'} "
            f"| {exp_s_txt} | {parse_cmp_s if parse_cmp_s is not None else '?'} | {ext_cell} | {off_cell} "
            f"| {tree_rss_gib if tree_rss_gib is not None else '?'} | {verdict_str} |"
        )
        shard_metrics.append(
            {
                "id": sid,
                "challenge_module": sh["challenge_module"],
                "solution_module": sh["solution_module"],
                "theorems": n_thms,
                "decls": decls,
                "ndjson_mib": ndjson_mb,
                "is_self_comparison": bool(sh.get("is_self_comparison")),
                "export_s": float(exp_s_txt) if exp_s_txt.replace(".", "", 1).isdigit() else None,
                "lake_comparator_s": float(lc_s_txt) if lc_s_txt.replace(".", "", 1).isdigit() else None,
                "parse_and_compare_s": parse_cmp_s,
                "external_kernels": req_ext,
                "ext_kernel_s": ext_s,
                "ext_kernel_rss_gib": ext_rss_gib,
                "official_leanchecker_s": off_s,
                "official_leanchecker_rss_gib": off_rss_gib,
                "shard_tree_rss_gib": tree_rss_gib,
                "ok": shard_ok,
            }
        )

    # Measure exact exported declaration overlap across shards from the pre-scanned NDJSON decl sets.
    decl_overlap: list[dict[str, Any]] = []
    if not any_failed and len(plan["shards"]) >= 2:
        shard_decl_sets = {
            sh["id"]: scanned_ndjson[sh["id"]][0]
            for sh in plan["shards"]
            if sh["id"] in scanned_ndjson
        }
        sids = [sh["id"] for sh in plan["shards"] if sh["id"] in shard_decl_sets]
        for i in range(len(sids)):
            for j in range(i + 1, len(sids)):
                a, b = sids[i], sids[j]
                da, db = shard_decl_sets[a], shard_decl_sets[b]
                inter = len(da & db)
                if inter > 0:
                    decl_overlap.append(
                        {
                            "shard_a": a,
                            "shard_b": b,
                            "shared_decls": inter,
                            "decls_a": len(da),
                            "decls_b": len(db),
                            "pct_a": round(100.0 * inter / max(len(da), 1), 1),
                            "pct_b": round(100.0 * inter / max(len(db), 1), 1),
                        }
                    )

    timing_payload: dict[str, Any] = {
        "sandbox_mode": sandbox_mode,
        "external_kernel_mode": plan["external_kernel_mode"],
        "prescreen_wall_s": prescreen_wall_s,
        "official_wall_s": official_wall_s,
        "total_wall_s": total_wall_s,
        "shards": shard_metrics,
        "module_overlaps": plan.get("overlaps", []),
        "exported_decl_overlaps": decl_overlap,
    }
    if solution_build_sandbox is not None:
        timing_payload["solution_build_sandbox"] = solution_build_sandbox
    (log_dir / "timing_summary.json").write_text(
        json.dumps(timing_payload, indent=2) + "\n",
        encoding="utf-8",
    )
    if decl_overlap:
        lines.append("")
        lines.append("| Shard A | Shard B | Shared Exported Decls |")
        lines.append("| --- | --- | ---: |")
        for o in decl_overlap:
            lines.append(
                f"| `{o['shard_a']}` | `{o['shard_b']}` | {o['shared_decls']} ({o['pct_a']}% of A={o['decls_a']}, {o['pct_b']}% of B={o['decls_b']}) |"
            )

    return "\n".join(lines), not any_failed


# ---------------------------------------------------------------------------
# Fail-closed theorem & definition coverage audit
# ---------------------------------------------------------------------------


def verify_coverage(
    resolved_plan_path: pathlib.Path,
    work_dir: pathlib.Path,
    is_default_headlines: bool,
    cfg_paths: Sequence[str],
) -> tuple[int, int, Any]:
    plan = _load_json_file(resolved_plan_path)
    effective_cfg_paths = list(cfg_paths) if cfg_paths else list(DEFAULT_CONFIG_PATHS)

    passed_by_src: dict[str, list[str]] = {}
    defs_by_src: dict[str, set[str]] = {}
    for sh in plan["shards"]:
        sid = sh["id"]
        if not (work_dir / f"{sid}.passed").is_file():
            raise SystemExit(f"missing pass marker for shard {sid}")
        lake_cfg_path = work_dir / f"{sid}.lake_config.json"
        if not lake_cfg_path.is_file():
            raise SystemExit(f"missing lake_config.json for shard {sid}")
        lake_cfg = _load_json_file(lake_cfg_path)
        if is_default_headlines:
            cmod = lake_cfg.get("challenge_module", "")
            if not cmod.startswith("ComparatorChallenge."):
                raise SystemExit(
                    f"shard {sid}: challenge_module '{cmod}' does not start with 'ComparatorChallenge.'"
                )
            bad_ax = set(lake_cfg.get("permitted_axioms", [])) - STD_PERMITTED_AXIOMS
            if bad_ax:
                raise SystemExit(f"shard {sid}: disallowed permitted_axioms {sorted(bad_ax)}")
        src = sh["source_config"]
        passed_by_src.setdefault(src, []).extend(lake_cfg.get("theorem_names", []))
        if lake_cfg.get("definition_names"):
            defs_by_src.setdefault(src, set()).update(lake_cfg["definition_names"])

    total = 0
    for p in effective_cfg_paths:
        in_cfg = _load_json_file(pathlib.Path(p))
        expected = list(dict.fromkeys(in_cfg["theorem_names"]))
        got_list = passed_by_src.get(p, [])
        if len(got_list) != len(set(got_list)):
            raise SystemExit(f"duplicate theorem coverage across shards for {p}")
        got = set(got_list)
        missing = sorted(set(expected) - got)
        extra = sorted(got - set(expected))
        if missing or extra:
            raise SystemExit(f"theorem coverage mismatch for {p}: missing={missing} extra={extra}")
        exp_defs = set(in_cfg.get("definition_names") or [])
        if exp_defs and not exp_defs.issubset(defs_by_src.get(p, set())):
            raise SystemExit(
                f"missing definition_names coverage for {p}: {sorted(exp_defs - defs_by_src.get(p, set()))}"
            )
        total += len(expected)

    return len(plan["shards"]), total, plan.get("external_kernel_mode")


# ---------------------------------------------------------------------------
# Challenge & comparator artifact SHA-256 integrity checks
# ---------------------------------------------------------------------------


def sha256_file(path: pathlib.Path, *, reject_symlinks: bool = False) -> str:
    """Compute lowercase hex SHA-256 of a regular file, failing closed on errors."""
    if reject_symlinks and path.is_symlink():
        raise SystemExit(f"::error::refusing symlink for integrity-checked file: {path}")
    if not path.is_file():
        raise SystemExit(f"::error::integrity-checked file missing or not a regular file: {path}")
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _parse_hash_spec(spec: str) -> tuple[str, pathlib.Path]:
    expected, sep, path_str = spec.partition("=")
    if not sep or not path_str or not SHA256_HEX_RE.fullmatch(expected):
        raise SystemExit(
            f"::error::invalid checksum specification {spec!r} (expected '<64-hex-sha256>=<path>')"
        )
    return expected, pathlib.Path(path_str)


def verify_file_hashes(
    entries: Sequence[tuple[str, pathlib.Path]],
    *,
    reject_symlinks: bool = False,
    label: str = "file",
) -> None:
    """Verify SHA-256 checksums for all `(expected_sha256, path)` pairs, failing closed."""
    if not entries:
        raise SystemExit(f"::error::no {label} checksum entries provided to verify")
    for expected, path in entries:
        if not SHA256_HEX_RE.fullmatch(expected):
            raise SystemExit(f"::error::invalid expected SHA-256 digest {expected!r} for {path}")
        actual = sha256_file(path, reject_symlinks=reject_symlinks)
        if actual != expected:
            raise SystemExit(
                f"::error::{label} SHA-256 mismatch for {path}: expected {expected}, got {actual}"
            )


def _parse_challenge_link_spec(spec: str) -> tuple[str, str, str]:
    parts = spec.split(":")
    if len(parts) != 3 or not parts[0] or not parts[1] or not SHA256_HEX_RE.fullmatch(parts[2]):
        raise SystemExit(
            f"::error::invalid challenge-link specification {spec!r} (expected '<sid>:<cid>:<64-hex-sha256>')"
        )
    return parts[0], parts[1], parts[2]


def verify_challenge_links(
    export_dir: pathlib.Path,
    shard_links: Sequence[tuple[str, str, str]],
) -> None:
    """Verify every `<sid>.challenge.ndjson` resolves to its pre-exported `challenge.<cid>.ndjson`
    regular file and matches the expected in-memory SHA-256 digest."""
    if not shard_links:
        raise SystemExit("::error::no shard challenge links provided to verify")
    verified_cids: dict[str, str] = {}
    for sid, cid, expected in shard_links:
        if not SHA256_HEX_RE.fullmatch(expected):
            raise SystemExit(
                f"::error::invalid expected SHA-256 digest {expected!r} for shard {sid} challenge {cid}"
            )
        target = export_dir / f"challenge.{cid}.ndjson"
        if cid in verified_cids:
            if verified_cids[cid] != expected:
                raise SystemExit(
                    f"::error::inconsistent expected SHA-256 for challenge {cid}: "
                    f"{verified_cids[cid]} vs {expected}"
                )
        else:
            actual = sha256_file(target, reject_symlinks=True)
            if actual != expected:
                raise SystemExit(
                    f"::error::challenge stream SHA-256 mismatch for {target}: "
                    f"expected {expected}, got {actual}"
                )
            verified_cids[cid] = expected

        link_path = export_dir / f"{sid}.challenge.ndjson"
        if not link_path.exists():
            raise SystemExit(f"::error::missing shard challenge link {link_path}")
        if os.path.realpath(link_path) != os.path.realpath(target):
            raise SystemExit(
                f"::error::shard challenge link {link_path} resolved to {os.path.realpath(link_path)!r}, "
                f"expected {os.path.realpath(target)!r}"
            )


# ---------------------------------------------------------------------------
# Sandboxed solution `lake build` inside `bwrap`
# ---------------------------------------------------------------------------


def _is_within(child: pathlib.Path, parent: pathlib.Path) -> bool:
    return child == parent or parent in child.parents


def _is_masked_root(path: pathlib.Path) -> bool:
    return str(path) in SANDBOX_MASKED_ROOTS


def discover_workspace_lake_files(
    repo_root: pathlib.Path,
) -> tuple[list[pathlib.Path], list[pathlib.Path]]:
    """Discover all workspace & dependency Lake config files and `.lake/config` directories
    inside `repo_root` so the solution build sandbox can mount them read-only and `run.sh`
    can SHA-256-pin every `lakefile.{lean,toml}`, manifest, toolchain, and `include_lake_file`."""
    repo_real = pathlib.Path(os.path.realpath(repo_root))
    pkg_dirs: set[pathlib.Path] = {repo_real}

    def add_pkg_dir(candidate: pathlib.Path) -> None:
        if not candidate.is_dir():
            return
        cand_real = pathlib.Path(os.path.realpath(candidate))
        if _is_within(cand_real, repo_real):
            pkg_dirs.add(cand_real)

    # 1. Manifest-declared path and git packages.
    manifest_path = repo_real / "lake-manifest.json"
    packages_dir = repo_real / ".lake" / "packages"
    if manifest_path.is_file():
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            manifest = {}
        if isinstance(manifest, dict):
            raw_pdir = manifest.get("packagesDir")
            if isinstance(raw_pdir, str) and raw_pdir:
                packages_dir = repo_real / raw_pdir
            for pkg in manifest.get("packages") or ():
                if not isinstance(pkg, dict):
                    continue
                ptype = pkg.get("type")
                if ptype == "path" and isinstance(pkg.get("dir"), str):
                    add_pkg_dir(repo_real / pkg["dir"])
                elif ptype == "git" and isinstance(pkg.get("name"), str):
                    base = packages_dir / pkg["name"]
                    add_pkg_dir(base)
                    sub_dir = pkg.get("subDir")
                    if isinstance(sub_dir, str) and sub_dir:
                        add_pkg_dir(base / sub_dir)

    # 2. Any directories under `.lake/packages/`.
    if packages_dir.is_dir():
        try:
            for entry in packages_dir.iterdir():
                if entry.is_dir():
                    add_pkg_dir(entry)
        except OSError:
            pass

    # 3. Fast bounded walk of `repo_real` (max depth 4, skipping `.lake`, `.git`, `target`, `build`)
    #    to catch any nested or un-manifested path dependencies.
    max_depth = 4
    root_depth = len(repo_real.parts)
    for dirpath, dirnames, filenames in os.walk(repo_real):
        cur = pathlib.Path(dirpath)
        depth = len(cur.parts) - root_depth
        if "lakefile.lean" in filenames or "lakefile.toml" in filenames:
            add_pkg_dir(cur)
        if depth >= max_depth:
            dirnames[:] = []
            continue
        dirnames[:] = [
            d
            for d in dirnames
            if d not in WORKSPACE_WALK_SKIP_DIRS and d != ".lake"
        ]

    ro_files: set[pathlib.Path] = set()
    ro_dirs: set[pathlib.Path] = set()
    lean_files_to_scan: list[pathlib.Path] = []
    scanned_lean: set[pathlib.Path] = set()

    for pdir in sorted(pkg_dirs):
        for fname in ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            fp = pdir / fname
            if fp.is_file():
                fp_real = pathlib.Path(os.path.realpath(fp))
                if _is_within(fp_real, repo_real):
                    ro_files.add(fp_real)
                    if fname == "lakefile.lean":
                        lean_files_to_scan.append(fp_real)
        cfg_dir = pdir / ".lake" / "config"
        if cfg_dir.is_dir():
            cfg_real = pathlib.Path(os.path.realpath(cfg_dir))
            if _is_within(cfg_real, repo_real):
                ro_dirs.add(cfg_real)

    # Transitively collect `include_lake_file "..."` targets referenced by any `lakefile.lean`.
    while lean_files_to_scan:
        cur_lf = lean_files_to_scan.pop()
        if cur_lf in scanned_lean:
            continue
        scanned_lean.add(cur_lf)
        try:
            text = cur_lf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for m in RE_INCLUDE_LAKE_FILE.finditer(text):
            inc = cur_lf.parent / m.group(1)
            if inc.is_file():
                inc_real = pathlib.Path(os.path.realpath(inc))
                if _is_within(inc_real, repo_real) and inc_real not in ro_files:
                    ro_files.add(inc_real)
                    lean_files_to_scan.append(inc_real)

    return sorted(ro_files), sorted(ro_dirs)


def _bwrap_supports_tmp_overlay(bwrap_bin: str, src_dir: pathlib.Path) -> bool:
    """Return True iff `bwrap_bin` supports copy-on-write `--overlay-src` + `--tmp-overlay`
    against `src_dir` in this environment."""
    try:
        probe = subprocess.run(
            [
                bwrap_bin,
                "--ro-bind", "/", "/",
                "--tmpfs", "/tmp",
                "--dev", "/dev",
                "--proc", "/proc",
                "--overlay-src", str(src_dir),
                "--tmp-overlay", "/tmp/overlay-probe",
                "--unshare-all",
                "--", "/usr/bin/true",
            ],
            env={},
            capture_output=True,
            check=False,
        )
    except OSError:
        return False
    return probe.returncode == 0


def _prepare_isolated_lake_cache(host_cache: pathlib.Path, isolated_cache: pathlib.Path) -> None:
    """Populate a disposable copy of `host_cache` (using `cp -a --reflink=auto` when available)
    so Lake can unpack `.ltar` archives and write new artifacts without mutating `host_cache`."""
    if isolated_cache.exists():
        shutil.rmtree(isolated_cache)
    if not host_cache.is_dir():
        isolated_cache.mkdir(parents=True, exist_ok=True)
        return
    isolated_cache.parent.mkdir(parents=True, exist_ok=True)
    cp_bin = shutil.which("cp")
    copied = False
    if cp_bin:
        res = subprocess.run(
            [cp_bin, "-a", "--reflink=auto", str(host_cache), str(isolated_cache)],
            capture_output=True,
            check=False,
        )
        copied = res.returncode == 0
    if not copied:
        if isolated_cache.exists():
            shutil.rmtree(isolated_cache)
        shutil.copytree(host_cache, isolated_cache, symlinks=True)
    # Ensure copied files are user-writable so Lake can manage `.ltar` artifacts and cleanup succeeds.
    for dirpath, _dirnames, filenames in os.walk(isolated_cache):
        try:
            st_d = os.stat(dirpath)
            if not (st_d.st_mode & 0o200):
                os.chmod(dirpath, st_d.st_mode | 0o200)
        except OSError:
            pass
        for fn in filenames:
            fp = os.path.join(dirpath, fn)
            if os.path.islink(fp):
                continue
            try:
                st_f = os.stat(fp)
                if not (st_f.st_mode & 0o200):
                    os.chmod(fp, st_f.st_mode | 0o200)
            except OSError:
                pass


def build_solution_sandbox_cmd(
    *,
    bwrap_bin: str,
    repo_root: pathlib.Path,
    lean_prefix: pathlib.Path,
    log_dir: pathlib.Path,
    export_dir: pathlib.Path,
    work_dir: pathlib.Path,
    build_env: Mapping[str, str],
    targets: Sequence[str],
    cfg_paths: Sequence[str] = (),
    tool_paths: Sequence[str] = (),
    ro_extra_paths: Sequence[str] = (),
    lake_bin: str | None = None,
    solution_cache_dir: pathlib.Path | None = None,
    lake_cache_mode: str = "copy",
) -> list[str]:
    """Build a `bwrap` command line to run solution `lake build` with read-only overlays on
    `comparator/`, `challenge/`, comparator tools, all workspace & dependency Lake config files
    and `.lake/config` directories, pre-built `ComparatorChallenge` artifacts, and isolated host
    `LAKE_CACHE_DIR` (`--tmp-overlay` CoW or read-only host cache + disposable isolated copy),
    plus `--tmpfs` masking over `log_dir` / `export_dir` / `work_dir`."""
    if not targets:
        raise SystemExit("::error::no solution build targets specified")
    if lake_cache_mode not in ("tmp-overlay", "copy"):
        raise SystemExit(f"::error::unsupported lake_cache_mode {lake_cache_mode!r}")

    repo_real = pathlib.Path(os.path.realpath(repo_root))
    lean_real = pathlib.Path(os.path.realpath(lean_prefix))
    log_real = pathlib.Path(os.path.realpath(log_dir))
    export_real = pathlib.Path(os.path.realpath(export_dir))
    work_real = pathlib.Path(os.path.realpath(work_dir))

    cmd: list[str] = [
        bwrap_bin,
        "--ro-bind", "/", "/",
        "--tmpfs", "/home",
        "--tmpfs", "/root",
        "--tmpfs", "/run/user",
        "--tmpfs", "/tmp",
        "--dir", "/tmp/home",
        "--dev", "/dev",
        "--proc", "/proc",
        "--clearenv",
        "--tmpfs", "/run",
        "--tmpfs", "/var",
    ]

    # Writable solution workspace.
    cmd.extend(["--bind", str(repo_real), str(repo_real)])

    # Host `LAKE_CACHE_DIR` is NEVER mounted read-write in the solution sandbox (prevents
    # cross-run cache poisoning of `ComparatorChallenge`/spec artifacts).
    # - `tmp-overlay`: kernel copy-on-write overlay (`--overlay-src` + `--tmp-overlay`) so reads
    #   hit `host_lake_cache_real` zero-copy while all writes go into ephemeral tmpfs.
    # - `copy`: host cache is overlaid read-only (if in-repo) or omitted, and sandbox
    #   `LAKE_CACHE_DIR` points to a disposable isolated copy wiped immediately after exit.
    host_lake_cache_real: pathlib.Path | None = None
    effective_solution_cache: pathlib.Path | None = None
    use_tmp_overlay = False
    raw_cache = build_env.get("LAKE_CACHE_DIR", "").strip()
    if raw_cache:
        cache_path = pathlib.Path(raw_cache)
        if cache_path.is_dir():
            cand = pathlib.Path(os.path.realpath(cache_path))
            if (
                not _is_masked_root(cand)
                and not _is_within(repo_real, cand)
                and not _is_within(cand, log_real)
                and not _is_within(cand, export_real)
                and not _is_within(cand, work_real)
            ):
                host_lake_cache_real = cand
        if lake_cache_mode == "tmp-overlay" and host_lake_cache_real is not None:
            use_tmp_overlay = True
            effective_solution_cache = host_lake_cache_real
        else:
            effective_solution_cache = (
                pathlib.Path(os.path.realpath(solution_cache_dir))
                if solution_cache_dir is not None
                else (repo_real / ".lake" / "comparator-solution-cache")
            )

    # Read-only toolchain & external read-only inputs that may live under tmpfs-masked roots.
    seen_ro: set[str] = set()

    def add_ro_external(path: pathlib.Path) -> None:
        if not path.is_absolute():
            return
        s = str(path)
        if not s or s in seen_ro or _is_masked_root(path) or not path.exists():
            return
        path_real = pathlib.Path(os.path.realpath(path))
        if (
            _is_masked_root(path_real)
            or _is_within(path, repo_real)
            or _is_within(repo_real, path)
            or _is_within(path_real, repo_real)
            or _is_within(repo_real, path_real)
            or _is_within(path, log_real)
            or _is_within(path_real, log_real)
            or _is_within(path, export_real)
            or _is_within(path_real, export_real)
            or _is_within(path, work_real)
            or _is_within(path_real, work_real)
            or (
                host_lake_cache_real is not None
                and (
                    _is_within(path, host_lake_cache_real)
                    or _is_within(host_lake_cache_real, path)
                    or _is_within(path_real, host_lake_cache_real)
                    or _is_within(host_lake_cache_real, path_real)
                )
            )
            or (
                effective_solution_cache is not None
                and (
                    _is_within(path, effective_solution_cache)
                    or _is_within(effective_solution_cache, path)
                    or _is_within(path_real, effective_solution_cache)
                    or _is_within(effective_solution_cache, path_real)
                )
            )
        ):
            return
        seen_ro.add(s)
        cmd.extend(["--ro-bind", s, s])

    add_ro_external(lean_real)
    lean_raw = pathlib.Path(lean_prefix)
    if str(lean_raw) != str(lean_real):
        add_ro_external(lean_raw)

    resolved_lake_bin = lake_bin or str(lean_real / "bin" / "lake")
    lake_bin_real = pathlib.Path(os.path.realpath(resolved_lake_bin))
    add_ro_external(lake_bin_real)
    if str(pathlib.Path(resolved_lake_bin)) != str(lake_bin_real):
        add_ro_external(pathlib.Path(resolved_lake_bin))

    for var in SANDBOX_RO_ENV_DIRS:
        val = build_env.get(var, "").strip()
        if not val:
            continue
        vp = pathlib.Path(val)
        if vp.exists():
            add_ro_external(vp)
            add_ro_external(pathlib.Path(os.path.realpath(vp)))

    zig_val = build_env.get("ZIG", "").strip()
    if zig_val:
        zp = pathlib.Path(zig_val)
        if zp.exists():
            for cand_dir in (zp.parent, pathlib.Path(os.path.realpath(zp)).parent):
                if str(cand_dir) not in ("/usr/bin", "/bin", "/usr/local/bin"):
                    add_ro_external(cand_dir)

    for entry in build_env.get("PATH", "").split(os.pathsep):
        if not entry:
            continue
        ep = pathlib.Path(entry)
        if not ep.is_dir():
            continue
        if any(_is_within(ep, pathlib.Path(pfx)) for pfx in SANDBOX_TMPFS_MASKED_PREFIXES):
            add_ro_external(ep)
            ep_real = pathlib.Path(os.path.realpath(ep))
            if ep_real != ep:
                add_ro_external(ep_real)

    # Read-only toolchain symlinks staged under `.lake/comparator-home/.local/opt/` (e.g.
    # `llvm-22.1.8`, `aarch64-musl-sysroot-22.1.8`, `zig-*`).
    comp_opt_dir = repo_real / ".lake" / "comparator-home" / ".local" / "opt"
    if comp_opt_dir.is_dir():
        try:
            for entry in sorted(comp_opt_dir.iterdir()):
                if entry.exists():
                    add_ro_external(pathlib.Path(os.path.realpath(entry)))
        except OSError:
            pass

    # Security overlays (applied LAST so they always take precedence over writable `--bind`s).
    seen_overlay: set[str] = set()

    def add_ro_overlay(path: pathlib.Path) -> None:
        s = str(path)
        if not s or s in seen_overlay or _is_masked_root(path) or not path.exists():
            return
        seen_overlay.add(s)
        cmd.extend(["--ro-bind", s, s])

    # 1. Comparator scripts/configs/challenges and optional top-level `challenge/` directory.
    add_ro_overlay(repo_real / "comparator")
    add_ro_overlay(repo_real / "challenge")

    # 2. All workspace & dependency Lake configs, manifests, toolchains, `include_lake_file`
    #    targets, and `.lake/config/` directories (prevents lakefile / config trojanization).
    lake_ro_files, lake_ro_dirs = discover_workspace_lake_files(repo_real)
    for fp in lake_ro_files:
        add_ro_overlay(fp)
    for dp in lake_ro_dirs:
        add_ro_overlay(dp)

    # 2b. Isolate host `LAKE_CACHE_DIR`: either CoW `--tmp-overlay` (zero-copy reads, ephemeral
    #     writes) or read-only overlay if inside `repo_root` (in `copy` mode, external host cache
    #     is not mounted at all and the sandbox uses the disposable isolated copy).
    if host_lake_cache_real is not None:
        if use_tmp_overlay:
            cmd.extend(["--overlay-src", str(host_lake_cache_real), "--tmp-overlay", str(host_lake_cache_real)])
        elif _is_within(host_lake_cache_real, repo_real):
            add_ro_overlay(host_lake_cache_real)

    # 3. Comparator tool installations and staged read-only toolchains inside the workspace.
    add_ro_overlay(repo_real / ".lake" / "comparator-tools")
    add_ro_overlay(repo_real / ".lake" / "comparator-home" / ".local" / "opt")
    for tp in tool_paths:
        if not tp:
            continue
        tp_real = pathlib.Path(os.path.realpath(tp))
        if not tp_real.exists():
            continue
        if _is_within(tp_real, repo_real):
            add_ro_overlay(tp_real)

    # 4. Any explicit config files living inside `repo_root` outside `comparator/` and `challenge/`.
    for cp in cfg_paths:
        if not cp:
            continue
        cp_real = pathlib.Path(os.path.realpath(cp))
        if not cp_real.exists():
            continue
        if (
            _is_within(cp_real, repo_real)
            and not _is_within(cp_real, repo_real / "comparator")
            and not _is_within(cp_real, repo_real / "challenge")
        ):
            add_ro_overlay(cp_real)

    # 5. Pre-built `ComparatorChallenge` `.olean` artifacts (unless a solution target builds them).
    builds_challenge = any(
        t == "ComparatorChallenge" or t.startswith("ComparatorChallenge.") for t in targets
    )
    if not builds_challenge:
        lean_lib_dir = repo_real / ".lake" / "build" / "lib" / "lean"
        if lean_lib_dir.is_dir():
            add_ro_overlay(lean_lib_dir / "ComparatorChallenge")
            for child in sorted(lean_lib_dir.glob("ComparatorChallenge.*")):
                add_ro_overlay(child)

    for extra in ro_extra_paths:
        if extra:
            add_ro_overlay(pathlib.Path(os.path.realpath(extra)))

    # 6. Mask `log_dir` (holding pre-exported `challenge.*.ndjson` and `work_dir`) behind an empty
    #    in-memory tmpfs. If `log_dir` somehow encloses `repo_root` or `lean_prefix`, fall back to
    #    masking `export_dir` and `work_dir` individually.
    if (
        not _is_masked_root(log_real)
        and not _is_within(repo_real, log_real)
        and not _is_within(lean_real, log_real)
    ):
        cmd.extend(["--tmpfs", str(log_real)])
    else:
        for d in (export_real, work_real):
            if (
                not _is_masked_root(d)
                and not _is_within(repo_real, d)
                and not _is_within(lean_real, d)
            ):
                cmd.extend(["--tmpfs", str(d)])

    # Sandbox environment variables (`TMPDIR` is always redirected to sandbox-local `/tmp`).
    for k, v in sorted(build_env.items()):
        if k == "TMPDIR":
            continue
        if k == "LAKE_CACHE_DIR" and effective_solution_cache is not None:
            cmd.extend(["--setenv", "LAKE_CACHE_DIR", str(effective_solution_cache)])
        else:
            cmd.extend(["--setenv", k, v])
    cmd.extend(["--setenv", "TMPDIR", "/tmp"])

    cmd.extend(
        [
            "--unshare-all",
            "--die-with-parent",
            "--new-session",
            "--chdir",
            str(repo_real),
            "--",
            resolved_lake_bin,
            "build",
            "--no-ansi",
            *targets,
        ]
    )
    return cmd


def run_solution_build(
    *,
    bwrap_bin: str,
    repo_root: pathlib.Path,
    lean_prefix: pathlib.Path,
    log_dir: pathlib.Path,
    export_dir: pathlib.Path,
    work_dir: pathlib.Path,
    build_env: Mapping[str, str],
    targets: Sequence[str],
    cfg_paths: Sequence[str] = (),
    tool_paths: Sequence[str] = (),
    ro_extra_paths: Sequence[str] = (),
    lake_bin: str | None = None,
    lake_cache_mode: str | None = None,
) -> int:
    """Execute the sandboxed solution `lake build` with a cleared outer environment (`env -i`),
    using CoW `--tmp-overlay` for `LAKE_CACHE_DIR` when supported by `bwrap` and otherwise a
    disposable isolated copy (`cp -a --reflink=auto`) wiped immediately after exit."""
    repo_real = pathlib.Path(os.path.realpath(repo_root))
    isolated_cache: pathlib.Path | None = None
    effective_mode = "copy"
    raw_cache = build_env.get("LAKE_CACHE_DIR", "").strip()
    if raw_cache:
        host_cache = (
            pathlib.Path(os.path.realpath(raw_cache))
            if pathlib.Path(raw_cache).exists()
            else pathlib.Path(raw_cache)
        )
        if lake_cache_mode is not None:
            effective_mode = lake_cache_mode
        elif host_cache.is_dir() and _bwrap_supports_tmp_overlay(bwrap_bin, host_cache):
            effective_mode = "tmp-overlay"
        else:
            effective_mode = "copy"
        if effective_mode == "copy":
            isolated_cache = repo_real / ".lake" / "comparator-solution-cache"
            _prepare_isolated_lake_cache(host_cache, isolated_cache)
    try:
        cmd = build_solution_sandbox_cmd(
            bwrap_bin=bwrap_bin,
            repo_root=repo_root,
            lean_prefix=lean_prefix,
            log_dir=log_dir,
            export_dir=export_dir,
            work_dir=work_dir,
            build_env=build_env,
            targets=targets,
            cfg_paths=cfg_paths,
            tool_paths=tool_paths,
            ro_extra_paths=ro_extra_paths,
            lake_bin=lake_bin,
            solution_cache_dir=isolated_cache,
            lake_cache_mode=effective_mode,
        )
        proc = subprocess.run(cmd, env={}, check=False)
        return proc.returncode
    finally:
        if isolated_cache is not None and isolated_cache.exists():
            shutil.rmtree(isolated_cache, ignore_errors=True)


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Helper subcommands for comparator/run.sh")
    sub = parser.add_subparsers(dest="command", required=True)

    p_tf = sub.add_parser("targets-field", help="Print a JSON list field one item per line")
    p_tf.add_argument("targets_json")
    p_tf.add_argument("field")

    p_msr = sub.add_parser("merge-split-root", help="Symlink-merge split .olean package roots")
    p_msr.add_argument("merged")
    p_msr.add_argument("root")
    p_msr.add_argument("dirs", nargs="*")

    p_cr = sub.add_parser("challenge-rows", help="Print '<id>\\t<challenge_module>' rows")
    p_cr.add_argument("challenge_plan")

    p_ct = sub.add_parser("challenge-targets", help="Print export_targets for a challenge id")
    p_ct.add_argument("challenge_plan")
    p_ct.add_argument("cid")

    p_psi = sub.add_parser("plan-shard-ids", help="Print shard ids from resolved_plan.json")
    p_psi.add_argument("resolved_plan")

    p_pf = sub.add_parser("plan-field", help="Print a top-level scalar field from resolved_plan.json")
    p_pf.add_argument("resolved_plan")
    p_pf.add_argument("field")

    p_sf = sub.add_parser("shard-field", help="Print a shard field or list from resolved_plan.json")
    p_sf.add_argument("resolved_plan")
    p_sf.add_argument("sid")
    p_sf.add_argument("field")

    p_sched = sub.add_parser("schedule-shards", help="Order shards largest-first with RAM estimates")
    p_sched.add_argument("--prescreen", action="store_true")
    p_sched.add_argument("resolved_plan")
    p_sched.add_argument("export_dir")
    p_sched.add_argument("ram_budget_gib", type=int)

    p_mon = sub.add_parser("monitor-rss", help="Poll /proc for peak process-tree RSS")
    p_mon.add_argument("root_pid", type=int)
    p_mon.add_argument("out_file")

    p_run = sub.add_parser("run-comparator", help="Run lake comparator in a PTY with timestamps")
    p_run.add_argument("--cwd", default=None, help="Isolated working directory (without lakefile.lean)")
    p_run.add_argument("sid")
    p_run.add_argument("cfg")
    p_run.add_argument("chal")
    p_run.add_argument("sol")

    p_sum = sub.add_parser("summarize", help="Collect telemetry, scan NDJSONs, render summary")
    p_sum.add_argument(
        "--mp-start-method",
        choices=("fork", "forkserver", "spawn", "sequential"),
        default=None,
        help="Override multiprocessing start method (or use 'sequential')",
    )
    p_sum.add_argument(
        "--chunk-mb",
        type=int,
        default=32,
        help="NDJSON scan chunk size in MiB (default: 32)",
    )
    p_sum.add_argument(
        "--chunk-bytes",
        type=int,
        default=None,
        help="Exact NDJSON scan chunk size in bytes (overrides --chunk-mb; for testing)",
    )
    p_sum.add_argument(
        "--solution-build-sandbox",
        default=None,
        help="Record solution-build sandbox mode in timing_summary.json",
    )
    p_sum.add_argument("resolved_plan")
    p_sum.add_argument("log_dir")
    p_sum.add_argument("export_dir")
    p_sum.add_argument("work_dir")
    p_sum.add_argument("sandbox_mode")
    p_sum.add_argument("prescreen_wall_s", type=int)
    p_sum.add_argument("official_wall_s", type=int)
    p_sum.add_argument("total_wall_s", type=int)

    p_vc = sub.add_parser("verify-coverage", help="Audit theorem and definition coverage fail-closed")
    p_vc.add_argument("resolved_plan")
    p_vc.add_argument("work_dir")
    p_vc.add_argument("is_default_headlines")
    p_vc.add_argument("cfg_paths", nargs="*")

    p_sha = sub.add_parser("sha256-file", help="Print lowercase hex SHA-256 digest of a file")
    p_sha.add_argument("--no-symlinks", action="store_true")
    p_sha.add_argument("path")

    p_vh = sub.add_parser("verify-hashes", help="Verify '<sha256>=<path>' pairs fail-closed")
    p_vh.add_argument("--no-symlinks", action="store_true")
    p_vh.add_argument("--label", default="file")
    p_vh.add_argument("specs", nargs="+")

    p_vcl = sub.add_parser(
        "verify-challenge-links",
        help="Verify shard challenge symlinks and underlying challenge NDJSON SHA-256 digests",
    )
    p_vcl.add_argument("export_dir")
    p_vcl.add_argument("specs", nargs="+")

    p_rsb = sub.add_parser(
        "run-solution-build",
        help="Run solution `lake build` inside a hardened bwrap sandbox",
    )
    p_rsb.add_argument("--bwrap", required=True)
    p_rsb.add_argument("--repo-root", required=True)
    p_rsb.add_argument("--lean-prefix", required=True)
    p_rsb.add_argument("--log-dir", required=True)
    p_rsb.add_argument("--export-dir", required=True)
    p_rsb.add_argument("--work-dir", required=True)
    p_rsb.add_argument("--lake-bin", default=None)
    p_rsb.add_argument("--env", action="append", default=[], dest="env_items")
    p_rsb.add_argument("--cfg", action="append", default=[], dest="cfg_paths")
    p_rsb.add_argument("--tool", action="append", default=[], dest="tool_paths")
    p_rsb.add_argument("--ro-extra", action="append", default=[], dest="ro_extra_paths")
    p_rsb.add_argument("targets", nargs="+")

    p_lwlf = sub.add_parser(
        "list-workspace-lake-files",
        help="List all workspace & dependency lakefiles, manifests, toolchains, and included lake files",
    )
    p_lwlf.add_argument("repo_root")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    cmd = args.command

    if cmd == "targets-field":
        for item in extract_targets_field(args.targets_json, args.field):
            print(item)
        return 0

    if cmd == "merge-split-root":
        merge_split_root(
            pathlib.Path(args.merged),
            args.root,
            [pathlib.Path(d) for d in args.dirs],
        )
        return 0

    if cmd == "challenge-rows":
        for row in extract_challenge_rows(pathlib.Path(args.challenge_plan)):
            print(row)
        return 0

    if cmd == "challenge-targets":
        for target in extract_challenge_targets(pathlib.Path(args.challenge_plan), args.cid):
            print(target)
        return 0

    if cmd == "plan-shard-ids":
        for sid in extract_plan_shard_ids(pathlib.Path(args.resolved_plan)):
            print(sid)
        return 0

    if cmd == "plan-field":
        print(extract_plan_field(pathlib.Path(args.resolved_plan), args.field))
        return 0

    if cmd == "shard-field":
        for item in extract_shard_field(pathlib.Path(args.resolved_plan), args.sid, args.field):
            print(item)
        return 0

    if cmd == "schedule-shards":
        for sid, est_gib in schedule_shards(
            pathlib.Path(args.resolved_plan),
            pathlib.Path(args.export_dir),
            args.ram_budget_gib,
            prescreen=args.prescreen,
        ):
            print(f"{sid} {est_gib}")
        return 0

    if cmd == "monitor-rss":
        monitor_rss(args.root_pid, pathlib.Path(args.out_file))
        return 0

    if cmd == "run-comparator":
        return run_lake_comparator(
            args.sid,
            args.cfg,
            args.chal,
            args.sol,
            cwd=pathlib.Path(args.cwd) if args.cwd else None,
        )

    if cmd == "summarize":
        summary, ok = summarize_run(
            pathlib.Path(args.resolved_plan),
            pathlib.Path(args.log_dir),
            pathlib.Path(args.export_dir),
            pathlib.Path(args.work_dir),
            args.sandbox_mode,
            args.prescreen_wall_s,
            args.official_wall_s,
            args.total_wall_s,
            chunk_mb=args.chunk_mb,
            chunk_bytes=args.chunk_bytes,
            mp_start_method=args.mp_start_method,
            solution_build_sandbox=args.solution_build_sandbox,
        )
        print(summary)
        return 0 if ok else 1

    if cmd == "verify-coverage":
        n_shards, total, ext_mode = verify_coverage(
            pathlib.Path(args.resolved_plan),
            pathlib.Path(args.work_dir),
            args.is_default_headlines == "1",
            args.cfg_paths,
        )
        print(
            f"Verified 100% theorem coverage across {n_shards} zero-cut lake comparator shard(s) "
            f"({total} theorem(s), external_kernel={ext_mode})."
        )
        print("Your solution is okay!")
        return 0

    if cmd == "sha256-file":
        print(sha256_file(pathlib.Path(args.path), reject_symlinks=args.no_symlinks))
        return 0

    if cmd == "verify-hashes":
        entries = [_parse_hash_spec(spec) for spec in args.specs]
        verify_file_hashes(entries, reject_symlinks=args.no_symlinks, label=args.label)
        return 0

    if cmd == "verify-challenge-links":
        links = [_parse_challenge_link_spec(spec) for spec in args.specs]
        verify_challenge_links(pathlib.Path(args.export_dir), links)
        return 0

    if cmd == "run-solution-build":
        env_map: dict[str, str] = {}
        for item in args.env_items:
            k, sep, v = item.partition("=")
            if not sep or not k:
                raise SystemExit(f"::error::invalid --env entry {item!r} (expected KEY=VALUE)")
            env_map[k] = v
        return run_solution_build(
            bwrap_bin=args.bwrap,
            repo_root=pathlib.Path(args.repo_root),
            lean_prefix=pathlib.Path(args.lean_prefix),
            log_dir=pathlib.Path(args.log_dir),
            export_dir=pathlib.Path(args.export_dir),
            work_dir=pathlib.Path(args.work_dir),
            build_env=env_map,
            targets=args.targets,
            cfg_paths=args.cfg_paths,
            tool_paths=args.tool_paths,
            ro_extra_paths=args.ro_extra_paths,
            lake_bin=args.lake_bin,
        )

    if cmd == "list-workspace-lake-files":
        ro_files, _ = discover_workspace_lake_files(pathlib.Path(args.repo_root))
        for fp in ro_files:
            print(fp)
        return 0

    raise AssertionError(f"unhandled command: {cmd}")


if __name__ == "__main__":
    sys.exit(main())
