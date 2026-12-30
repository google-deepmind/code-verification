#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

"""Transitive constant-cone symbolic specification isolation checker.

Usage (from any directory):
    # 1. Audit the symbolic CLI statement modules against
    #    Symbolic/scripts/symbolic_spec_allowed_asmcore_consts.txt:
    Symbolic/scripts/check_symbolic_spec_isolation.py --root <WORKTREE> --gate \\
      --all-module-consts --summary-only \\
      Symbolic.Specifications.Refinement.Statement \\
      --import Symbolic.Specifications.Security.AsmSecure

    # 2. Fast git/Python allowlist pin and forbidden-module staleness gate:
    Symbolic/scripts/check_symbolic_spec_isolation.py --root <WORKTREE> --gate --check-pins-only

    # 3. Run pure-Python pin + staleness self-tests:
    Symbolic/scripts/check_symbolic_spec_isolation.py --pin-self-test

    # 4. Run full self-tests (requires compiled Lean environment):
    Symbolic/scripts/check_symbolic_spec_isolation.py --root <WORKTREE> --self-test

Exit codes:
  0  Clean (`MACHINE_FREE=yes`, pins `PASS`, `STALE_DENY_PATTERNS=0`, `UNREACHED_ALLOW=0`).
  1  Violation (`MACHINE_FREE=no`, stale forbidden-module pattern, stale allow-list entry,
     or engine/blob/gate pin mismatch).
  2  Usage, I/O, missing header pin, missing required tag, wildcard/module/prefix allow entry,
     malformed deny pattern, missing `.olean`, or missing constant error.
"""
import argparse
import contextlib
import fcntl
import hashlib
import io
import os
import pathlib
import posixpath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
SCRIPT_REPO = SCRIPT_DIR.parents[1]

DEFAULT_DENY_FILENAME = "symbolic_spec_forbidden_modules.txt"
DEFAULT_ALLOW_FILENAME = "symbolic_spec_allowed_asmcore_consts.txt"

PRODUCTION_PIN_ALLOW_FILENAMES: tuple[str, ...] = (
    DEFAULT_ALLOW_FILENAME,
)

GK_CONTROL_CHOICES = [
    "neg1",
    "neg1-standin",
    "neg2",
    "neg3",
    "neg3-bug-demo",
    "neg4",
    "neg5",
    "neg5b",
    "arch1",
    "arch2",
    "arch3",
]

ENGINE_PIN_PATTERNS = (
    re.compile(r"(?i)\bengine[\s_-]*pin\s*[:=@]\s*([0-9a-f]{7,40})\b"),
    re.compile(
        r"(?i)\bpinned\s+engine(?:\s+submodule|\s+commit)?\s*"
        r"(?:[:=@]|(?:asm-verify|arm64-semantics)\s*@\s*)?\s*([0-9a-f]{7,40})\b"
    ),
    re.compile(
        r"(?i)\bengine\s+submodule(?:\s+commit|\s+pin)?\s*(?:[:=@]\s*|\s+)([0-9a-f]{7,40})\b"
    ),
    re.compile(
        r"(?i)\b(?:asm-verify|arm64-semantics)\s*(?:@|==|=|:|\s+at\s+|\s+commit\s+)\s*([0-9a-f]{7,40})\b"
    ),
)

BLOB_PIN_RE = re.compile(
    r"^#\s*blob-pin\s*:\s*([^\s=#]+)\s*=\s*([0-9a-fA-F]{7,40})\s*$"
)
REQUIRE_TAG_RE = re.compile(
    r"^#\s*require-tag\s*:\s*(\S+)\s*$"
)

GITLINK_RE = re.compile(r"^160000\s+commit\s+([0-9a-f]{40})\tasm-verify$")

SKIP_TOP_DIRS = {
    ".agents",
    ".git",
    ".github",
    ".lake",
    ".skills",
    ".sym-logs",
    "asm-verify",
    "docs",
    "scripts",
    "third_party",
}

ENGINE_OWNED_TOP_PREFIXES: tuple[str, ...] = (
    "Arm64",
    "AsmCore",
    "ProofLib",
    "VerifiedLibraries",
)


def resolve_default_asset(repo_root: pathlib.Path, filename: str) -> pathlib.Path:
    """Prefer `<repo_root>/Symbolic/scripts/<filename>` when present, else `<SCRIPT_DIR>/<filename>`."""
    cand = repo_root / "Symbolic" / "scripts" / filename
    if cand.is_file():
        return cand
    return SCRIPT_DIR / filename


_LEX_OUTER_RE = re.compile(
    r"""'\\"'|'\"'|(r(#+)")|"(?:\\.|[^"\\])*"|"|--[^\n]*|/-""",
    re.S,
)
_BLOCK_COMMENT_DELIM_RE = re.compile(r"/-|-/")


def strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments outside string literals."""
    out: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        m = _LEX_OUTER_RE.search(text, pos)
        if m is None:
            out.append(text[pos:])
            break
        start = m.start()
        if start > pos:
            out.append(text[pos:start])
        tok = m.group(0)
        if m.group(1) is not None:
            if start > 0 and (text[start - 1].isalnum() or text[start - 1] == "_"):
                out.append(tok[:-1])
                pos = m.end() - 1
                continue
            close_tok = '"' + m.group(2)
            end_idx = text.find(close_tok, m.end())
            if end_idx < 0:
                raise RuntimeError("unterminated raw string literal in Lean source")
            out.append(text[start : end_idx + len(close_tok)])
            pos = end_idx + len(close_tok)
        elif tok == "/-":
            depth = 1
            cpos = m.end()
            nl_count = 0
            while depth > 0:
                cm = _BLOCK_COMMENT_DELIM_RE.search(text, cpos)
                if cm is None:
                    raise RuntimeError("unterminated block comment '/-' in Lean source")
                nl_count += text.count("\n", cpos, cm.start())
                if cm.group(0) == "/-":
                    depth += 1
                else:
                    depth -= 1
                cpos = cm.end()
            if nl_count:
                out.append("\n" * nl_count)
            pos = cpos
        elif tok.startswith("--"):
            pos = m.end()
        elif tok == '"':
            raise RuntimeError("unterminated string literal in Lean source")
        else:
            out.append(tok)
            pos = m.end()
    return "".join(out)


def scan_repo_lean_modules(repo_root: pathlib.Path) -> set[str]:
    """Scan working-tree `.lean` module names (including `.GeneratedLean/` if present)."""
    all_mods: set[str] = set()
    for top in sorted(repo_root.iterdir()):
        if top.name in SKIP_TOP_DIRS:
            continue
        if top.name == ".GeneratedLean" and top.is_dir():
            for dirpath, dirnames, filenames in os.walk(top):
                dirnames[:] = [d for d in dirnames if not d.startswith(".")]
                dp = pathlib.Path(dirpath)
                rel_dir = dp.relative_to(top)
                for fn in filenames:
                    if not fn.endswith(".lean") or fn.startswith("."):
                        continue
                    stem = fn[:-5]
                    parts = (*rel_dir.parts, stem) if rel_dir != pathlib.Path(".") else (stem,)
                    all_mods.add(".".join(parts))
            continue
        if top.name.startswith("."):
            continue
        if top.is_file() and top.suffix == ".lean":
            if top.name == "lakefile.lean":
                continue
            all_mods.add(top.stem)
        elif top.is_dir():
            for dirpath, dirnames, filenames in os.walk(top):
                dirnames[:] = [
                    d
                    for d in dirnames
                    if not d.startswith(".") and d not in ("RELEASE_EXCLUDE", "test_fixtures")
                ]
                dp = pathlib.Path(dirpath)
                rel_dir = dp.relative_to(repo_root)
                for fn in filenames:
                    if not fn.endswith(".lean") or fn.startswith("."):
                        continue
                    stem = fn[:-5]
                    all_mods.add(".".join((*rel_dir.parts, stem)))
    return all_mods


def scan_lakefile_generated_modules(repo_root: pathlib.Path) -> set[str]:
    """Extract generated module names declared in `lakefile.lean` (`exportOutputs` and `--unit`).

    This ensures `GeneratedLean.*` and `VerifiedLibraries.{Mallocng,MuslRust,RustStd}.Generated.*`
    are known live modules in shallow CI checkouts before `.GeneratedLean/` is built.
    """
    lakefile = repo_root / "lakefile.lean"
    if not lakefile.is_file():
        return set()
    cleaned = strip_lean_comments(lakefile.read_text(encoding="utf-8"))
    mods: set[str] = set()

    # 1. `def exportOutputs : Array FilePath := #[ ... ]` (or `(#\[...\] : Array String).map FilePath.mk`)
    om = re.search(
        r"\bdef\s+exportOutputs\s*:\s*Array\s+FilePath\s*:=\s*(?:\(\s*)?#\[(.*?)\]",
        cleaned,
        re.S,
    )
    if om is not None:
        pfx = ".GeneratedLean/GeneratedLean/"
        sfx = ".lean"
        for sm in re.finditer(r'"([^"\\\n]+)"', om.group(1)):
            rel_path = sm.group(1)
            if rel_path.startswith(pfx) and rel_path.endswith(sfx):
                stem = rel_path[len(pfx) : -len(sfx)].replace("/", ".")
                mods.add(f"GeneratedLean.{stem}")

    # 2. `--unit <toml>=<ModName>:<Ns>` arguments in `place-elf`
    for um in re.finditer(r'"--unit"\s*,\s*"[^"\\\n]*=([A-Za-z0-9_.]+):[^"\\\n]*"', cleaned):
        mods.add(um.group(1))

    return mods


def scan_asm_verify_lean_modules(repo_root: pathlib.Path) -> tuple[bool, set[str]]:
    """Return `(has_submodule, engine_mods)` from `asm-verify/` when the submodule is checked out."""
    submod_dir = repo_root / "asm-verify"
    if not (submod_dir / ".git").exists():
        return False, set()
    mods: set[str] = set()
    for top_name in ENGINE_OWNED_TOP_PREFIXES:
        top_file = submod_dir / f"{top_name}.lean"
        if top_file.is_file():
            mods.add(top_name)
        top_dir = submod_dir / top_name
        if top_dir.is_dir():
            for dirpath, dirnames, filenames in os.walk(top_dir):
                dirnames[:] = [d for d in dirnames if not d.startswith(".")]
                dp = pathlib.Path(dirpath)
                rel_dir = dp.relative_to(submod_dir)
                for fn in filenames:
                    if not fn.endswith(".lean") or fn.startswith(".") or fn == "lakefile.lean":
                        continue
                    stem = fn[:-5]
                    mods.add(".".join((*rel_dir.parts, stem)))
    return True, mods


def scan_overlay_olean_modules(extra_lean_paths: list[str]) -> set[str]:
    """Scan `.olean` files in `--extra-lean-path` overlay directories into module names."""
    mods: set[str] = set()
    for raw_dir in extra_lean_paths:
        p = pathlib.Path(raw_dir).resolve()
        if not p.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(p):
            dirnames[:] = [d for d in dirnames if not d.startswith(".")]
            dp = pathlib.Path(dirpath)
            rel_dir = dp.relative_to(p)
            for fn in filenames:
                if not fn.endswith(".olean") or fn.startswith("."):
                    continue
                stem = fn[:-6]
                parts = (*rel_dir.parts, stem) if rel_dir != pathlib.Path(".") else (stem,)
                mods.add(".".join(parts))
    return mods


def is_valid_mod_segments(s: str) -> bool:
    if not s:
        return False
    segs = s.split(".")
    return all(
        seg and not any(ch.isspace() or ch in "[]" for ch in seg)
        for seg in segs
    )


def parse_deny_patterns(deny_file: pathlib.Path) -> list[tuple[int, str]]:
    """Parse forbidden-module patterns `(line_no, pattern)` from `deny_file`. Raises `ValueError` on malformed syntax."""
    raw = deny_file.read_text(encoding="utf-8")
    out: list[tuple[int, str]] = []
    for line_no, raw_line in enumerate(raw.splitlines(), start=1):
        code = raw_line.split("#", 1)[0].strip()
        if not code:
            continue
        if code.endswith(".*"):
            pre = code[:-2]
            if not is_valid_mod_segments(pre) or "*" in pre:
                raise ValueError(f"{deny_file}:{line_no}: invalid wildcard pattern '{code}'")
        else:
            if not is_valid_mod_segments(code) or "*" in code:
                raise ValueError(f"{deny_file}:{line_no}: invalid module pattern '{code}'")
        out.append((line_no, code))
    return out


def is_engine_owned_pattern(pat: str) -> bool:
    """True for patterns whose live modules come from `asm-verify/` (excluding `VerifiedLibraries.*.Generated.*`)."""
    base = pat[:-2] if pat.endswith(".*") else pat
    segs = base.split(".")
    if len(segs) >= 3 and segs[0] == "VerifiedLibraries" and segs[2] == "Generated":
        return False
    return segs[0] in ENGINE_OWNED_TOP_PREFIXES


def check_deny_files_staleness(
    repo_root: pathlib.Path,
    deny_files: list[pathlib.Path],
    extra_lean_paths: list[str] | None = None,
) -> int:
    """Fail closed if any forbidden-module pattern matches 0 live modules.

    Returns 0 on pass, 1 on stale patterns, 2 on I/O, syntax, or empty deny-list errors.
    """
    parsed_entries: list[tuple[str, int, str]] = []
    for df in deny_files:
        disp, _ = display_list_path(repo_root, df)
        try:
            pats = parse_deny_patterns(df)
        except (OSError, ValueError) as exc:
            sys.stderr.write(f"[symbolic-spec-isolation] error loading deny list: {exc}\n")
            return 2
        for line_no, pat in pats:
            parsed_entries.append((disp, line_no, pat))

    if not parsed_entries:
        sys.stderr.write("[symbolic-spec-isolation] error loading deny list: deny list is empty (fail-closed)\n")
        return 2

    try:
        live_mods = scan_repo_lean_modules(repo_root)
        live_mods |= scan_lakefile_generated_modules(repo_root)
        has_submodule, engine_mods = scan_asm_verify_lean_modules(repo_root)
        live_mods |= engine_mods
        if extra_lean_paths:
            live_mods |= scan_overlay_olean_modules(extra_lean_paths)
    except (OSError, RuntimeError) as exc:
        sys.stderr.write(f"[symbolic-spec-isolation] error scanning live modules for staleness check: {exc}\n")
        return 2

    stale: list[tuple[str, int, str]] = []
    skipped: list[tuple[str, int, str]] = []
    checked = 0
    for disp, line_no, pat in parsed_entries:
        if pat.endswith(".*"):
            prefix = pat[:-2]
            prefix_dot = prefix + "."
            is_live = any(m == prefix or m.startswith(prefix_dot) for m in live_mods)
        else:
            is_live = pat in live_mods

        if is_live:
            checked += 1
        elif not has_submodule and is_engine_owned_pattern(pat):
            skipped.append((disp, line_no, pat))
        else:
            stale.append((disp, line_no, pat))

    for disp, line_no, pat in skipped:
        print(
            f"# deny-staleness-check: SKIPPED_NO_SUBMODULE: {pat} ({disp}:{line_no}; asm-verify/.git absent)",
            flush=True,
        )

    if stale:
        for disp, line_no, pat in stale:
            print(f"STALE_DENY_PATTERN: {pat} ({disp}:{line_no})")
        print("=== SUMMARY ===")
        print("SUMMARY_STATUS=FAIL")
        print("SUMMARY_MACHINE_FREE=no")
        print(f"SUMMARY_STALE_DENY_PATTERNS={len(stale)}")
        sys.stdout.flush()
        return 1

    print(
        f"# deny-staleness-check: DENY_STALENESS_STATUS=PASS checked={checked} "
        f"skipped_no_submodule={len(skipped)} live_modules={len(live_mods)} "
        f"SUMMARY_STALE_DENY_PATTERNS=0",
        flush=True,
    )
    return 0


def parse_allow_file_header(
    allow_file: pathlib.Path,
) -> tuple[str | None, list[tuple[int, str, str]], str | None, list[tuple[int, str, str]]]:
    """Parse leading `#` header lines and entries of `allow_file`.

    Returns `(engine_pin_or_none, blob_pins, require_tag_or_none, entries)`.
    Raises `ValueError` on conflicting pins or malformed `# blob-pin:` / `# require-tag:` directives.
    """
    raw = allow_file.read_text(encoding="utf-8")
    in_header = True
    pins: list[tuple[int, str]] = []
    blob_pins: list[tuple[int, str, str]] = []
    require_tags: list[tuple[int, str]] = []
    entries: list[tuple[int, str, str]] = []

    for line_no, raw_line in enumerate(raw.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith("#"):
            low = stripped.lower()
            if low.startswith("# blob-pin") or low.startswith("#blob-pin"):
                if not in_header:
                    raise ValueError(
                        f"{allow_file}:{line_no}: `# blob-pin:` must appear in leading header before entries"
                    )
                bm = BLOB_PIN_RE.match(stripped)
                if not bm:
                    raise ValueError(
                        f"{allow_file}:{line_no}: malformed `# blob-pin: <path> = <hex>` line: {stripped!r}"
                    )
                blob_pins.append((line_no, bm.group(1), bm.group(2).lower()))
                continue
            if low.startswith("# require-tag") or low.startswith("#require-tag"):
                if not in_header:
                    raise ValueError(
                        f"{allow_file}:{line_no}: `# require-tag:` must appear in leading header before entries"
                    )
                tm = REQUIRE_TAG_RE.match(stripped)
                if not tm:
                    raise ValueError(
                        f"{allow_file}:{line_no}: malformed `# require-tag: <tag>` line: {stripped!r}"
                    )
                require_tags.append((line_no, tm.group(1)))
                continue
            if in_header:
                for pat in ENGINE_PIN_PATTERNS:
                    for m in pat.finditer(stripped):
                        pins.append((line_no, m.group(1).lower()))
            continue

        in_header = False
        parts = stripped.split(":", 1)
        const_str = parts[0].strip()
        reason_str = parts[1].strip() if len(parts) > 1 else ""
        entries.append((line_no, const_str, reason_str))

    canonical_engine: str | None = None
    if pins:
        canonical_engine = pins[0][1]
        for line_no, cand in pins[1:]:
            if canonical_engine.startswith(cand):
                continue
            if cand.startswith(canonical_engine):
                canonical_engine = cand
                continue
            raise ValueError(
                f"conflicting engine pins in {allow_file} header: '{canonical_engine}' vs '{cand}' (line {line_no})"
            )

    req_tag: str | None = None
    if require_tags:
        req_tag = require_tags[0][1]
        for line_no, rt in require_tags[1:]:
            if rt != req_tag:
                raise ValueError(
                    f"conflicting `# require-tag:` in {allow_file} header: '{req_tag}' vs '{rt}' (line {line_no})"
                )

    seen_blob_by_path: dict[str, tuple[int, str]] = {}
    for line_no, rel_path, bpin_hex in blob_pins:
        norm_rel = posixpath.normpath(rel_path)
        prev = seen_blob_by_path.get(norm_rel)
        if prev is not None:
            prev_line, prev_hex = prev
            if prev_hex.startswith(bpin_hex):
                continue
            if bpin_hex.startswith(prev_hex):
                seen_blob_by_path[norm_rel] = (line_no, bpin_hex)
                continue
            raise ValueError(
                f"conflicting `# blob-pin:` for {norm_rel!r} in {allow_file} header: "
                f"'{prev_hex}' (line {prev_line}) vs '{bpin_hex}' (line {line_no})"
            )
        seen_blob_by_path[norm_rel] = (line_no, bpin_hex)

    return canonical_engine, blob_pins, req_tag, entries


def read_repo_engine_gitlink(repo_root: pathlib.Path) -> tuple[str, str | None]:
    """Read `git ls-tree HEAD asm-verify` (and submodule `HEAD` if checked out) in `repo_root`."""
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "ls-tree", "HEAD", "asm-verify"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"`git -C {repo_root} ls-tree HEAD asm-verify` failed (rc={proc.returncode}): "
            f"{proc.stderr.strip()}"
        )
    out = proc.stdout.strip()
    m = GITLINK_RE.match(out)
    if not m:
        raise RuntimeError(
            f"unexpected `git ls-tree HEAD asm-verify` output in {repo_root}: {out!r}"
        )
    gitlink_sha = m.group(1).lower()

    submod_dir = repo_root / "asm-verify"
    submod_sha: str | None = None
    if (submod_dir / ".git").exists():
        sub_proc = subprocess.run(
            ["git", "-C", str(submod_dir), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=False,
        )
        if sub_proc.returncode != 0:
            raise RuntimeError(
                f"`git -C {submod_dir} rev-parse HEAD` failed (rc={sub_proc.returncode}): "
                f"{sub_proc.stderr.strip()}"
            )
        cand = sub_proc.stdout.strip().lower()
        if re.fullmatch(r"[0-9a-f]{40}", cand):
            submod_sha = cand
        else:
            raise RuntimeError(f"unexpected submodule HEAD SHA in {submod_dir}: {cand!r}")

    return gitlink_sha, submod_sha


def read_repo_file_blobs(repo_root: pathlib.Path, rel_path: str) -> tuple[str, str]:
    """Return `(head_blob_sha, worktree_blob_sha)` for `rel_path` in `repo_root`."""
    p_head = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", f"HEAD:{rel_path}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_head.returncode != 0:
        raise RuntimeError(
            f"`git -C {repo_root} rev-parse HEAD:{rel_path}` failed (rc={p_head.returncode}): "
            f"{p_head.stderr.strip()}"
        )
    head_sha = p_head.stdout.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{40}", head_sha):
        raise RuntimeError(f"unexpected HEAD blob SHA for {rel_path}: {head_sha!r}")

    wt_file = (repo_root / rel_path).resolve()
    try:
        wt_file.relative_to(repo_root.resolve())
    except ValueError as exc:
        raise RuntimeError(f"blob-pin path escapes repo root: {rel_path}") from exc
    if not wt_file.is_file():
        raise RuntimeError(f"pinned working-tree file does not exist: {wt_file}")

    p_wt = subprocess.run(
        ["git", "-C", str(repo_root), "hash-object", str(wt_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_wt.returncode != 0:
        raise RuntimeError(
            f"`git -C {repo_root} hash-object {wt_file}` failed (rc={p_wt.returncode}): "
            f"{p_wt.stderr.strip()}"
        )
    wt_sha = p_wt.stdout.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{40}", wt_sha):
        raise RuntimeError(f"unexpected working-tree blob SHA for {rel_path}: {wt_sha!r}")
    return head_sha, wt_sha


def git_hash_object_file(repo_root: pathlib.Path, file_path: pathlib.Path) -> str:
    """Return 40-hex Git blob SHA (`git hash-object`) for `file_path`."""
    resolved = file_path.resolve()
    p_obj = subprocess.run(
        ["git", "-C", str(repo_root), "hash-object", "--", str(resolved)],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_obj.returncode != 0:
        raise RuntimeError(
            f"`git -C {repo_root} hash-object -- {resolved}` failed (rc={p_obj.returncode}): "
            f"{p_obj.stderr.strip()}"
        )
    blob_sha = p_obj.stdout.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{40}", blob_sha):
        raise RuntimeError(f"unexpected git hash-object output for {resolved}: {blob_sha!r}")
    return blob_sha


def display_list_path(repo_root: pathlib.Path, file_path: pathlib.Path) -> tuple[str, str | None]:
    """Return `(display_path, repo_rel_posix_or_none)` for `file_path` relative to `repo_root`."""
    resolved = file_path.resolve()
    try:
        rel_posix = resolved.relative_to(repo_root.resolve()).as_posix()
        return rel_posix, rel_posix
    except ValueError:
        return str(resolved), None


def emit_and_verify_loaded_lists(
    repo_root: pathlib.Path,
    deny_files: list[pathlib.Path],
    allow_files: list[pathlib.Path],
    gate: bool,
) -> int:
    """Print list (`git hash-object`) lines; if `gate`, enforce `HEAD:<path>` match across all input files."""
    seen_deny: set[pathlib.Path] = set()
    for df in deny_files:
        r = df.resolve()
        if r in seen_deny:
            sys.stderr.write(f"[symbolic-spec-isolation] error: duplicate --deny-file path: {df}\n")
            return 2
        seen_deny.add(r)

    seen_allow: set[pathlib.Path] = set()
    for af in allow_files:
        r = af.resolve()
        if r in seen_allow:
            sys.stderr.write(f"[symbolic-spec-isolation] error: duplicate --allow-file path: {af}\n")
            return 2
        seen_allow.add(r)

    loaded: list[tuple[str, pathlib.Path]] = []
    for df in deny_files:
        loaded.append(("DENY_FILE", df))
    for af in allow_files:
        loaded.append(("ALLOW_FILE", af))

    entries_info: list[tuple[str, pathlib.Path, str, str | None, str]] = []
    for tag, fpath in loaded:
        try:
            blob_sha = git_hash_object_file(repo_root, fpath)
        except RuntimeError as exc:
            sys.stderr.write(f"[symbolic-spec-isolation] error hashing {tag} {fpath}: {exc}\n")
            return 2
        disp, rel_posix = display_list_path(repo_root, fpath)
        print(f"{tag} {disp} {blob_sha}", flush=True)
        entries_info.append((tag, fpath, disp, rel_posix, blob_sha))

    if not gate:
        return 0

    p_head = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_head.returncode != 0:
        sys.stderr.write(
            f"[symbolic-spec-isolation] error resolving HEAD in {repo_root}: {p_head.stderr.strip()}\n"
        )
        return 2
    head_commit = p_head.stdout.strip().lower()

    mismatches: list[str] = []
    for tag, _fpath, disp, rel_posix, blob_sha in entries_info:
        if rel_posix is None:
            mismatches.append(f"{tag} {disp} is outside repository root {repo_root}")
            continue
        p_hb = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "--verify", f"HEAD:{rel_posix}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if p_hb.returncode != 0:
            mismatches.append(f"{tag} {rel_posix} (blob={blob_sha}) is not committed at HEAD={head_commit}")
            continue
        head_blob = p_hb.stdout.strip().lower()
        if blob_sha != head_blob:
            mismatches.append(
                f"{tag} {rel_posix} worktree blob={blob_sha} differs from HEAD:{rel_posix} blob={head_blob}"
            )

    if mismatches:
        reason = "; ".join(mismatches)
        print(f"# gate-check: GATE_STATUS=FAIL head={head_commit} ({reason})")
        print("=== SUMMARY ===")
        print("SUMMARY_STATUS=FAIL")
        print("SUMMARY_MACHINE_FREE=no")
        print(f"SUMMARY_GATE_STATUS=FAIL ({reason})")
        sys.stdout.flush()
        return 1

    print(
        f"# gate-check: GATE_STATUS=PASS head={head_commit} verified_lists={len(entries_info)}",
        flush=True,
    )
    return 0


def check_allow_files_pins_and_tags(
    repo_root: pathlib.Path,
    allow_files: list[pathlib.Path],
    gate: bool = False,
    require_pins: bool = False,
) -> int:
    """Verify engine pins, `# blob-pin:` headers, and `# require-tag:` directives across `allow_files`.

    When `require_pins=True` (`--check-pins-only`), requires `engine_pins_checked + pass_blob_pins > 0`
    (with every declared `# blob-pin:` passing) and prints a `SUMMARY_PINS_ONLY=PASS` summary line.
    Returns 0 on pass, 1 on pin mismatch, and 2 on missing/conflicting pins, malformed tags, or git errors.
    """
    seen_engine_pin: tuple[pathlib.Path, str] | None = None
    seen_blob_pins: dict[str, tuple[pathlib.Path, int, str]] = {}
    engine_pins_checked = 0
    total_blob_pins = 0
    pass_blob_pins = 0

    for idx, allow_file in enumerate(allow_files):
        try:
            pin_hex, blob_pins, req_tag, entries = parse_allow_file_header(allow_file)
        except (OSError, ValueError) as exc:
            sys.stderr.write(f"[symbolic-spec-isolation] error parsing allow-file header: {exc}\n")
            return 2

        entry_count = len(entries)
        if req_tag is not None:
            for line_no, const_str, reason_str in entries:
                if not reason_str.startswith(req_tag):
                    sys.stderr.write(
                        f"[symbolic-spec-isolation] error: {allow_file}:{line_no}: allow entry '{const_str}' "
                        f"must start reason with required tag {req_tag!r}\n"
                    )
                    return 2
                rest_reason = reason_str[len(req_tag) :].strip()
                if not rest_reason:
                    sys.stderr.write(
                        f"[symbolic-spec-isolation] error: {allow_file}:{line_no}: allow entry '{const_str}' "
                        f"has tag {req_tag!r} but empty explanation\n"
                    )
                    return 2

        if pin_hex is None and not blob_pins:
            if entry_count == 0 and not gate and not require_pins:
                if idx == 0:
                    print(
                        "# engine-pin-check: ENGINE_PIN_STATUS=SKIP (0 allow entries, no header pin)",
                        flush=True,
                    )
                continue
            sys.stderr.write(
                f"[symbolic-spec-isolation] error: allow file {allow_file} has {entry_count} entries "
                "but is missing engine submodule commit pin or `# blob-pin:` in leading `#` header (fail-closed)\n"
            )
            return 2

        if pin_hex is not None:
            if seen_engine_pin is not None:
                prev_af, prev_ehex = seen_engine_pin
                if not (prev_ehex.startswith(pin_hex) or pin_hex.startswith(prev_ehex)):
                    sys.stderr.write(
                        f"[symbolic-spec-isolation] error: conflicting engine pins across allow-files: "
                        f"{prev_af} ('{prev_ehex}') vs {allow_file} ('{pin_hex}')\n"
                    )
                    return 2
                if len(pin_hex) > len(prev_ehex):
                    seen_engine_pin = (allow_file, pin_hex)
            else:
                seen_engine_pin = (allow_file, pin_hex)

            try:
                gitlink_sha, submod_sha = read_repo_engine_gitlink(repo_root)
            except RuntimeError as exc:
                sys.stderr.write(
                    f"[symbolic-spec-isolation] error checking asm-verify gitlink: {exc}\n"
                )
                return 2

            gitlink_ok = gitlink_sha.startswith(pin_hex)
            submod_ok = (submod_sha is None) or (submod_sha == gitlink_sha)
            sub_disp = submod_sha if submod_sha is not None else "n/a"

            if gitlink_ok and submod_ok:
                engine_pins_checked += 1
                print(
                    f"# engine-pin-check: ENGINE_PIN_STATUS=PASS allow_pin={pin_hex} "
                    f"gitlink_head={gitlink_sha} submodule_head={sub_disp}",
                    flush=True,
                )
            else:
                reason_parts: list[str] = []
                if not gitlink_ok:
                    reason_parts.append(
                        f"allow_pin={pin_hex} does not match git ls-tree HEAD asm-verify={gitlink_sha}"
                    )
                if not submod_ok:
                    reason_parts.append(
                        f"submodule HEAD={sub_disp} does not match gitlink HEAD={gitlink_sha}"
                    )
                reason_str = "; ".join(reason_parts)
                print(
                    f"# engine-pin-check: ENGINE_PIN_STATUS=FAIL allow_pin={pin_hex} "
                    f"gitlink_head={gitlink_sha} submodule_head={sub_disp}"
                )
                print("=== SUMMARY ===")
                print("SUMMARY_STATUS=FAIL")
                print("SUMMARY_MACHINE_FREE=no")
                print(f"SUMMARY_ENGINE_PIN_STATUS=FAIL ({reason_str})")
                sys.stdout.flush()
                return 1

        for line_no, rel_path, bpin_hex in blob_pins:
            total_blob_pins += 1
            norm_rel = posixpath.normpath(rel_path)
            prev_b = seen_blob_pins.get(norm_rel)
            if prev_b is not None:
                prev_af, prev_ln, prev_bhex = prev_b
                if not (prev_bhex.startswith(bpin_hex) or bpin_hex.startswith(prev_bhex)):
                    sys.stderr.write(
                        f"[symbolic-spec-isolation] error: conflicting `# blob-pin:` for {norm_rel!r} across allow-files: "
                        f"{prev_af}:{prev_ln} ('{prev_bhex}') vs {allow_file}:{line_no} ('{bpin_hex}')\n"
                    )
                    return 2
                if len(bpin_hex) > len(prev_bhex):
                    seen_blob_pins[norm_rel] = (allow_file, line_no, bpin_hex)
            else:
                seen_blob_pins[norm_rel] = (allow_file, line_no, bpin_hex)

            try:
                head_sha, wt_sha = read_repo_file_blobs(repo_root, rel_path)
            except RuntimeError as exc:
                sys.stderr.write(
                    f"[symbolic-spec-isolation] error checking blob-pin ({allow_file}:{line_no}): {exc}\n"
                )
                return 2

            head_ok = head_sha.startswith(bpin_hex)
            wt_ok = wt_sha == head_sha and wt_sha.startswith(bpin_hex)
            if head_ok and wt_ok:
                pass_blob_pins += 1
                print(
                    f"# blob-pin-check: BLOB_PIN_STATUS=PASS path={rel_path} "
                    f"allow_pin={bpin_hex} head_blob={head_sha} worktree_blob={wt_sha}",
                    flush=True,
                )
            else:
                reasons: list[str] = []
                if not head_ok:
                    reasons.append(
                        f"path={rel_path} allow_pin={bpin_hex} does not match HEAD blob={head_sha}"
                    )
                if wt_sha != head_sha:
                    reasons.append(
                        f"path={rel_path} working-tree blob={wt_sha} differs from HEAD blob={head_sha}"
                    )
                r_str = "; ".join(reasons)
                print(
                    f"# blob-pin-check: BLOB_PIN_STATUS=FAIL path={rel_path} "
                    f"allow_pin={bpin_hex} head_blob={head_sha} worktree_blob={wt_sha}"
                )
                print("=== SUMMARY ===")
                print("SUMMARY_STATUS=FAIL")
                print("SUMMARY_MACHINE_FREE=no")
                print(f"SUMMARY_BLOB_PIN_STATUS=FAIL ({r_str})")
                sys.stdout.flush()
                return 1

    if require_pins:
        if (engine_pins_checked + pass_blob_pins) == 0 or pass_blob_pins != total_blob_pins:
            sys.stderr.write(
                f"[symbolic-spec-isolation] error: --check-pins-only non-vacuity check failed "
                f"(engine_pins_checked={engine_pins_checked}, total_blob_pins={total_blob_pins}, "
                f"pass_blob_pins={pass_blob_pins}; expected engine_pins_checked + pass_blob_pins >= 1 "
                f"and pass_blob_pins == total_blob_pins)\n"
            )
            return 2
        print(
            f"# pins-only-check: SUMMARY_PINS_ONLY=PASS allow_files={len(allow_files)} "
            f"engine_pins={engine_pins_checked} blob_pins={pass_blob_pins}",
            flush=True,
        )

    return 0


def _merge_split_namespace(merged: pathlib.Path, root: str, dirs: list[pathlib.Path]) -> bool:
    """Recursively symlink split namespace `.olean` trees (`ProofLib`, `VerifiedLibraries`, etc.)."""
    has_any = False
    for d in dirs:
        if (d / root).is_dir() or (d.is_dir() and any(e.name.startswith(f"{root}.") for e in d.iterdir())):
            has_any = True
            break
    if not has_any:
        return False

    def link_checked(src: pathlib.Path, dst: pathlib.Path, label: str) -> None:
        if dst.exists() or dst.is_symlink():
            if dst.resolve() == src.resolve():
                return
            raise RuntimeError(f"multiple halves of `{root}` contain '{label}': {src} vs {dst}")
        os.symlink(src.resolve(), dst)

    (merged / root).mkdir(parents=True, exist_ok=True)
    for d in dirs:
        if d.is_dir():
            for entry in sorted(d.iterdir()):
                if entry.name.startswith(f"{root}."):
                    link_checked(entry, merged / entry.name, entry.name)
        sub_root = d / root
        if sub_root.is_dir():
            for dirpath, _dirnames, filenames in os.walk(sub_root):
                dp = pathlib.Path(dirpath)
                rel_dir = dp.relative_to(sub_root)
                dst_dir = (merged / root) if rel_dir == pathlib.Path(".") else (merged / root / rel_dir)
                dst_dir.mkdir(parents=True, exist_ok=True)
                for fn in sorted(filenames):
                    rel_file = fn if rel_dir == pathlib.Path(".") else str(rel_dir / fn)
                    link_checked(dp / fn, dst_dir / fn, rel_file)
    return True


def build_merged_arm64_dir(repo_root: pathlib.Path, tmp_root: pathlib.Path) -> pathlib.Path | None:
    """Merge split `Arm64`, `ProofLib`, and `VerifiedLibraries` `.olean` roots if present."""
    nested = repo_root / "asm-verify" / "Arm64" / ".lake" / "build" / "lib" / "lean"
    engine = repo_root / "asm-verify" / "Arm64" / "Testing" / ".lake" / "build" / "lib" / "lean"
    nested_arm = nested / "Arm64"
    engine_arm = engine / "Arm64"

    merged = tmp_root / "merged_arm64"
    merged_any = False

    if nested_arm.is_dir() and engine_arm.is_dir():
        merged_arm = merged / "Arm64"
        merged_arm.mkdir(parents=True, exist_ok=True)
        for top_entry in sorted(nested.glob("Arm64.*")):
            os.symlink(top_entry.resolve(), merged / top_entry.name)
        for src_dir, is_nested in ((nested_arm, True), (engine_arm, False)):
            for entry in sorted(src_dir.iterdir()):
                if is_nested and entry.is_symlink():
                    eng_peer = engine_arm / entry.name
                    if eng_peer.exists() and entry.resolve() == eng_peer.resolve():
                        continue
                dst = merged_arm / entry.name
                if dst.exists() or dst.is_symlink():
                    raise RuntimeError(
                        f"both halves of Arm64 contain '{entry.name}': {nested_arm} vs {engine_arm}"
                    )
                os.symlink(entry.resolve(), dst)
        merged_any = True

    if _merge_split_namespace(
        merged,
        "ProofLib",
        [
            repo_root / "asm-verify" / "ProofLib" / "Core" / ".lake" / "build" / "lib" / "lean",
            repo_root / "asm-verify" / "ProofLib" / "Arm64" / ".lake" / "build" / "lib" / "lean",
        ],
    ):
        merged_any = True

    if _merge_split_namespace(
        merged,
        "VerifiedLibraries",
        [
            repo_root / "asm-verify" / "VerifiedLibraries" / "Core" / ".lake" / "build" / "lib" / "lean",
            repo_root / "asm-verify" / "VerifiedLibraries" / "Arm64" / ".lake" / "build" / "lib" / "lean",
        ],
    ):
        merged_any = True

    return merged if merged_any else None


def query_lake_env(repo_root: pathlib.Path) -> tuple[str, str]:
    """Return `(lean_bin, lean_path)` from `lake env` in `repo_root`."""
    cmd = [
        "lake",
        "env",
        "python3",
        "-c",
        "import os, shutil; print(shutil.which('lean') or ''); print(os.environ.get('LEAN_PATH', ''))",
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(
            f"[symbolic-spec-isolation] error: `lake env` failed in {repo_root} (rc={proc.returncode}):\n"
            f"{proc.stderr}"
        )
        sys.exit(2)
    lines = proc.stdout.splitlines()
    lean_bin = lines[0].strip() if len(lines) >= 1 else ""
    lean_path = lines[1].strip() if len(lines) >= 2 else ""
    if not lean_bin or not lean_path:
        sys.stderr.write(
            f"[symbolic-spec-isolation] error: empty lean binary or LEAN_PATH from `lake env` in {repo_root}\n"
        )
        sys.exit(2)
    return lean_bin, lean_path


def ensure_compiled_ssi_binary(lean_bin: str, lean_script: pathlib.Path) -> pathlib.Path | None:
    """Compile `SymbolicSpecIsolation.lean` with `lean -c` and `leanc -O2 -rdynamic` into a UID-owned `0700` cache.

    Native compilation avoids Lean VM interpreter overhead during full-environment `Expr` traversals.
    Returns `None` if `leanc` is not present alongside `lean_bin`, in which case callers use `lean --run`.
    """
    lean_bin_path = pathlib.Path(lean_bin).resolve()
    leanc_bin = lean_bin_path.parent / "leanc"
    if not leanc_bin.is_file():
        return None

    uid = os.getuid()
    lb_stat = lean_bin_path.stat()
    lc_stat = leanc_bin.stat()
    key_h = hashlib.sha256()
    key_h.update(f"{lean_bin_path}:{lb_stat.st_size}:{lb_stat.st_mtime_ns}".encode("utf-8"))
    key_h.update(b"\0")
    key_h.update(f"{leanc_bin}:{lc_stat.st_size}:{lc_stat.st_mtime_ns}".encode("utf-8"))
    key_h.update(b"\0")
    key_h.update(lean_script.read_bytes())
    cache_key = key_h.hexdigest()[:24]

    tmp_base = os.environ.get("TMPDIR")
    if tmp_base and pathlib.Path(tmp_base).is_dir():
        cache_root = pathlib.Path(tmp_base) / f"ssi_native_cache_{uid}"
    else:
        cache_root = pathlib.Path(tempfile.gettempdir()) / f"ssi_native_cache_{uid}"
    cache_root.mkdir(mode=0o700, parents=True, exist_ok=True)
    c_stat = cache_root.lstat()
    if stat.S_ISLNK(c_stat.st_mode) or not stat.S_ISDIR(c_stat.st_mode) or c_stat.st_uid != uid:
        raise RuntimeError(
            f"unsafe native cache directory {cache_root} (uid={c_stat.st_uid}, expected uid={uid})"
        )
    if (c_stat.st_mode & 0o777) != 0o700:
        cache_root.chmod(0o700)

    def _valid_cached_bin(p: pathlib.Path) -> bool:
        try:
            st = p.lstat()
        except FileNotFoundError:
            return False
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode) or st.st_uid != uid:
            raise RuntimeError(f"unsafe cached binary {p} (uid={st.st_uid}, expected uid={uid})")
        return os.access(p, os.X_OK)

    out_bin = cache_root / f"ssi_{cache_key}"
    if _valid_cached_bin(out_bin):
        return out_bin

    cc_env = os.environ.copy()
    cc_env["LEAN_ABORT_ON_PANIC"] = "1"

    lock_path = cache_root / f"ssi_{cache_key}.lock"
    with lock_path.open("w", encoding="utf-8") as lock_fh:
        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX)
        if _valid_cached_bin(out_bin):
            return out_bin

        build_dir = pathlib.Path(tempfile.mkdtemp(prefix=f"ssi_build_{cache_key}_", dir=str(cache_root)))
        try:
            c_path = build_dir / "ssi.c"
            tmp_bin = build_dir / "ssi_bin"
            p_c = subprocess.run(
                [
                    str(lean_bin_path),
                    "-R",
                    str(lean_script.parent.resolve()),
                    "-c",
                    str(c_path),
                    str(lean_script.resolve()),
                ],
                env=cc_env,
                capture_output=True,
                text=True,
                check=False,
            )
            if p_c.returncode != 0:
                sys.stderr.write(
                    f"[symbolic-spec-isolation] error compiling {lean_script} to C (rc={p_c.returncode}):\n"
                    f"{p_c.stderr or p_c.stdout}\n"
                )
                sys.exit(2)

            p_cc = subprocess.run(
                [str(leanc_bin), "-O2", "-rdynamic", str(c_path), "-o", str(tmp_bin)],
                env=cc_env,
                capture_output=True,
                text=True,
                check=False,
            )
            if p_cc.returncode != 0:
                sys.stderr.write(
                    f"[symbolic-spec-isolation] error linking {c_path} with leanc (rc={p_cc.returncode}):\n"
                    f"{p_cc.stderr or p_cc.stdout}\n"
                )
                sys.exit(2)

            tmp_bin.chmod(0o700)
            os.replace(tmp_bin, out_bin)
            return out_bin
        finally:
            shutil.rmtree(build_dir, ignore_errors=True)


def _set_child_stack_limit() -> None:
    """Ensure 512 MiB stack soft limit for deep `Expr` / `.olean` deserialization."""
    target = 524288 * 1024
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        if hard == resource.RLIM_INFINITY or hard >= target:
            new_soft = target
        else:
            new_soft = hard
        if soft != resource.RLIM_INFINITY and soft < new_soft:
            resource.setrlimit(resource.RLIMIT_STACK, (new_soft, hard))
    except (ValueError, OSError):
        pass


def run_self_test(repo_root: pathlib.Path, lean_script: pathlib.Path, deny_file: pathlib.Path) -> int:
    """Verify fail-closed rejection of malformed/wildcard/module/prefix/stale/pin inputs."""
    lean_bin, lean_path = query_lake_env(repo_root)
    native_bin = ensure_compiled_ssi_binary(lean_bin, lean_script)
    gitlink_sha, _ = read_repo_engine_gitlink(repo_root)
    tr_head_sha, _ = read_repo_file_blobs(
        repo_root, "LibsignalBinary/Specifications/LibsignalTripleRatchet.lean"
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env.setdefault("LEAN_NUM_THREADS", "2")

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="ssi_selftest_"))
    try:
        empty_deny = tmp_dir / "empty_deny.txt"
        empty_deny.write_text("# comment only\n", encoding="utf-8")

        bracket_deny = tmp_dir / "bracket_deny.txt"
        bracket_deny.write_text("[group 1]\nArm64.*\n", encoding="utf-8")

        cases: list[tuple[str, pathlib.Path, str, list[str], int, str]] = [
            ("empty_deny", empty_deny, "", [], 2, "deny list is empty"),
            ("bracket_group_rejected", bracket_deny, "", [], 2, "invalid module pattern"),
            ("missing_reason", deny_file, "Arm64.FsPath\n", [], 2, "allow entry must be"),
            ("wildcard_allow", deny_file, "Arm64.* : wildcard\n", [], 2, "invalid allow entry"),
            ("trailing_dot_prefix", deny_file, "Arm64.Process. : prefix\n", [], 2, "invalid allow entry"),
            ("top_pkg_prefix", deny_file, "Arm64 : top package\n", [], 2, "top-level package/prefix"),
            ("denied_prefix_exact", deny_file, "ProofLib : denied prefix\n", [], 2, "top-level package/prefix"),
            ("module_name_in_env", deny_file, "Init.Core : module name\n", [], 2, "module or module prefix"),
            ("namespace_prefix_in_env", deny_file, "Lean.Internal : namespace prefix\n", [], 2, "namespace/prefix"),
            ("stale_unreached_allow", deny_file, "Nat.succ_ne_zero : unreached\n", [], 1, "SUMMARY_UNREACHED_ALLOW=1"),
            ("clean_no_allow", deny_file, "", [], 0, "MACHINE_FREE=yes"),
        ]

        for name, df, allow_txt, extra_args, exp_rc, needle in cases:
            af = tmp_dir / f"{name}_allow.txt"
            af.write_text(allow_txt, encoding="utf-8")
            if native_bin is not None:
                cmd = [str(native_bin)]
            else:
                cmd = [lean_bin, "-s", "524288", "-M", "4096", "--run", str(lean_script)]
            cmd.extend([
                "--deny-file",
                str(df),
                *extra_args,
                "--allow-file",
                str(af),
                "Init.Core",
                "Bool.true",
            ])
            proc = subprocess.run(
                cmd,
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                preexec_fn=_set_child_stack_limit,
            )
            combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
            if proc.returncode != exp_rc or needle not in combined:
                sys.stderr.write(
                    f"[self-test] FAIL case={name}: expected rc={exp_rc} needle={needle!r}, "
                    f"got rc={proc.returncode}\n{combined}\n"
                )
                return 1
            print(f"[self-test] PASS {name}: rc={proc.returncode} matched {needle!r}")

        pin_cases: list[tuple[str, str, list[str], int, str]] = [
            (
                "engine_pin_match",
                f"# read at engine submodule {gitlink_sha[:9]}\n",
                [],
                0,
                "ENGINE_PIN_STATUS=PASS",
            ),
            (
                "engine_pin_mismatch",
                "# read at engine submodule 000000000\n",
                [],
                1,
                "SUMMARY_ENGINE_PIN_STATUS=FAIL",
            ),
            (
                "engine_pin_missing_header",
                "# header without pin\nNat.succ_ne_zero : entry\n",
                [],
                2,
                "missing engine submodule commit pin",
            ),
            (
                "blob_pin_match",
                f"# blob-pin: LibsignalBinary/Specifications/LibsignalTripleRatchet.lean = {tr_head_sha[:12]}\n",
                [],
                0,
                "BLOB_PIN_STATUS=PASS",
            ),
            (
                "blob_pin_mismatch",
                "# blob-pin: LibsignalBinary/Specifications/LibsignalTripleRatchet.lean = 000000000\n",
                [],
                1,
                "SUMMARY_BLOB_PIN_STATUS=FAIL",
            ),
            (
                "require_tag_missing",
                f"# blob-pin: LibsignalBinary/Specifications/LibsignalTripleRatchet.lean = {tr_head_sha}\n"
                "# require-tag: [MODEL]\n"
                "Nat.succ_ne_zero : missing tag reason\n",
                ["--subset-allow"],
                2,
                "must start reason with required tag '[MODEL]'",
            ),
            (
                "list_blobs_printed",
                f"# read at engine submodule {gitlink_sha[:9]}\n",
                [],
                0,
                "ALLOW_FILE ",
            ),
            (
                "gate_fail_uncommitted_allow",
                f"# read at engine submodule {gitlink_sha[:9]}\n",
                ["--gate"],
                1,
                "SUMMARY_GATE_STATUS=FAIL",
            ),
            (
                "gate_rejects_no_allow",
                f"# read at engine submodule {gitlink_sha[:9]}\n",
                ["--gate", "--no-allow"],
                2,
                "--gate cannot be combined with",
            ),
        ]
        self_script = pathlib.Path(__file__).resolve()
        for name, allow_txt, extra_wargs, exp_rc, needle in pin_cases:
            af = tmp_dir / f"{name}_allow.txt"
            af.write_text(allow_txt, encoding="utf-8")
            wcmd = [
                sys.executable,
                str(self_script),
                "--root",
                str(repo_root),
                "--deny-file",
                str(deny_file),
                "--allow-file",
                str(af),
                *extra_wargs,
                "--max-memory-mib",
                "4096",
                "Init.Core",
                "Bool.true",
            ]
            proc = subprocess.run(
                wcmd, cwd=str(repo_root), env=env, capture_output=True, text=True, check=False
            )
            combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
            if proc.returncode != exp_rc or needle not in combined:
                sys.stderr.write(
                    f"[self-test] FAIL case={name}: expected rc={exp_rc} needle={needle!r}, "
                    f"got rc={proc.returncode}\n{combined}\n"
                )
                return 1
            if name == "list_blobs_printed":
                exp_df_sha = git_hash_object_file(repo_root, deny_file)
                exp_af_sha = git_hash_object_file(repo_root, af)
                if exp_df_sha not in (proc.stdout or "") or exp_af_sha not in (proc.stdout or ""):
                    sys.stderr.write(
                        f"[self-test] FAIL case={name}: missing DENY_FILE/ALLOW_FILE git hash-object SHAs\n{combined}\n"
                    )
                    return 1
            print(f"[self-test] PASS {name}: rc={proc.returncode} matched {needle!r}")

        # Gate check rejects an uncommitted --deny-file paired with a committed --allow-file.
        committed_allow = repo_root / "Symbolic" / "scripts" / DEFAULT_ALLOW_FILENAME
        uncommitted_deny = tmp_dir / "gate_uncommitted_deny.txt"
        uncommitted_deny.write_text(deny_file.read_text(encoding="utf-8"), encoding="utf-8")
        gcmd = [
            sys.executable,
            str(self_script),
            "--root",
            str(repo_root),
            "--gate",
            "--deny-file",
            str(uncommitted_deny),
            "--allow-file",
            str(committed_allow),
            "--subset-allow",
            "--max-memory-mib",
            "4096",
            "Init.Core",
            "Bool.true",
        ]
        gproc = subprocess.run(
            gcmd, cwd=str(repo_root), env=env, capture_output=True, text=True, check=False
        )
        gcomb = (gproc.stdout or "") + "\n" + (gproc.stderr or "")
        if gproc.returncode != 1 or "SUMMARY_GATE_STATUS=FAIL" not in gcomb:
            sys.stderr.write(
                f"[self-test] FAIL case=gate_fail_uncommitted_deny: expected rc=1 SUMMARY_GATE_STATUS=FAIL, "
                f"got rc={gproc.returncode}\n{gcomb}\n"
            )
            return 1
        print("[self-test] PASS gate_fail_uncommitted_deny: rc=1 matched 'SUMMARY_GATE_STATUS=FAIL'")

        if run_pin_self_test() != 0:
            return 1

        total = len(cases) + len(pin_cases) + 1
        print(f"[self-test] ALL {total} CASES PASSED")
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def run_pin_self_test() -> int:
    """Run git-only positive and negative self-tests for `--check-pins-only` and deny staleness."""
    git_env = os.environ.copy()
    git_env["GIT_OPTIONAL_LOCKS"] = "0"
    git_env["GIT_AUTHOR_NAME"] = "Test"
    git_env["GIT_AUTHOR_EMAIL"] = "test@example.com"
    git_env["GIT_COMMITTER_NAME"] = "Test"
    git_env["GIT_COMMITTER_EMAIL"] = "test@example.com"

    with tempfile.TemporaryDirectory(prefix="ssi_pin_selftest_") as td:
        root = pathlib.Path(td)

        def _git(*gargs: str) -> str:
            proc = subprocess.run(
                ["git", "-c", "maintenance.auto=false", "-c", "gc.auto=0", "-C", str(root), *gargs],
                env=git_env,
                capture_output=True,
                text=True,
                check=True,
            )
            return proc.stdout.strip()

        _git("init", "-q")
        (root / "Symbolic" / "scripts").mkdir(parents=True)
        (root / "Spec").mkdir(parents=True)
        (root / "SubTree").mkdir(parents=True)
        spec_a = root / "Spec" / "A.lean"
        spec_b = root / "Spec" / "B.lean"
        sub_mod = root / "SubTree" / "Leaf.lean"
        spec_a.write_text("def a : Nat := 1\n", encoding="utf-8")
        spec_b.write_text("def b : Nat := 2\n", encoding="utf-8")
        sub_mod.write_text("def c : Nat := 3\n", encoding="utf-8")
        (root / "lakefile.lean").write_text(
            'def exportOutputs : Array FilePath := #[\n'
            '  ".GeneratedLean/GeneratedLean/RuntimeAtoms.lean"\n'
            ']\n'
            'def placeArgs : Array String := #[\n'
            '  "--unit", "asm-verify/VerifiedLibraries/Mallocng/Implementation/translation.toml='
            'VerifiedLibraries.Mallocng.Generated.MallocngAtoms:VerifiedLibraries.Mallocng"\n'
            ']\n',
            encoding="utf-8",
        )
        (root / "Symbolic" / "scripts" / "SymbolicSpecIsolation.lean").write_text("-- stub\n", encoding="utf-8")
        deny_main = root / "Symbolic" / "scripts" / DEFAULT_DENY_FILENAME
        deny_main.write_text(
            "# Live local, lakefile-generated, and engine-owned patterns\n"
            "Arm64.*\n"
            "GeneratedLean.*\n"
            "VerifiedLibraries.Mallocng.Generated.*\n"
            "Spec.B\n"
            "SubTree.*\n",
            encoding="utf-8",
        )

        engine_sha = "da33279f59111111111111111111111111111111"
        other_engine_sha = "deadbeef00222222222222222222222222222222"
        _git(
            "add",
            "Spec/A.lean",
            "Spec/B.lean",
            "SubTree/Leaf.lean",
            "lakefile.lean",
            "Symbolic/scripts/SymbolicSpecIsolation.lean",
            f"Symbolic/scripts/{DEFAULT_DENY_FILENAME}",
        )
        _git("update-index", "--add", "--cacheinfo", f"160000,{engine_sha},asm-verify")
        _git("commit", "-q", "-m", "seed")

        sha_a = _git("rev-parse", "HEAD:Spec/A.lean")
        sha_b = _git("rev-parse", "HEAD:Spec/B.lean")

        allow_main = root / "Symbolic" / "scripts" / DEFAULT_ALLOW_FILENAME
        allow_main.write_text(
            f"# read at engine submodule {engine_sha[:10]}\nFoo.bar : reason\n",
            encoding="utf-8",
        )
        _git("add", f"Symbolic/scripts/{DEFAULT_ALLOW_FILENAME}")
        _git("commit", "-q", "-m", "add allowlist")

        def _invoke(cli_args: list[str]) -> tuple[int, str, str]:
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                rc = main(["--root", str(root), *cli_args])
            return rc, out_buf.getvalue(), err_buf.getvalue()

        def _expect(case_name: str, cli_args: list[str], exp_rc: int, needle: str) -> bool:
            rc, out_s, err_s = _invoke(cli_args)
            comb = out_s + "\n" + err_s
            if rc != exp_rc or needle not in comb:
                sys.stderr.write(
                    f"[pin-self-test] FAIL case={case_name}: expected rc={exp_rc} needle={needle!r}, "
                    f"got rc={rc}\n{comb}\n"
                )
                return False
            print(f"[pin-self-test] PASS {case_name}: rc={rc} matched {needle!r}")
            return True

        passed = 0

        # 1. Default `--gate --check-pins-only` passes with 1 engine pin, 0 blob pins,
        # live exact + wildcard + lakefile generated patterns, and `Arm64.*` skipped (no submodule).
        rc0, out0, err0 = _invoke(["--gate", "--check-pins-only"])
        if (
            rc0 != 0
            or out0.count("ENGINE_PIN_STATUS=PASS") != 1
            or "SKIPPED_NO_SUBMODULE: Arm64.*" not in out0
            or "DENY_STALENESS_STATUS=PASS checked=4 skipped_no_submodule=1" not in out0
            or "SUMMARY_PINS_ONLY=PASS allow_files=1 engine_pins=1 blob_pins=0" not in out0
        ):
            sys.stderr.write(
                f"[pin-self-test] FAIL case=engine_pin_and_staleness_gate_defaults: rc={rc0}\n{out0}\n{err0}\n"
            )
            return 1
        print("[pin-self-test] PASS engine_pin_and_staleness_gate_defaults: rc=0 (1 engine_pin, 4 live + 1 skipped)")
        passed += 1

        scratch_dir = pathlib.Path(tempfile.mkdtemp(prefix="ssi_pin_cases_"))
        try:
            def _mk_file(fname: str, content: str) -> str:
                p = scratch_dir / fname
                p.write_text(content, encoding="utf-8")
                return str(p)

            # 2. Explicit `# blob-pin:` positive + dirty/missing worktree controls.
            blob_af = _mk_file(
                "blob_ok.txt",
                f"# blob-pin: Spec/A.lean = {sha_a[:12]}\n"
                f"# blob-pin: Spec/B.lean = {sha_b}\n"
                "# require-tag: [MODEL]\n"
                "Foo.baz : [MODEL] pure model helper\n",
            )
            if not _expect(
                "blob_pin_match",
                ["--check-pins-only", "--allow-file", blob_af],
                0,
                "SUMMARY_PINS_ONLY=PASS allow_files=1 engine_pins=0 blob_pins=2",
            ):
                return 1
            passed += 1

            orig_a = spec_a.read_text(encoding="utf-8")
            try:
                spec_a.write_text("def a : Nat := 999\n", encoding="utf-8")
                if not _expect(
                    "blob_pin_mismatch_dirty_worktree",
                    ["--check-pins-only", "--allow-file", blob_af],
                    1,
                    "SUMMARY_BLOB_PIN_STATUS=FAIL",
                ):
                    return 1
                passed += 1
                spec_a.unlink()
                if not _expect(
                    "missing_pinned_file_in_worktree",
                    ["--check-pins-only", "--allow-file", blob_af],
                    2,
                    "pinned working-tree file does not exist",
                ):
                    return 1
                passed += 1
            finally:
                spec_a.write_text(orig_a, encoding="utf-8")

            # 3. Uncommitted allow-file & deny-file under `--gate`.
            if not _expect(
                "gate_fail_uncommitted_allow",
                ["--gate", "--check-pins-only", "--allow-file", blob_af],
                1,
                "SUMMARY_GATE_STATUS=FAIL",
            ):
                return 1
            passed += 1

            uncommitted_df = _mk_file("uncommitted_deny.txt", "Spec.B\n")
            if not _expect(
                "gate_fail_uncommitted_deny",
                ["--gate", "--check-pins-only", "--deny-file", uncommitted_df],
                1,
                "SUMMARY_GATE_STATUS=FAIL",
            ):
                return 1
            passed += 1

            # 4. Negative pin / tag cases.
            neg_cases: list[tuple[str, list[str], int, str]] = [
                (
                    "blob_pin_mismatch",
                    ["--check-pins-only", "--allow-file", _mk_file("bad_blob.txt", "# blob-pin: Spec/A.lean = 000000000000\n")],
                    1,
                    "SUMMARY_BLOB_PIN_STATUS=FAIL",
                ),
                (
                    "engine_pin_mismatch",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file(
                            "bad_eng.txt",
                            f"# asm-verify @ {other_engine_sha[:10]}\n# blob-pin: Spec/A.lean = {sha_a}\n",
                        ),
                    ],
                    1,
                    "SUMMARY_ENGINE_PIN_STATUS=FAIL",
                ),
                (
                    "missing_pinned_file_in_head",
                    ["--check-pins-only", "--allow-file", _mk_file("missing_head.txt", "# blob-pin: Spec/Missing.lean = deadbeef\n")],
                    2,
                    "rev-parse HEAD:Spec/Missing.lean",
                ),
                (
                    "malformed_blob_pin",
                    ["--check-pins-only", "--allow-file", _mk_file("mal_blob.txt", "# blob-pin: Spec/A.lean\n")],
                    2,
                    "malformed `# blob-pin:",
                ),
                (
                    "malformed_require_tag",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file("mal_tag.txt", f"# blob-pin: Spec/A.lean = {sha_a}\n# require-tag:\n"),
                    ],
                    2,
                    "malformed `# require-tag:",
                ),
                (
                    "require_tag_missing_on_entry",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file(
                            "no_tag.txt",
                            f"# blob-pin: Spec/A.lean = {sha_a}\n# require-tag: [MODEL]\nFoo.bar : untagged\n",
                        ),
                    ],
                    2,
                    "must start reason with required tag '[MODEL]'",
                ),
                (
                    "require_tag_empty_explanation",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file(
                            "empty_exp.txt",
                            f"# blob-pin: Spec/A.lean = {sha_a}\n# require-tag: [MODEL]\nFoo.bar : [MODEL]   \n",
                        ),
                    ],
                    2,
                    "empty explanation",
                ),
                (
                    "conflicting_blob_pin_intra_file",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file(
                            "intra_conflict.txt",
                            f"# blob-pin: Spec/A.lean = {sha_a[:12]}\n# blob-pin: ./Spec/A.lean = 000000000000\n",
                        ),
                    ],
                    2,
                    "conflicting `# blob-pin:`",
                ),
                (
                    "conflicting_blob_pin_cross_file",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file("cross_b1.txt", f"# blob-pin: Spec/A.lean = {sha_a}\n"),
                        "--allow-file",
                        _mk_file("cross_b2.txt", "# blob-pin: Spec/A.lean = 000000000000\n"),
                    ],
                    2,
                    "conflicting `# blob-pin:`",
                ),
                (
                    "conflicting_engine_pin_cross_file",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file("cross_e1.txt", f"# asm-verify @ {engine_sha[:10]}\n# blob-pin: Spec/A.lean = {sha_a}\n"),
                        "--allow-file",
                        _mk_file("cross_e2.txt", f"# asm-verify @ {other_engine_sha[:10]}\n# blob-pin: Spec/B.lean = {sha_b}\n"),
                    ],
                    2,
                    "conflicting engine pins across allow-files",
                ),
                (
                    "vacuous_zero_pins",
                    [
                        "--check-pins-only",
                        "--allow-file",
                        _mk_file("zero_pins.txt", "# header with no pins\n"),
                    ],
                    2,
                    "missing engine submodule commit pin",
                ),
                (
                    "rejects_no_allow",
                    ["--check-pins-only", "--no-allow"],
                    2,
                    "--check-pins-only cannot be combined with --no-allow",
                ),
                # 5. Staleness positive + negative cases.
                (
                    "staleness_live_exact_wildcard_and_lakefile",
                    [
                        "--check-pins-only",
                        "--deny-file",
                        _mk_file(
                            "live_all.txt",
                            "Spec.B\nSubTree.*\nGeneratedLean.*\nVerifiedLibraries.Mallocng.Generated.*\n",
                        ),
                    ],
                    0,
                    "DENY_STALENESS_STATUS=PASS checked=4 skipped_no_submodule=0",
                ),
                (
                    "staleness_dead_exact_fail",
                    [
                        "--check-pins-only",
                        "--deny-file",
                        _mk_file("dead_exact.txt", "Spec.B\nSpec.DeletedModule\n"),
                    ],
                    1,
                    "STALE_DENY_PATTERN: Spec.DeletedModule",
                ),
                (
                    "staleness_dead_wildcard_fail",
                    [
                        "--check-pins-only",
                        "--deny-file",
                        _mk_file("dead_wild.txt", "Spec.B\nDeletedTree.*\n"),
                    ],
                    1,
                    "STALE_DENY_PATTERN: DeletedTree.*",
                ),
                (
                    "staleness_dead_vlib_generated_fail_without_submodule",
                    [
                        "--check-pins-only",
                        "--deny-file",
                        _mk_file("dead_vlib_gen.txt", "VerifiedLibraries.GhostLib.Generated.*\n"),
                    ],
                    1,
                    "STALE_DENY_PATTERN: VerifiedLibraries.GhostLib.Generated.*",
                ),
            ]

            for cname, cargs, exprc, cneedle in neg_cases:
                if not _expect(cname, cargs, exprc, cneedle):
                    return 1
                passed += 1

            # 6. With `asm-verify/.git` present, engine-owned patterns are strictly enforced (0 skipped).
            sub_dir = root / "asm-verify"
            sub_dir.mkdir(parents=True)
            subprocess.run(
                ["git", "-c", "maintenance.auto=false", "-c", "gc.auto=0", "-C", str(sub_dir), "init", "-q"],
                env=git_env,
                check=True,
                capture_output=True,
            )
            (sub_dir / "Arm64").mkdir(parents=True)
            (sub_dir / "Arm64" / "Basic.lean").write_text("def x := 1\n", encoding="utf-8")
            subprocess.run(
                ["git", "-C", str(sub_dir), "add", "Arm64/Basic.lean"],
                env=git_env,
                check=True,
                capture_output=True,
            )
            subprocess.run(
                ["git", "-C", str(sub_dir), "commit", "-q", "-m", "init sub"],
                env=git_env,
                check=True,
                capture_output=True,
            )
            sub_head = subprocess.run(
                ["git", "-C", str(sub_dir), "rev-parse", "HEAD"],
                env=git_env,
                check=True,
                capture_output=True,
                text=True,
            ).stdout.strip()
            # Update parent gitlink & allowlist to match fake submodule HEAD.
            _git("update-index", "--add", "--cacheinfo", f"160000,{sub_head},asm-verify")
            allow_main.write_text(f"# read at engine submodule {sub_head}\nFoo.bar : reason\n", encoding="utf-8")
            _git("add", f"Symbolic/scripts/{DEFAULT_ALLOW_FILENAME}")
            _git("commit", "-q", "-m", "pin fake submodule")

            if not _expect(
                "staleness_with_submodule_live_engine",
                ["--gate", "--check-pins-only"],
                0,
                "DENY_STALENESS_STATUS=PASS checked=5 skipped_no_submodule=0",
            ):
                return 1
            passed += 1

            if not _expect(
                "staleness_with_submodule_dead_engine_fail",
                [
                    "--check-pins-only",
                    "--deny-file",
                    _mk_file("dead_eng.txt", "Arm64.*\nProofLib.*\n"),
                ],
                1,
                "STALE_DENY_PATTERN: ProofLib.*",
            ):
                return 1
            passed += 1
        finally:
            shutil.rmtree(scratch_dir, ignore_errors=True)

    print(f"[pin-self-test] ALL {passed} CASES PASSED")
    return 0


def parse_args(argv: list[str]) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Check whether named Lean symbolic-spec constants are transitively isolated from forbidden modules.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument(
        "--root",
        default=str(SCRIPT_REPO),
        help="Repository/worktree root containing compiled .lake build (default: repo containing this script).",
    )
    ap.add_argument(
        "--deny-file",
        dest="deny_files",
        action="append",
        default=None,
        help=f"Path to defining-module forbidden list (repeatable; default: Symbolic/scripts/{DEFAULT_DENY_FILENAME}).",
    )
    ap.add_argument(
        "--allow-file",
        dest="allow_files",
        action="append",
        default=None,
        help=f"Path to exact per-constant allow-list (repeatable; default: Symbolic/scripts/{DEFAULT_ALLOW_FILENAME}).",
    )
    ap.add_argument(
        "--gate",
        action="store_true",
        help="Enforce gate mode: fail closed unless every loaded forbidden/allow list matches HEAD:<path>.",
    )
    ap.add_argument(
        "--no-allow",
        action="store_true",
        help="Ignore allow-list (require 0 allowed constants in transitive cone).",
    )
    ap.add_argument(
        "--subset-allow",
        action="store_true",
        help="Permit unreached entries in allow-list (when checking an individual helper lemma).",
    )
    ap.add_argument(
        "--extra-lean-path",
        dest="extra_lean_paths",
        action="append",
        default=[],
        metavar="DIR",
        help="Prepend DIR to LEAN_PATH (for scratch fixture/overlay `.olean`s without mutating worktree).",
    )
    ap.add_argument(
        "--import",
        dest="extra_imports",
        action="append",
        default=[],
        metavar="MODULE",
        help="Additional Lean module to import (repeatable).",
    )
    ap.add_argument(
        "--all-module-consts",
        action="store_true",
        help="Audit ALL constants declared in <module> (and --import modules), including internals.",
    )
    ap.add_argument(
        "--non-internal-module-consts",
        action="store_true",
        help="Audit !Name.isInternal constants declared in <module> (and --import modules).",
    )
    ap.add_argument(
        "--summary-only",
        action="store_true",
        help="Print concise per-root one-liners + aggregate summary.",
    )
    ap.add_argument(
        "--synth-induct-aux",
        action="store_true",
        help="Also traverse unused projections/recursors on .inductInfo (comparison mode).",
    )
    ap.add_argument(
        "--gk-control",
        choices=GK_CONTROL_CHOICES,
        default=None,
        help="Inject negative control in-memory via addDeclCore: " + " | ".join(GK_CONTROL_CHOICES),
    )
    ap.add_argument(
        "--max-chain-hops",
        type=int,
        default=10,
        help="Truncate shortest BFS chains longer than N hops (default: 10; 0 = unlimited).",
    )
    ap.add_argument(
        "--max-hits",
        type=int,
        default=0,
        help="Cap printed chains per section to N (default: 0 = print all).",
    )
    ap.add_argument(
        "--max-memory-mib",
        type=int,
        default=34816,
        help="Pass `-M <MiB>` to Lean to cap heap usage (default: 34816 = 34 GiB; 0 = unlimited).",
    )
    ap.add_argument(
        "--timeout-sec",
        type=float,
        default=1200.0,
        help="Wall-clock timeout in seconds for the Lean child process (default: 1200.0).",
    )
    ap.add_argument(
        "--check-pins-only",
        action="store_true",
        help=(
            "Fast git/Python pin, tag, and forbidden-module staleness gate: verify engine submodule pins, "
            "`# blob-pin:` headers, `# require-tag:` directives, and forbidden-module pattern liveness "
            "without invoking Lean."
        ),
    )
    ap.add_argument(
        "--pin-self-test",
        action="store_true",
        help="Run fast pure-git/Python positive and negative controls for `--check-pins-only` and staleness, then exit.",
    )
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Run fail-closed allow/deny parser, prefix-rejection, staleness, and engine/blob-pin self-tests and exit.",
    )
    ap.add_argument("module", nargs="?", default=None, help="Primary Lean module to import.")
    ap.add_argument("constants", nargs="*", help="Fully-qualified constant names to check.")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    if args.pin_self_test:
        return run_pin_self_test()

    repo_root = pathlib.Path(args.root).resolve()
    if not repo_root.is_dir():
        sys.stderr.write(f"[symbolic-spec-isolation] error: --root directory does not exist: {repo_root}\n")
        return 2

    deny_files = (
        [pathlib.Path(p).resolve() for p in args.deny_files]
        if args.deny_files
        else [resolve_default_asset(repo_root, DEFAULT_DENY_FILENAME)]
    )
    for df in deny_files:
        if not df.is_file():
            sys.stderr.write(f"[symbolic-spec-isolation] error: deny list not found: {df}\n")
            return 2

    if args.check_pins_only:
        if args.no_allow:
            sys.stderr.write(
                "[symbolic-spec-isolation] error: --check-pins-only cannot be combined with --no-allow\n"
            )
            return 2
        if args.module is not None or args.constants or args.gk_control is not None:
            sys.stderr.write(
                "[symbolic-spec-isolation] error: --check-pins-only cannot be combined with Lean audit modes or <module>/<constants>\n"
            )
            return 2
        pin_allow_files = (
            [pathlib.Path(p).resolve() for p in args.allow_files]
            if args.allow_files
            else [resolve_default_asset(repo_root, fn) for fn in PRODUCTION_PIN_ALLOW_FILENAMES]
        )
        for af in pin_allow_files:
            if not af.is_file():
                sys.stderr.write(f"[symbolic-spec-isolation] error: allow list not found: {af}\n")
                return 2
        t0_pin = time.monotonic()
        list_rc = emit_and_verify_loaded_lists(repo_root, deny_files, pin_allow_files, args.gate)
        if list_rc != 0:
            elapsed_s = time.monotonic() - t0_pin
            sys.stderr.write(
                f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={list_rc}\n"
            )
            return list_rc
        stale_rc = check_deny_files_staleness(repo_root, deny_files, args.extra_lean_paths)
        if stale_rc != 0:
            elapsed_s = time.monotonic() - t0_pin
            sys.stderr.write(
                f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={stale_rc}\n"
            )
            return stale_rc
        pin_rc = check_allow_files_pins_and_tags(
            repo_root, pin_allow_files, gate=args.gate, require_pins=True
        )
        elapsed_s = time.monotonic() - t0_pin
        sys.stderr.write(
            f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={pin_rc}\n"
        )
        return pin_rc

    lean_script = SCRIPT_DIR / "SymbolicSpecIsolation.lean"
    if not lean_script.is_file():
        sys.stderr.write(f"[symbolic-spec-isolation] error: Lean script not found: {lean_script}\n")
        return 2

    if args.self_test:
        return run_self_test(repo_root, lean_script, deny_files[0])

    allow_files: list[pathlib.Path] = []
    if not args.no_allow:
        allow_files = (
            [pathlib.Path(p).resolve() for p in args.allow_files]
            if args.allow_files
            else [resolve_default_asset(repo_root, DEFAULT_ALLOW_FILENAME)]
        )
        for af in allow_files:
            if not af.is_file():
                sys.stderr.write(f"[symbolic-spec-isolation] error: allow list not found: {af}\n")
                return 2

    if not args.module:
        sys.stderr.write("[symbolic-spec-isolation] error: missing <module> argument\n")
        return 2
    if (
        not args.constants
        and not args.all_module_consts
        and not args.non_internal_module_consts
        and not args.gk_control
    ):
        sys.stderr.write(
            "[symbolic-spec-isolation] error: specify constant names or --all-module-consts / --non-internal-module-consts\n"
        )
        return 2

    if args.max_chain_hops < 0 or args.max_hits < 0 or args.max_memory_mib < 0:
        sys.stderr.write("[symbolic-spec-isolation] error: numeric limits must be >= 0\n")
        return 2
    if args.timeout_sec <= 0:
        sys.stderr.write("[symbolic-spec-isolation] error: --timeout-sec must be > 0\n")
        return 2

    if args.gate:
        forbidden_gate_flags: list[str] = []
        if args.no_allow:
            forbidden_gate_flags.append("--no-allow")
        if args.extra_lean_paths:
            forbidden_gate_flags.append("--extra-lean-path")
        if args.gk_control is not None:
            forbidden_gate_flags.append("--gk-control")
        if forbidden_gate_flags:
            sys.stderr.write(
                f"[symbolic-spec-isolation] error: --gate cannot be combined with {', '.join(forbidden_gate_flags)}\n"
            )
            return 2

    t0 = time.monotonic()

    list_rc = emit_and_verify_loaded_lists(repo_root, deny_files, allow_files, args.gate)
    if list_rc != 0:
        elapsed_s = time.monotonic() - t0
        sys.stderr.write(
            f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={list_rc}\n"
        )
        return list_rc

    stale_rc = check_deny_files_staleness(repo_root, deny_files, args.extra_lean_paths)
    if stale_rc != 0:
        elapsed_s = time.monotonic() - t0
        sys.stderr.write(
            f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={stale_rc}\n"
        )
        return stale_rc

    if not args.no_allow:
        pin_rc = check_allow_files_pins_and_tags(repo_root, allow_files, gate=args.gate)
        if pin_rc != 0:
            elapsed_s = time.monotonic() - t0
            sys.stderr.write(
                f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib=0.0 exit_code={pin_rc}\n"
            )
            return pin_rc

    tmp_base = os.environ.get("TMPDIR")
    if tmp_base and not pathlib.Path(tmp_base).is_dir():
        tmp_base = None
    tmp_dir_str = tempfile.mkdtemp(prefix="symbolic_spec_isolation_", dir=tmp_base)
    tmp_dir = pathlib.Path(tmp_dir_str)
    try:
        lean_bin, lean_path = query_lake_env(repo_root)

        try:
            merged_arm64 = build_merged_arm64_dir(repo_root, tmp_dir)
        except RuntimeError as exc:
            sys.stderr.write(f"[symbolic-spec-isolation] error: {exc}\n")
            return 2

        env = os.environ.copy()
        lp_parts = [str(pathlib.Path(p).resolve()) for p in args.extra_lean_paths]
        if merged_arm64 is not None:
            lp_parts.append(str(merged_arm64))
        lp_parts.append(lean_path)
        env["LEAN_PATH"] = ":".join(lp_parts)
        env["LEAN_ABORT_ON_PANIC"] = "1"
        env.setdefault("LEAN_NUM_THREADS", "8")

        try:
            native_bin = ensure_compiled_ssi_binary(lean_bin, lean_script)
        except RuntimeError as exc:
            sys.stderr.write(f"[symbolic-spec-isolation] error: {exc}\n")
            return 2
        if native_bin is not None:
            lean_cmd = [str(native_bin)]
        else:
            lean_cmd = [lean_bin, "-s", "524288"]
            if args.max_memory_mib > 0:
                lean_cmd.extend(["-M", str(args.max_memory_mib)])
            lean_cmd.extend(["--run", str(lean_script)])

        for df in deny_files:
            lean_cmd.extend(["--deny-file", str(df)])
        for af in allow_files:
            lean_cmd.extend(["--allow-file", str(af)])

        lean_cmd.extend([
            "--max-chain-hops",
            str(args.max_chain_hops),
            "--max-hits",
            str(args.max_hits),
        ])
        if args.no_allow:
            lean_cmd.append("--no-allow")
        if args.subset_allow:
            lean_cmd.append("--subset-allow")
        if args.all_module_consts:
            lean_cmd.append("--all-module-consts")
        if args.non_internal_module_consts:
            lean_cmd.append("--non-internal-module-consts")
        if args.summary_only:
            lean_cmd.append("--summary-only")
        if args.synth_induct_aux:
            lean_cmd.append("--synth-induct-aux")
        if args.gk_control:
            lean_cmd.extend(["--gk-control", args.gk_control])
        for extra_mod in args.extra_imports:
            lean_cmd.extend(["--import", extra_mod])
        if args.module is not None:
            lean_cmd.append(args.module)
        lean_cmd.extend(args.constants)

        def _child_session_and_stack() -> None:
            try:
                os.setsid()
            except OSError:
                pass
            _set_child_stack_limit()

        proc = subprocess.Popen(
            lean_cmd, cwd=str(repo_root), env=env, preexec_fn=_child_session_and_stack
        )
        timed_out = False

        def _kill_child() -> None:
            nonlocal timed_out
            timed_out = True
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except OSError:
                try:
                    os.kill(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

        timer = threading.Timer(args.timeout_sec, _kill_child)
        timer.daemon = True
        timer.start()
        received_sig: int | None = None

        def _on_term_signal(signum: int, _frame: object) -> None:
            nonlocal received_sig
            received_sig = signum
            _kill_child()

        prev_sigterm = signal.signal(signal.SIGTERM, _on_term_signal)
        prev_sigint = signal.signal(signal.SIGINT, _on_term_signal)
        prev_sighup = signal.signal(signal.SIGHUP, _on_term_signal)
        reaped = False
        try:
            _, wait_status, rusage = os.wait4(proc.pid, 0)
            reaped = True
        finally:
            timer.cancel()
            signal.signal(signal.SIGTERM, prev_sigterm)
            signal.signal(signal.SIGINT, prev_sigint)
            signal.signal(signal.SIGHUP, prev_sighup)
            if not reaped:
                _kill_child()
                try:
                    os.waitpid(proc.pid, 0)
                except ChildProcessError:
                    pass
        elapsed_s = time.monotonic() - t0
        peak_rss_mib = rusage.ru_maxrss / 1024.0
        if received_sig is not None:
            sys.stderr.write(
                f"[symbolic-spec-isolation] error: wrapper terminated by signal {received_sig}; killed child process group\n"
            )
            rc = 128 + received_sig
        elif timed_out:
            sys.stderr.write(
                f"[symbolic-spec-isolation] error: lean child timed out after {args.timeout_sec:.3f}s\n"
            )
            rc = 2
        elif os.WIFEXITED(wait_status):
            rc = os.WEXITSTATUS(wait_status)
        elif os.WIFSIGNALED(wait_status):
            sig = os.WTERMSIG(wait_status)
            sys.stderr.write(f"[symbolic-spec-isolation] error: lean killed by signal {sig}\n")
            rc = 2
        else:
            rc = 2

        sys.stderr.write(
            f"[symbolic-spec-isolation] elapsed_s={elapsed_s:.2f} peak_rss_mib={peak_rss_mib:.1f} exit_code={rc}\n"
        )
        return rc
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
