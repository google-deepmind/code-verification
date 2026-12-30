/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL System

/-!
# Root Workspace Build Configuration (`lakefile.lean`)

The repository is organized as layered, single-ISA-isolable standalone Lake packages:
- `AsmCore/lakefile.toml` (`asm-core`, zero dependencies): ISA-agnostic trusted core definitions
  (`AsmCore.lean` + `AsmCore/**`) and pure codec specifications (`SpecsCore`).
- `Arm64/lakefile.toml` (`arm64`, requires `asm-core`): trusted AArch64 ISA semantics, ELF/object
  loaders (`Arm64`), AArch64 CLI codec spec (`Specs`), and opt-in subroutine DSL (`SpecsDsl`).
- `X86/lakefile.toml` (`x86`, requires `asm-core`): trusted x86-64 ISA semantics, ELF/object
  loaders (`X86`), and opt-in subroutine DSL (`SpecsX86`).
- `ProofLib/Core/lakefile.toml` (`prooflib-core`, requires `asm-core`): ISA-agnostic shared proof
  foundation (`Iris`, `ProofLibSolversCore`, `ProofLibBVCore`, `ProofLibCore`, plus opt-in
  `ProofLibCoreV4`, `ProofLibCoreV5`, `ProofLibFastExecCore`, and `ProofLibCoreTesting`).
- `ProofLib/Arm64/lakefile.toml` (`prooflib-arm64`, requires `arm64` and `prooflib-core`): AArch64
  verification tactics, symbolic execution, separation logic (`ProofLib`, plus opt-in
  `ProofLibArm64V4`, `ProofLibArm64V5`, `VDec`, `ProofLibFastExecArm64`), and opt-in regression
  tests (`ProofLib.Arm64.Testing`).
- `ProofLib/X86/lakefile.toml` (`prooflib-x86`, requires `asm-core`, `x86`, and `prooflib-core`):
  x86-64 verification tactics (`ProofLibX86`) and opt-in regression tests (`ProofLibX86Testing`).
- `Arm64/Testing/lakefile.toml` (`arm64-testing`) and `X86/Testing/lakefile.toml` (`x86-testing`):
  standalone opt-in ISA/loader/syscall conformance & regression test packages (not required by
  this root workspace).
- `VerifiedLibraries/`: split into pure-TOML `VerifiedLibraries/Core` (`verified-libraries-core`,
  zero ISA deps), `VerifiedLibraries/Arm64` (`verified-libraries-arm64`, public AArch64 runtime
  libraries: `Musl`, `MuslRust`, `Mallocng`, `RustStd`, `CxxAbi`, `Libcxx`),
  `VerifiedLibraries/Arm64Internal` (`verified-libraries-arm64-internal`), `VerifiedLibraries/X86`
  (`verified-libraries-x86`, zero Arm64 deps), and
  `VerifiedLibraries/Alloc` (`verified-alloc`).
- `Equivalence/lakefile.toml` (`equivalence`, requires `prooflib-arm64`): program-equivalence
  theory over placed ARM64 code (`Equivalence.Spec.*` trusted vocabulary, `Equivalence.Proofs.*`
  untrusted lemmas); not required by this root package.
- `CaseStudies/<Lib>/lakefile.lean` (`casestudy-<lib>`): pairwise-independent standalone
  verification campaigns.

External single-ISA consumers should `require` the highest single-ISA package they need directly
(e.g. `subDir = "Arm64"`, `"X86"`, `"ProofLib/Arm64"`, `"ProofLib/X86"`,
`"VerifiedLibraries/Arm64"`, or `"VerifiedLibraries/X86"`). This thin root `lakefile.lean`
provides workspace-wide `lake run sanitize` across all packages.
-/

open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let mut scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

include_lake_file "scripts/LakeExports.lean"

/-- Discover standalone case-study package directories under `dir / "CaseStudies"`. -/
def discoverCaseStudyDirs (dir : FilePath) : IO (Array FilePath) := do
  let csDir := dir / "CaseStudies"
  unless ← csDir.pathExists do return #[]
  let entries ← try csDir.readDir catch _ => pure #[]
  let mut out : Array FilePath := #[]
  for entry in entries do
    if !entry.fileName.startsWith "_" && !entry.fileName.startsWith "." then
      if (← entry.path.isDir) && (← (entry.path / "lakefile.lean").pathExists) then
        out := out.push entry.path
  return out

/-- Fixed workspace subpackage directories (both AArch64 and x86-64, plus shared/opt-in). -/
def workspaceSubpackageDirs (dir : FilePath) : Array FilePath := #[
  dir / "AsmCore",
  dir / "Arm64",
  dir / "Arm64" / "Testing",
  dir / "X86",
  dir / "X86" / "Testing",
  dir / "ProofLib" / "Core",
  dir / "ProofLib" / "Arm64",
  dir / "ProofLib" / "X86",
  dir / "VerifiedLibraries" / "Core",
  dir / "VerifiedLibraries" / "Arm64",
  dir / "VerifiedLibraries" / "Arm64Internal",
  dir / "VerifiedLibraries" / "X86",
  dir / "VerifiedLibraries" / "Alloc",
  dir / "VerifiedLibraries",
  dir / "Equivalence"
]

/-- Subpackage directories whose `lakefile.lean` includes `scripts/LakeExports.lean`. -/
def lakeExportsSubpackageDirs (dir : FilePath) : Array FilePath := #[
  dir,
  dir / "VerifiedLibraries" / "Arm64",
  dir / "VerifiedLibraries" / "Arm64Internal",
  dir / "VerifiedLibraries" / "X86",
  dir / "VerifiedLibraries" / "Alloc",
  dir / "VerifiedLibraries"
]

/-- Remove any stray subpackage artifacts from the root `.lake/build` directory and evict any
module in any workspace subpackage or `CaseStudies/*/.lake/build` whose `.olean.hash` or Lean
toolchain githash disagrees with its `.trace`. -/
def sanitizeSubpackageBuilds (dir : FilePath) : IO Unit := do
  -- 1. Remove any stray subpackage artifacts from root `.lake/build` so they cannot shadow
  --    subpackage `.olean`s.
  let rootLibLean := dir / ".lake" / "build" / "lib" / "lean"
  let rootIr := dir / ".lake" / "build" / "ir"
  for ext in #["olean", "olean.hash", "ilean", "ilean.hash", "trace"] do
    removeFileIfExists ((rootLibLean / "AsmCore").withExtension ext)
    removeFileIfExists ((rootLibLean / "Arm64").withExtension ext)
    removeFileIfExists ((rootLibLean / "Arm64" / "Legacy").withExtension ext)
    removeFileIfExists ((rootLibLean / "X86").withExtension ext)
    removeFileIfExists ((rootLibLean / "Specs").withExtension ext)
    removeFileIfExists ((rootLibLean / "Specs" / "Codec").withExtension ext)
    removeFileIfExists ((rootLibLean / "SpecsX86").withExtension ext)
    removeFileIfExists ((rootLibLean / "ProofLib").withExtension ext)
    removeFileIfExists ((rootLibLean / "Iris").withExtension ext)
    removeFileIfExists ((rootLibLean / "Arm64" / "Testing").withExtension ext)
    removeFileIfExists ((rootLibLean / "X86" / "Testing").withExtension ext)
    removeFileIfExists ((rootLibLean / "Equivalence").withExtension ext)
    removeFileIfExists ((rootLibLean / "VerifiedLibraries").withExtension ext)
  for ext in #["c", "setup.json"] do
    removeFileIfExists ((rootIr / "AsmCore").withExtension ext)
    removeFileIfExists ((rootIr / "Arm64").withExtension ext)
    removeFileIfExists ((rootIr / "Arm64" / "Legacy").withExtension ext)
    removeFileIfExists ((rootIr / "X86").withExtension ext)
    removeFileIfExists ((rootIr / "Specs").withExtension ext)
    removeFileIfExists ((rootIr / "Specs" / "Codec").withExtension ext)
    removeFileIfExists ((rootIr / "SpecsX86").withExtension ext)
    removeFileIfExists ((rootIr / "ProofLib").withExtension ext)
    removeFileIfExists ((rootIr / "Iris").withExtension ext)
    removeFileIfExists ((rootIr / "Arm64" / "Testing").withExtension ext)
    removeFileIfExists ((rootIr / "X86" / "Testing").withExtension ext)
    removeFileIfExists ((rootIr / "Equivalence").withExtension ext)
    removeFileIfExists ((rootIr / "VerifiedLibraries").withExtension ext)
  removeDirAllIfExists (rootLibLean / "AsmCore")
  removeDirAllIfExists (rootIr / "AsmCore")
  removeDirAllIfExists (rootLibLean / "Arm64" / "Trusted")
  removeDirAllIfExists (rootIr / "Arm64" / "Trusted")
  removeDirAllIfExists (rootLibLean / "Arm64" / "Legacy")
  removeDirAllIfExists (rootIr / "Arm64" / "Legacy")
  removeDirAllIfExists (rootLibLean / "X86")
  removeDirAllIfExists (rootIr / "X86")
  removeDirAllIfExists (rootLibLean / "Specs")
  removeDirAllIfExists (rootIr / "Specs")
  removeDirAllIfExists (rootLibLean / "SpecsX86")
  removeDirAllIfExists (rootIr / "SpecsX86")
  removeDirAllIfExists (rootLibLean / "Arm64" / "Testing")
  removeDirAllIfExists (rootIr / "Arm64" / "Testing")
  removeDirAllIfExists (rootLibLean / "ProofLib")
  removeDirAllIfExists (rootIr / "ProofLib")
  removeDirAllIfExists (rootLibLean / "Iris")
  removeDirAllIfExists (rootIr / "Iris")
  removeDirAllIfExists (rootLibLean / "Batteries")
  removeDirAllIfExists (rootIr / "Batteries")
  removeDirAllIfExists (rootLibLean / "Equivalence")
  removeDirAllIfExists (rootIr / "Equivalence")
  removeDirAllIfExists (rootLibLean / "VerifiedLibraries")
  removeDirAllIfExists (rootIr / "VerifiedLibraries")
  -- 2. Evict any cached `<pkg>/.lake/config/*/lakefile.olean.trace` whose `.lakeExports.hash`
  --    stamp disagrees with `scripts/LakeExports.lean` (`include_lake_file` is not tracked by
  --    Lake's built-in `configHash`).
  let exportsHash ← match (← IO.FS.readFile (dir / "scripts" / "LakeExports.lean") |>.toBaseIO) with
    | .ok src => pure (Hash.ofText src).hex
    | .error _ => pure ""
  let csDirs ← discoverCaseStudyDirs dir
  for pkgDir in lakeExportsSubpackageDirs dir ++ csDirs do
    let cfgDir := pkgDir / ".lake" / "config"
    if ← cfgDir.pathExists then
      let stampPath := cfgDir / ".lakeExports.hash"
      let stampOk ← match (← IO.FS.readFile stampPath |>.toBaseIO) with
        | .ok s => pure (!exportsHash.isEmpty && s.trimAscii.toString == exportsHash)
        | .error _ => pure false
      unless stampOk do
        for entry in (← try cfgDir.readDir catch _ => pure #[]) do
          if ← entry.path.isDir then
            removeFileIfExists (entry.path / "lakefile.olean.trace")
        if !exportsHash.isEmpty then
          let _ ← IO.FS.writeFile stampPath exportsHash |>.toBaseIO
  -- 3. Evict any module in any workspace subpackage, the root package, or any `CaseStudies/<Lib>`
  --    package whose `.olean.hash` or Lean toolchain githash disagrees with its `.trace`.
  for subPkg in workspaceSubpackageDirs dir do
    if ← (subPkg / ".lake" / "build").pathExists then
      sanitizePackageBuildDir (subPkg / ".lake" / "build")
  sanitizePackageBuildDir (dir / ".lake" / "build")
  for csPkg in csDirs do
    sanitizePackageBuildDir (csPkg / ".lake" / "build")

/-- Check whether a Lake build lock file in any workspace package exists or a `lake build`
process is currently running in this workspace. -/
def checkNoActiveLakeBuild (dir : FilePath) : IO (Option String) := do
  let csDirs ← discoverCaseStudyDirs dir
  let allPkgDirs := (#[dir] ++ workspaceSubpackageDirs dir) ++ csDirs
  for pkgDir in allPkgDirs do
    for relLock in #[FilePath.mk ".lake" / "build" / "lake.lock", FilePath.mk ".lake" / "config" / "lakefile.olean.lock"] do
      let lockFile := pkgDir / relLock
      if ← lockFile.pathExists then
        return some s!"lock file '{lockFile}' is present"
  let procDir : FilePath := "/proc"
  if ← procDir.pathExists then
    let mut pkgDirs : Array FilePath := #[]
    for d in allPkgDirs do
      if let some rp ← (try some <$> IO.FS.realPath d catch _ => pure none) then
        pkgDirs := pkgDirs.push rp
    let entries ← try procDir.readDir catch _ => pure #[]
    for entry in entries do
      if !entry.fileName.isEmpty && entry.fileName.all Char.isDigit then
        let cmdlineRaw ← try IO.FS.readFile (entry.path / "cmdline") catch _ => pure ""
        let args := cmdlineRaw.splitOn "\x00" |>.filter (!·.isEmpty)
        let isLakeBuild :=
          args.any (fun a => a == "lake" || a.endsWith "/lake") && args.contains "build"
        if isLakeBuild then
          if let some procCwd ← (try some <$> IO.FS.realPath (entry.path / "cwd") catch _ => pure none) then
            if pkgDirs.contains procCwd then
              return some s!"an active 'lake build' process (PID {entry.fileName}) is running in '{procCwd}'"
  return none

/-- Scan all workspace package build directories (`AsmCore`, `Arm64`, `Arm64/Testing`, `X86`,
`X86/Testing`, `ProofLib/{Core,Arm64,X86}`, `VerifiedLibraries/{Core,Arm64,Arm64Internal,X86,Alloc}`,
`Equivalence`, `.lake/build`, and `CaseStudies/*/.lake/build`), remove stray subpackage artifacts
from root `.lake/build`, and evict any module whose `.olean`, `.olean.hash`, `.ilean`,
`.ilean.hash`, `.trace`, or `ir/*.c` artifacts are missing or out of sync.

Run explicitly via `lake run sanitize` (or `lake run sanitize --clean` to wipe all package build
directories for a full clean rebuild). Do not run concurrently with `lake build`. -/
script sanitize (args) do
  if let some reason ← checkNoActiveLakeBuild __dir__ then
    IO.eprintln s!"error: refusing to run 'lake run sanitize' while a build is active ({reason}). Wait for 'lake build' to finish first."
    return 1
  if args.contains "--clean" then
    for subPkg in workspaceSubpackageDirs __dir__ do
      removeDirAllIfExists (subPkg / ".lake" / "build")
    removeDirAllIfExists (__dir__ / ".lake" / "build")
    for csPkg in (← discoverCaseStudyDirs __dir__) do
      removeDirAllIfExists (csPkg / ".lake" / "build")
  else
    sanitizeSubpackageBuilds __dir__
  return 0

package «asm-verify» where
  version := v!"0.1.0"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require «asm-core» from "AsmCore"
require arm64 from "Arm64"
require «prooflib-core» from "ProofLib/Core"
require «prooflib-arm64» from "ProofLib/Arm64"

meta if get_config? env = some "dev" then
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "v4.37.0"

/-- No-op root `rustExports` target for backward compatibility (`VerifiedLibraries` and each
`CaseStudies/<Lib>` package own their own `rustExports` target). -/
target rustExports _pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  return #[]
