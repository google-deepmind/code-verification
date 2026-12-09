/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore

/-!
# Specification Bridge for Spec-Free `CliExec` Evaluators (`PlacedExecSpec`)

Connects the spec-free `Arm64`-only `FastCliInputs`, `FastFs`, `PlacedExecCore`, and
`ElfFullSpecPlacedCore` definitions to `CryptoVerification.SignalSession` (`Inputs`,
`cliProcessInputs`, `fsView`, `filesOf`, `OutcomeMatchesProcess`, and `cliAbortStderrBanners`).
Generated `Call*/C*.lean` and `Call*/Ckpt*.lean` modules never import this file.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec

public section

set_option autoImplicit false

open Arm64 (ExecStatus FsPath FsState State normalizePath)
open Arm64.Process (ElfImage ProcessOutcome)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess cliAbortStderrBanners cliProcessInputs filesOf fsView
  rustPanicBanner stdioPaths
)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (
  FastFs fastFsMatchesFilesOf fastStdioPaths fileBytesAt_eq_none_of_not_mem initFastFs
  initFastFs_agrees
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  PrebuiltElfPlaced checkFastAborted checkFastExited checkFastExited0 fastAbortStderrBanners
  fastRustPanicBanner initFastStateFromBasePlacedProcess isExitedWith isSignaledWith sigAbrt
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  initFastStateFromBasePlacedProcess_congr
)

/-- Convert a spec-free `FastCliInputs` record to `CryptoVerification.SignalSession.Inputs`. -/
@[expose] def toCliInputs (r : FastCliInputs) : Inputs where
  argv  := r.argv
  dirs  := r.dirs
  files := r.files
  stdin := r.stdin

theorem cliProcessInputs_toCliInputs (r : FastCliInputs) :
    cliProcessInputs (toCliInputs r) = r.toProcessInputs := rfl

theorem fastStdioPaths_eq : fastStdioPaths = stdioPaths := rfl

private theorem fsView_eq_fileBytesAt {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs)
    (p : String) :
    fsView fs p = ffs.fileBytesAt (normalizePath p) := by
  simp only [fsView, FastFs.fileBytesAt, fastStdioPaths_eq, ← FastFs.files_eq h p, FastFs.files,
    List.contains_iff_mem]
  by_cases hm : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rcases ffs.getEntry (normalizePath p) with _ | ⟨_ | _⟩ <;> rfl

theorem fastFsMatchesFilesOf_sound {ffs : FastFs} {fs : FsState}
    {expected : List (String × List (BitVec 8))}
    (hag : ffs.Agrees fs) (hm : fastFsMatchesFilesOf ffs expected = true) :
    fsView fs = filesOf expected := by
  funext p
  unfold filesOf
  have hexp := initFastFs_agrees { files := expected }
  rw [fsView_eq_fileBytesAt hag p, fsView_eq_fileBytesAt hexp p]
  unfold fastFsMatchesFilesOf at hm
  simp only [List.all_eq_true] at hm
  by_cases hmem : normalizePath p ∈
      ffs.entries.map Prod.fst ++ (initFastFs { files := expected }).entries.map Prod.fst
  · exact eq_of_beq (hm (normalizePath p) hmem)
  · simp only [List.mem_append, not_or] at hmem
    rw [fileBytesAt_eq_none_of_not_mem hmem.1, fileBytesAt_eq_none_of_not_mem hmem.2]

/-- Spec-typed wrapper around `initFastStateFromBasePlacedProcess`. -/
@[expose] def initFastStateFromBasePlaced (elf : ElfImage) (pb : PrebuiltElfPlaced) (inp : Inputs) :
    Option FastState :=
  initFastStateFromBasePlacedProcess elf pb (cliProcessInputs inp)

/-- `initFastStateFromBasePlaced` depends on `elf` only through `(entry, phdrVaddr, phent, phnum, brkStart)`. -/
theorem initFastStateFromBasePlaced_congr {e1 e2 : ElfImage} (pb : PrebuiltElfPlaced) (inp : Inputs)
    (hentry : e1.entry = e2.entry) (hphdr : e1.phdrVaddr = e2.phdrVaddr)
    (hphent : e1.phent = e2.phent) (hphnum : e1.phnum = e2.phnum)
    (hbrk : e1.brkStart = e2.brkStart) :
    initFastStateFromBasePlaced e1 pb inp = initFastStateFromBasePlaced e2 pb inp :=
  initFastStateFromBasePlacedProcess_congr pb (cliProcessInputs inp) hentry hphdr hphent hphnum hbrk

theorem fastRustPanicBanner_eq : fastRustPanicBanner = rustPanicBanner := rfl

theorem fastAbortStderrBanners_eq : fastAbortStderrBanners = cliAbortStderrBanners := by
  simp only [fastAbortStderrBanners, cliAbortStderrBanners, fastRustPanicBanner_eq]

theorem checkFastExited_sound
    {fs : FastState} {sf : State} {code : BitVec 64}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : fs.Agrees sf)
    (hchk : checkFastExited fs code expectedStdout expectedFiles = true) :
    sf.status = .Exited code ∧
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState code sf) := by
  unfold checkFastExited at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hexit, hstdout⟩, hstderr⟩, hfiles⟩
  have hst : sf.status = .Exited code := by
    rw [← hag.status]
    cases h : fs.status <;> simp [isExitedWith, h] at hexit
    exact congrArg ExecStatus.Exited hexit
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = expectedStdout := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_eq : ProcessOutcome.traceStreamBytes .stderr sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstderr
  have hfs_eq : fsView sf.fs = filesOf expectedFiles :=
    fastFsMatchesFilesOf_sound hag.fs hfiles
  exact ⟨hst, rfl, rfl, hout_eq, herr_eq, hfs_eq⟩

theorem checkFastExited0_sound
    {fs : FastState} {sf : State}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hag : fs.Agrees sf)
    (hchk : checkFastExited0 fs expectedStdout expectedFiles = true) :
    sf.status = .Exited 0#64 ∧
      OutcomeMatchesProcess
        (.exited 0 expectedStdout (filesOf expectedFiles))
        (ProcessOutcome.ofState 0#64 sf) :=
  checkFastExited_sound hag hchk

theorem checkFastAborted_sound
    {fs : FastState} {sf : State}
    (hag : fs.Agrees sf)
    (hchk : checkFastAborted fs = true) :
    sf.status = .Signaled sigAbrt ∧
      OutcomeMatchesProcess .aborted (ProcessOutcome.ofSignal sigAbrt sf) := by
  unfold checkFastAborted at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsig, hstdout⟩, hstderr⟩
  have hst : sf.status = .Signaled sigAbrt := by
    rw [← hag.status]
    cases h : fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg ExecStatus.Signaled hsig
  have hout_eq : ProcessOutcome.traceStreamBytes .stdout sf.trace = [] := by
    rw [← hag.trace]
    exact eq_of_beq hstdout
  have herr_mem : ProcessOutcome.traceStreamBytes .stderr sf.trace ∈ cliAbortStderrBanners := by
    rw [← hag.trace, ← fastAbortStderrBanners_eq]
    exact List.contains_iff_mem.mp hstderr
  exact ⟨hst, rfl, rfl, hout_eq, herr_mem⟩

end

end Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec
