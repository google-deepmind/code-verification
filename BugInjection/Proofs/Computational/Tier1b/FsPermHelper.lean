/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import LibsignalBinary.Specifications.SignalSession.CliProcess

/-!
# File-Order Invariance for `ElfImage.loadState`, `cliRun`, and `SampleNTT`

Two CLI `Inputs` with identical `argv`, `stdin`, `dirs`, and final file-entry
map (even when `files` entries appear in a different order) produce the exact
same initial `Arm64.State` under `ElfImage.loadState (cliProcessInputs ·)`,
and therefore the same `cliRun` outcome and `CliReachesSampleNttStuckKeygen`
truth value.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1b.FsPermHelper

open Arm64 (FsEntry FsPath FsState MAX_LFS_FILESIZE hasDotDot hasLeadingSlash
  normalizePath)
open Arm64.Process (ElfImage ProcessInputs initFsState)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen Inputs
  cliProcessInputs cliRun)

/-- Flatten the `(path, entry)` writes performed by `initFsState` for `files`. -/
def fileSetOps (files : List (String × List (BitVec 8))) :
    List (FsPath × FsEntry) :=
  files.flatMap fun (p, bs) =>
    ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast.map (·, .dir)) ++
    [(normalizePath p, .file bs)]

/-- Last-write-wins lookup on a flattened `fileSetOps` list. -/
def lastOpVal (ops : List (FsPath × FsEntry)) (k : FsPath) : Option FsEntry :=
  (ops.reverse.find? (·.1 == k)).map Prod.snd

/-- Boolean check that two `files` lists write identical final `FsState` maps. -/
def checkSameFileOps (f1 f2 : List (String × List (BitVec 8))) : Bool :=
  let o1 := fileSetOps f1
  let o2 := fileSetOps f2
  o1.all (fun kv => decide (lastOpVal o1 kv.1 = lastOpVal o2 kv.1)) &&
  o2.all (fun kv => decide (lastOpVal o1 kv.1 = lastOpVal o2 kv.1))

/-- Boolean check matching `ElfImage.loadState`'s per-file validation guard. -/
def checkFilesLoadable (files : List (String × List (BitVec 8))) : Bool :=
  !files.any (fun (p, bs) =>
    hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))

theorem applyOps_entries (ops : List (FsPath × FsEntry)) (fs : FsState)
    (q : FsPath) :
    (ops.foldl (fun acc kv => acc.setEntry kv.1 (some kv.2)) fs).entries q =
      match lastOpVal ops q with
      | some v => some v
      | none => fs.entries q := by
  induction ops generalizing fs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rw [List.foldl_cons, ih]
    unfold lastOpVal
    rw [List.reverse_cons, List.find?_append]
    cases hfind : rest.reverse.find? (·.1 == q) with
    | some p => simp
    | none =>
      simp only [Option.none_or, List.find?_cons]
      by_cases hkq : (k == q) = true
      · have heq : q = k := (beq_iff_eq.mp hkq).symm
        subst heq
        simp [FsState.setEntry]
      · have hne : q ≠ k := fun heq => hkq (by rw [heq]; exact beq_self_eq_true _)
        simp [hkq, hne, FsState.setEntry]

private theorem addOneFile_eq_foldl (fs : FsState) (p : String)
    (bs : List (BitVec 8)) :
    (let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some FsEntry.dir)) fs;
      withAnc.setFile p (some (FsEntry.file bs))) =
    ((((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast.map
        (fun x => (x, FsEntry.dir))) ++
      [(normalizePath p, FsEntry.file bs)]) : List (FsPath × FsEntry)).foldl
      (fun acc kv => acc.setEntry kv.1 (some kv.2)) fs := by
  rw [List.foldl_append, List.foldl_map]
  rfl

theorem foldl_files_eq_applyOps (files : List (String × List (BitVec 8)))
    (fs : FsState) :
    files.foldl
      (fun acc (p, bs) =>
        let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
          (fun a pref => a.setEntry pref (some .dir)) acc
        withAnc.setFile p (some (.file bs))) fs =
    (fileSetOps files).foldl (fun acc kv => acc.setEntry kv.1 (some kv.2)) fs := by
  induction files generalizing fs with
  | nil => rfl
  | cons pb rest ih =>
    rcases pb with ⟨p, bs⟩
    rw [List.foldl_cons]
    have hstep := addOneFile_eq_foldl fs p bs
    dsimp only at hstep ⊢
    rw [hstep, ih]
    simp only [fileSetOps, List.flatMap_cons, List.foldl_append]

private theorem lastOpVal_eq_of_check {f1 f2 : List (String × List (BitVec 8))}
    (hchk : checkSameFileOps f1 f2 = true) (q : FsPath) :
    lastOpVal (fileSetOps f1) q = lastOpVal (fileSetOps f2) q := by
  unfold checkSameFileOps at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨h1, h2⟩
  cases hq1 : lastOpVal (fileSetOps f1) q with
  | some v1 =>
    have hq1' := hq1
    unfold lastOpVal at hq1'
    rw [Option.map_eq_some_iff] at hq1'
    rcases hq1' with ⟨kv, hfind, _⟩
    have hmem : kv ∈ fileSetOps f1 :=
      List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    have hkeq : kv.1 = q :=
      beq_iff_eq.mp (List.find?_some (p := fun x : FsPath × FsEntry => x.1 == q) hfind)
    have hsame := of_decide_eq_true (h1 kv hmem)
    rw [hkeq, hq1] at hsame
    exact hsame
  | none =>
    cases hq2 : lastOpVal (fileSetOps f2) q with
    | none => rfl
    | some v2 =>
      have hq2' := hq2
      unfold lastOpVal at hq2'
      rw [Option.map_eq_some_iff] at hq2'
      rcases hq2' with ⟨kv, hfind, _⟩
      have hmem : kv ∈ fileSetOps f2 :=
        List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
      have hkeq : kv.1 = q :=
        beq_iff_eq.mp (List.find?_some (p := fun x : FsPath × FsEntry => x.1 == q) hfind)
      have hsame := of_decide_eq_true (h2 kv hmem)
      rw [hkeq, hq1, hq2] at hsame
      exact hsame

private theorem initFsState_eq_of_same_fileOps {i1 i2 : Inputs}
    (hdirs : i1.dirs = i2.dirs) (hstdin : i1.stdin = i2.stdin)
    (hchk : checkSameFileOps i1.files i2.files = true) :
    initFsState (cliProcessInputs i1) = initFsState (cliProcessInputs i2) := by
  unfold initFsState cliProcessInputs CryptoVerification.SignalSession.processInputs
  dsimp only
  rw [hdirs, hstdin]
  set withDirs := i2.dirs.foldl
    (fun fs d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : FsState)
  have hwf :
      i1.files.foldl
        (fun fs (p, bs) =>
          let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
            (fun acc pref => acc.setEntry pref (some .dir)) fs
          withAnc.setFile p (some (.file bs))) withDirs =
      i2.files.foldl
        (fun fs (p, bs) =>
          let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
            (fun acc pref => acc.setEntry pref (some .dir)) fs
          withAnc.setFile p (some (.file bs))) withDirs := by
    rw [foldl_files_eq_applyOps, foldl_files_eq_applyOps]
    have hfds : ∀ (ops : List (FsPath × FsEntry)) (fs : FsState),
        (ops.foldl (fun acc kv => acc.setEntry kv.1 (some kv.2)) fs).fds = fs.fds ∧
        (ops.foldl (fun acc kv => acc.setEntry kv.1 (some kv.2)) fs).stdin = fs.stdin := by
      intro ops
      induction ops with
      | nil => intro fs; exact ⟨rfl, rfl⟩
      | cons kv rest ih =>
        intro fs
        rw [List.foldl_cons]
        exact ih (fs.setEntry kv.1 (some kv.2))
    have h1 := hfds (fileSetOps i1.files) withDirs
    have h2 := hfds (fileSetOps i2.files) withDirs
    cases hA : (fileSetOps i1.files).foldl
        (fun acc kv => acc.setEntry kv.1 (some kv.2)) withDirs with
    | mk e1 s1 f1 =>
      cases hB : (fileSetOps i2.files).foldl
          (fun acc kv => acc.setEntry kv.1 (some kv.2)) withDirs with
      | mk e2 s2 f2 =>
        rw [hA] at h1; rw [hB] at h2
        dsimp only at h1 h2
        congr 1
        · funext q
          have he1 := applyOps_entries (fileSetOps i1.files) withDirs q
          have he2 := applyOps_entries (fileSetOps i2.files) withDirs q
          rw [hA] at he1; rw [hB] at he2
          dsimp only at he1 he2
          rw [he1, he2, lastOpVal_eq_of_check hchk q]
        · exact h1.2.trans h2.2.symm
        · exact h1.1.trans h2.1.symm
  rw [hwf]

/-- Two `Inputs` with the same `argv`, `dirs`, `stdin`, loadable `files`, and
identical final file map load to the exact same `Arm64.State`. -/
theorem loadState_eq_of_same_files (elf : ElfImage) {i1 i2 : Inputs}
    (hargv : i1.argv = i2.argv) (hdirs : i1.dirs = i2.dirs)
    (hstdin : i1.stdin = i2.stdin)
    (hl1 : checkFilesLoadable i1.files = true)
    (hl2 : checkFilesLoadable i2.files = true)
    (hchk : checkSameFileOps i1.files i2.files = true) :
    elf.loadState (cliProcessInputs i1) = elf.loadState (cliProcessInputs i2) := by
  have hfs := initFsState_eq_of_same_fileOps hdirs hstdin hchk
  have ha1 : (cliProcessInputs i1).files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    unfold checkFilesLoadable at hl1; simpa [cliProcessInputs,
      CryptoVerification.SignalSession.processInputs] using hl1
  have ha2 : (cliProcessInputs i2).files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    unfold checkFilesLoadable at hl2; simpa [cliProcessInputs,
      CryptoVerification.SignalSession.processInputs] using hl2
  have hd : (cliProcessInputs i1).dirs = (cliProcessInputs i2).dirs := hdirs
  have hinit : (cliProcessInputs i1).init = (cliProcessInputs i2).init := rfl
  have hstack :
      Arm64.Process.buildInitialStack elf (cliProcessInputs i1) =
      Arm64.Process.buildInitialStack elf (cliProcessInputs i2) := by
    unfold Arm64.Process.buildInitialStack cliProcessInputs
      CryptoVerification.SignalSession.processInputs
    rw [hargv]
  unfold ElfImage.loadState
  rw [hd, ha1, ha2, hstack, hinit, hfs]

/-- Identical `loadState` implies identical `cliRun` outcomes. -/
theorem cliRun_eq_of_loadState_eq {elf : ElfImage} {i1 i2 : Inputs}
    (h : elf.loadState (cliProcessInputs i1) = elf.loadState (cliProcessInputs i2)) :
    cliRun elf i1 = cliRun elf i2 := by
  classical
  have hpred : (fun o => CryptoVerification.SignalSession.CliRunsTo elf i1 o) =
      (fun o => CryptoVerification.SignalSession.CliRunsTo elf i2 o) := by
    funext o
    exact propext (by simp [CryptoVerification.SignalSession.CliRunsTo, h])
  have aux : ∀ P Q : CryptoVerification.SignalSession.Outcome → Prop, P = Q →
      (if h : ∃ o, P o then some (Classical.choose h) else none) =
      (if h : ∃ o, Q o then some (Classical.choose h) else none) := by
    rintro P _ rfl; rfl
  exact aux _ _ hpred

/-- Explicit formula for `(initFsState (cliProcessInputs i)).files p` in terms
of `lastOpVal (fileSetOps i.files)`. -/
theorem initFsState_files_eq (i : Inputs) (p : String) :
    (initFsState (cliProcessInputs i)).files p =
      let q := normalizePath p
      if q.isEmpty then some .dir
      else
        match lastOpVal (fileSetOps i.files) q with
        | some v => some v
        | none =>
          (i.dirs.foldl
            (fun fs d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
              (fun acc pref => acc.setEntry pref (some .dir)) fs)
            ({} : FsState)).entries q := by
  unfold FsState.files FsState.getEntry initFsState cliProcessInputs
    CryptoVerification.SignalSession.processInputs
  dsimp only
  split
  · rfl
  · simp only [FsState.setFd]
    rw [foldl_files_eq_applyOps, applyOps_entries]

/-- Identical `loadState` implies equivalent `CliReachesSampleNttStuckKeygen`. -/
theorem sampleNttStuckKeygen_iff_of_loadState_eq {elf : ElfImage} {i1 i2 : Inputs}
    (h : elf.loadState (cliProcessInputs i1) = elf.loadState (cliProcessInputs i2)) :
    CliReachesSampleNttStuckKeygen elf i1 ↔ CliReachesSampleNttStuckKeygen elf i2 := by
  simp [CliReachesSampleNttStuckKeygen, h]

end BugInjection.Proofs.Computational.Tier1b.FsPermHelper
