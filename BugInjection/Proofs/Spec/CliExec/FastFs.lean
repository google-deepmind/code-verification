/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.State
public import Arm64.Trusted.ISA.Memory
public import Arm64.Trusted.Process.Loader
public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux

/-!
# Closure-Free File-System State (`FastFs`)

Backs `Arm64.FsState` with association lists (`assocLookup`, `assocSet`), constructs initial process
file systems (`initFastFs`), and decides `fsView fs = filesOf expected` via `fastFsMatchesFilesOf`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastFs

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (fsView filesOf stdioPaths)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedListSpine withForcedListSpine_eq)

def assocLookup {α β : Type} [BEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocLookup k rest

def assocSet {α β : Type} [BEq α] (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else (k', v') :: assocSet k v rest

theorem assocLookup_assocSet {α β : Type} [BEq α] [LawfulBEq α]
    (k q : α) (v : β) (xs : List (α × β)) :
    assocLookup q (assocSet k v xs) = if q == k then some v else assocLookup q xs := by
  induction xs with
  | nil =>
    simp only [assocSet, assocLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocSet]
    by_cases hkk : (k == k') = true
    · have hk_eq : k = k' := eq_of_beq hkk
      subst hk_eq
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup]
      cases (q == k) <;> rfl
    · simp only [Bool.not_eq_true] at hkk
      simp only [hkk, Bool.false_eq_true, ↓reduceIte, assocLookup, ih]
      by_cases hqk' : (q == k') = true
      · have hq_eq : q = k' := eq_of_beq hqk'
        subst hq_eq
        have hqk : (q == k) = false :=
          Bool.eq_false_iff.mpr fun h => by
            have h1 : q = k := eq_of_beq h
            subst h1
            simp at hkk
        simp [hqk]
      · simp only [Bool.not_eq_true] at hqk'
        simp [hqk']

theorem assocLookup_eq_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {q : α} {xs : List (α × β)} (h : q ∉ xs.map Prod.fst) :
    assocLookup q xs = none := by
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hqk' : (q == k') = false :=
      Bool.eq_false_iff.mpr fun hb => h.1 (eq_of_beq hb)
    simp only [assocLookup, hqk', Bool.false_eq_true, ↓reduceIte]
    exact ih h.2


/-- Closure-free file-system and file-descriptor state corresponding to `Arm64.FsState`. -/
structure FastFs where
  entries : List (FsPath × Option FsEntry) := []
  stdin   : List (BitVec 8) := []
  fds     : List (BitVec 64 × Option FdEntry) := []

@[inline] def withForcedFastFs {α : Type} (ffs : FastFs) (k : FastFs → α) : α :=
  match ffs with
  | ⟨es, si, fds⟩ =>
    withForcedListSpine es fun es' =>
    withForcedListSpine si fun si' =>
    withForcedListSpine fds fun fds' =>
      k ⟨es', si', fds'⟩

@[simp] theorem withForcedFastFs_eq {α : Type} (ffs : FastFs) (k : FastFs → α) :
    withForcedFastFs ffs k = k ffs := by
  rcases ffs with ⟨es, si, fds⟩
  simp [withForcedFastFs]

namespace FastFs

def getEntry (ffs : FastFs) (p : FsPath) : Option FsEntry :=
  if p.isEmpty then some .dir else (assocLookup p ffs.entries).join

def setEntry (ffs : FastFs) (p : FsPath) (e : Option FsEntry) : FastFs :=
  match ffs with
  | ⟨es, si, fds⟩ =>
    withForcedListSpine (assocSet p e es) fun es' => ⟨es', si, fds⟩

def files (ffs : FastFs) (path : String) : Option FsEntry :=
  ffs.getEntry (normalizePath path)

def setFile (ffs : FastFs) (path : String) (e : Option FsEntry) : FastFs :=
  ffs.setEntry (normalizePath path) e

def getFd (ffs : FastFs) (fd : BitVec 64) : Option FdEntry :=
  (assocLookup fd ffs.fds).join

def setFd (ffs : FastFs) (fd : BitVec 64) (e : Option FdEntry) : FastFs :=
  match ffs with
  | ⟨es, si, fds⟩ =>
    withForcedListSpine (assocSet fd e fds) fun fds' => ⟨es, si, fds'⟩


/-- Extensional agreement between `ffs : FastFs` and `fs : Arm64.FsState`. -/
def Agrees (ffs : FastFs) (fs : FsState) : Prop :=
  (∀ q : FsPath, q.isEmpty = false → (assocLookup q ffs.entries).join = fs.entries q) ∧
  ffs.stdin = fs.stdin ∧
  (∀ fd : BitVec 64, (assocLookup fd ffs.fds).join = fs.fds fd)

theorem empty_agrees : ({} : FastFs).Agrees ({} : FsState) := by
  refine ⟨fun q hq => ?_, rfl, fun _ => rfl⟩
  simp [assocLookup, hq]

theorem getEntry_eq {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs) (p : FsPath) :
    ffs.getEntry p = fs.getEntry p := by
  simp only [getEntry, FsState.getEntry]
  cases hp : p.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.1 p hp
  · simp only [↓reduceIte]

theorem files_eq {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs) (path : String) :
    ffs.files path = fs.files path :=
  getEntry_eq h (normalizePath path)


theorem getFd_eq {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs) (fd : BitVec 64) :
    ffs.getFd fd = fs.fds fd :=
  h.2.2 fd

theorem setEntry_agrees {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs)
    (p : FsPath) (e : Option FsEntry) :
    (ffs.setEntry p e).Agrees (fs.setEntry p e) := by
  rcases ffs with ⟨es, si, fds⟩
  simp only [setEntry, withForcedListSpine_eq]
  refine ⟨fun q hq => ?_, h.2.1, h.2.2⟩
  simp only [FsState.setEntry, assocLookup_assocSet]
  cases hqp : (q == p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.1 q hq
  · simp only [↓reduceIte, Option.join_some]

theorem setFile_agrees {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs)
    (path : String) (e : Option FsEntry) :
    (ffs.setFile path e).Agrees (fs.setFile path e) :=
  setEntry_agrees h (normalizePath path) e

theorem setFd_agrees {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs)
    (fd : BitVec 64) (e : Option FdEntry) :
    (ffs.setFd fd e).Agrees (fs.setFd fd e) := by
  rcases ffs with ⟨es, si, fds⟩
  simp only [setFd, withForcedListSpine_eq]
  refine ⟨h.1, h.2.1, fun k => ?_⟩
  simp only [FsState.setFd, assocLookup_assocSet]
  cases hkf : (k == fd)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h.2.2 k
  · simp only [↓reduceIte, Option.join_some]

end FastFs

private theorem foldl_rel {α β γ : Type} (R : α → β → Prop)
    (f : α → γ → α) (g : β → γ → β)
    (hstep : ∀ a b x, R a b → R (f a x) (g b x)) :
    ∀ (xs : List γ) {a : α} {b : β}, R a b → R (xs.foldl f a) (xs.foldl g b)
  | [], _, _, h => h
  | x :: xs, _, _, h => foldl_rel R f g hstep xs (hstep _ _ x h)

/-- Closure-free counterpart of `Arm64.Process.initFsState`. -/
def initFastFs (inputs : ProcessInputs) : FastFs :=
  let withDirs := inputs.dirs.foldl
    (fun fs d => (FsPath.nonEmptyPrefixes (normalizePath d)).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs) ({} : FastFs)
  let withFiles := inputs.files.foldl
    (fun fs (p, bs) =>
      let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs
      withAnc.setFile p (some (.file bs))) withDirs
  let fs1 := withFiles.setFd 0#64 (some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio })
  let fs2 := fs1.setFd 1#64 (some { path := "", accMode := .wronly, append := true, offset := 0, kind := .stdio })
  { (fs2.setFd 2#64 (some { path := "", accMode := .wronly, append := true, offset := 0, kind := .stdio })) with
    stdin := inputs.stdin }

theorem initFastFs_agrees (inputs : ProcessInputs) :
    (initFastFs inputs).Agrees (initFsState inputs) := by
  unfold initFastFs initFsState
  dsimp only
  let stepDirF := fun (fs : FastFs) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
  let stepDirS := fun (fs : FsState) (d : String) =>
    (FsPath.nonEmptyPrefixes (normalizePath d)).foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
  have hdirs : FastFs.Agrees (inputs.dirs.foldl stepDirF {}) (inputs.dirs.foldl stepDirS {}) := by
    refine foldl_rel FastFs.Agrees stepDirF stepDirS (fun a b d hab => ?_) inputs.dirs FastFs.empty_agrees
    exact foldl_rel FastFs.Agrees _ _ (fun a' b' pref h' => FastFs.setEntry_agrees h' pref _)
      (FsPath.nonEmptyPrefixes (normalizePath d)) hab
  let stepFileF := fun (fs : FastFs) (pbs : String × List (BitVec 8)) =>
    (((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile pbs.1 (some (.file pbs.2))
  let stepFileS := fun (fs : FsState) (pbs : String × List (BitVec 8)) =>
    (((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile pbs.1 (some (.file pbs.2))
  have hfiles : FastFs.Agrees
      (inputs.files.foldl stepFileF (inputs.dirs.foldl stepDirF {}))
      (inputs.files.foldl stepFileS (inputs.dirs.foldl stepDirS {})) := by
    refine foldl_rel FastFs.Agrees stepFileF stepFileS (fun a b pbs hab => ?_) inputs.files hdirs
    apply FastFs.setFile_agrees
    exact foldl_rel FastFs.Agrees _ _ (fun a' b' pref h' => FastFs.setEntry_agrees h' pref _)
      ((FsPath.nonEmptyPrefixes (normalizePath pbs.1)).dropLast) hab
  let fd0 : Option FdEntry :=
    some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }
  let fd12 : Option FdEntry :=
    some { path := "", accMode := .wronly, append := true, offset := 0, kind := .stdio }
  have hfd2 := FastFs.setFd_agrees
    (FastFs.setFd_agrees (FastFs.setFd_agrees hfiles 0#64 fd0) 1#64 fd12) 2#64 fd12
  exact ⟨hfd2.1, rfl, hfd2.2.2⟩

/-- Regular-file contents at normalized path `q` (`none` on `stdioPaths` and directories). -/
def FastFs.fileBytesAt (ffs : FastFs) (q : FsPath) : Option (List (BitVec 8)) :=
  if (stdioPaths.map normalizePath).contains q then none
  else match ffs.getEntry q with
    | some (.file bs) => some bs
    | _ => none

private theorem fsView_eq_fileBytesAt {ffs : FastFs} {fs : FsState} (h : ffs.Agrees fs)
    (p : String) :
    fsView fs p = ffs.fileBytesAt (normalizePath p) := by
  simp only [fsView, FastFs.fileBytesAt, ← FastFs.files_eq h p, FastFs.files, List.contains_iff_mem]
  by_cases hm : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rcases ffs.getEntry (normalizePath p) with _ | ⟨_ | _⟩ <;> rfl

private theorem fileBytesAt_eq_none_of_not_mem {ffs : FastFs} {q : FsPath}
    (h : q ∉ ffs.entries.map Prod.fst) :
    ffs.fileBytesAt q = none := by
  simp only [FastFs.fileBytesAt]
  cases hc : (stdioPaths.map normalizePath).contains q
  · simp only [Bool.false_eq_true, ↓reduceIte, FastFs.getEntry]
    cases hq : q.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, assocLookup_eq_none_of_not_mem h, Option.join_none]
    · simp only [↓reduceIte]
  · simp only [↓reduceIte]

/-- Decides whether `ffs` has the same observable regular files as `filesOf expected`. -/
def fastFsMatchesFilesOf (ffs : FastFs) (expected : List (String × List (BitVec 8))) : Bool :=
  let ffsExp := initFastFs { files := expected }
  let keys := ffs.entries.map Prod.fst ++ ffsExp.entries.map Prod.fst
  keys.all fun q => ffs.fileBytesAt q == ffsExp.fileBytesAt q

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


end Symbolic.BugInjection.Proofs.CliExec.FastFs
