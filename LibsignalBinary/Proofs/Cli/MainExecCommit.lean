/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.StoresDefs

/-!
# `libsignal-cli` `Stores::commit` Spatial & Pure Helpers (`Cli.MainExecCommit`)

Provides pure `FsTree` commit fold lemmas and spatial `DirOwn` / `DirEntrySliceOwn` opening,
splitting, and uninit-forgetting helpers shared by V5 `Stores::commit` proofs in
`Cli.MainExecMain4` and `Cli.MainExecParseKeygen`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommit

open Arm64 ProofLib
open AtomSep (
  SepProp Entails cStringOfBytes emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn DirOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileTree)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath)
open LibsignalBinary.Proofs.Cli.MainExecDefs (DirHeapOwn commitDirTree)

/-- Open a `DirOwn` at `dirPtr` into its 5 individual 8-byte header words and `DirHeapOwn`. -/
theorem dirOwn_open_hdr5 (block : BitVec 64 → Nat → SepProp)
    (dirPtr pathPtr : BitVec 64) (pathLen : Nat) (changed : DirChanges) :
    DirOwn block dirPtr pathPtr pathLen .full changed ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜dirPtr.toNat + 40 ≤ 2 ^ 64 ∧ changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        DirHeapOwn block cap bufPtr changed := by
  unfold DirOwn DirHeapOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨hp40, hle, hc63, h48, hnz, hal, hbnd⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hp40, hle, hc63, h48, hnz, hal, hbnd⟩ ?_
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (pure_sepConj_intro_left ⟨hle, hc63, h48, hnz, hal, hbnd⟩ Entails.rfl))))))
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

/-- Forget a 40-byte `Dir` header (five consecutive `ptsToU64` cells) to `ptsToUninit dirPtr 40`. -/
theorem dirHdr5_to_uninit (dirPtr w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 dirPtr .full w0 ∗
      ptsToU64 (dirPtr + 8#64) .full w1 ∗
      ptsToU64 (dirPtr + 16#64) .full w2 ∗
      ptsToU64 (dirPtr + 24#64) .full w3 ∗
      ptsToU64 (dirPtr + 32#64) .full w4) ⊢ |==> ptsToUninit dirPtr 40 := by
  rw [AtomSep.ptsToUninit_add (addr := dirPtr) (m := 8) (n := 32) (by decide),
      AtomSep.ptsToUninit_add (addr := dirPtr + 8#64) (m := 8) (n := 24) (by decide),
      show (dirPtr + 8#64) + 8#64 = dirPtr + 16#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := dirPtr + 16#64) (m := 8) (n := 16) (by decide),
      show (dirPtr + 16#64) + 8#64 = dirPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := dirPtr + 24#64) (m := 8) (n := 8) (by decide),
      show (dirPtr + 24#64) + 8#64 = dirPtr + 32#64 by rw [BitVec.add_assoc]; rfl]
  unfold ptsToU64
  change _ ⊢ |==> (ptsToUninit dirPtr (leBytes64 w0).length ∗
    ptsToUninit (dirPtr + 8#64) (leBytes64 w1).length ∗
    ptsToUninit (dirPtr + 16#64) (leBytes64 w2).length ∗
    ptsToUninit (dirPtr + 24#64) (leBytes64 w3).length ∗
    ptsToUninit (dirPtr + 32#64) (leBytes64 w4).length)
  sep_frame

/-- Split `DirEntrySliceOwn` at `base` across `xs ++ ys`. -/
theorem dirEntrySliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (xs ys : DirChanges) :
    DirEntrySliceOwn block base .full (xs ++ ys) =
      (DirEntrySliceOwn block base .full xs ∗
        DirEntrySliceOwn block (base + BitVec.ofNat 64 (48 * xs.length)) .full ys) := by
  induction xs generalizing base with
  | nil =>
    simp [DirEntrySliceOwn, AtomSep.emp_sepConj]
  | cons kv rest ih =>
    simp only [List.cons_append, DirEntrySliceOwn, List.length_cons]
    rw [ih (base + 48#64)]
    simp only [AtomSep.sepConj_assoc]
    have hadd : base + 48#64 + BitVec.ofNat 64 (48 * rest.length) =
        base + BitVec.ofNat 64 (48 * (rest.length + 1)) := by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    rw [hadd]

theorem commitDirTree_nil (dirBytes : List (BitVec 8)) (tree : FsTree) :
    commitDirTree dirBytes tree [] = tree := rfl

theorem commitDirTree_cons (dirBytes : List (BitVec 8)) (tree : FsTree)
    (k v : List (BitVec 8)) (rest : DirChanges) :
    commitDirTree dirBytes tree ((k, v) :: rest) =
      commitDirTree dirBytes
        (writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v)
        rest := rfl

theorem commitDirTree_append (dirBytes : List (BitVec 8)) (tree : FsTree)
    (xs ys : DirChanges) :
    commitDirTree dirBytes tree (xs ++ ys) =
      commitDirTree dirBytes (commitDirTree dirBytes tree xs) ys := by
  induction xs generalizing tree with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.cons_append, commitDirTree]
    exact ih _

end LibsignalBinary.Proofs.Cli.MainExecCommit
