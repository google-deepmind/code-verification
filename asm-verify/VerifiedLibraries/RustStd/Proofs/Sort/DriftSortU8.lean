/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU8Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortTop
import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU8Merge
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
import VerifiedLibraries.RustStd.Proofs.Pure.DriftPure

/-!
# Functional Correctness & Memory Safety of `core::slice::sort::stable::drift::sort<u8>`

Verifies `driftSortU8CanonAtom` (296 instructions) on ProofLib V5 (Tier 0 `MidProg`)
against `driftSortU8Spec`, exporting both:
- `ruststd_drift_sort_u8_eager_fnSpecAt` / `ruststd_drift_sort_u8_eager_abi_ok` (`eager = true`),
  requiring only `driftQuicksortSmallU8Spec`, `sqrtApproxSpec`, and `ipnsortMemcpySpec`;
- `ruststd_drift_sort_u8_lazy_fnSpecAt` / `ruststd_drift_sort_u8_lazy_abi_ok` (`eager = false`),
  requiring `driftQuicksortSmallU8Spec`, `driftQuicksortU8Spec`, `sqrtApproxSpec`, and
  `ipnsortMemcpySpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU8Decomp

/-! ## 1. Pure Run-Scanning, Reversal, & Stack-Reclamation Helpers -/

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) {d : α} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private theorem sortedByKey_of_adj_le :
    ∀ (l : List (BitVec 8)),
      (∀ i (hi : i + 1 < l.length), l[i].toNat ≤ l[i + 1].toNat) →
      SortedByKey BitVec.toNat l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨h 0 (by simp), sortedByKey_of_adj_le (b :: rest) fun i hi => ?_⟩
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem strictlyDescendingByKey_of_adj_lt :
    ∀ (l : List (BitVec 8)),
      (∀ i (hi : i + 1 < l.length), l[i + 1].toNat < l[i].toNat) →
      StrictlyDescendingByKey BitVec.toNat l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨h 0 (by simp), strictlyDescendingByKey_of_adj_lt (b :: rest) fun i hi => ?_⟩
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem bv8_zext32_toNat (b : BitVec 8) :
    (BitVec.zeroExtend 32 b).toNat = b.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv8_zext64_trunc32_toNat (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b)).toNat = b.toNat := by
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv8_zext64_trunc32_zext64 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) =
      BitVec.zeroExtend 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]

/-- Pointwise invariant for in-place reversal of `xs0[scanPos .. scanPos + runLen)` after `j` swaps. -/
private def RevAt (xs0 xs : List (BitVec 8)) (scanPos runLen j : Nat) : Prop :=
  xs.length = xs0.length ∧
  xs.take scanPos = xs0.take scanPos ∧
  xs.drop (scanPos + runLen) = xs0.drop (scanPos + runLen) ∧
  ∀ i, i < runLen →
    xs[scanPos + i]? =
      if i < j ∨ runLen - j ≤ i then xs0[scanPos + (runLen - 1 - i)]? else xs0[scanPos + i]?

private theorem revAt_init (xs0 : List (BitVec 8)) (scanPos runLen : Nat) :
    RevAt xs0 xs0 scanPos runLen 0 := by
  refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
  have hnot : ¬(i < 0 ∨ runLen - 0 ≤ i) := by omega
  simp only [hnot, ↓reduceIte]

private theorem revAt_step {xs0 xs : List (BitVec 8)} {scanPos runLen j : Nat}
    (hRange : scanPos + runLen ≤ xs0.length)
    (hj : j < runLen / 2)
    (hInv : RevAt xs0 xs scanPos runLen j) :
    let lo := scanPos + j
    let hi := scanPos + (runLen - 1 - j)
    let loVal := xs[lo]'(by have := hInv.1; omega)
    let hiVal := xs[hi]'(by have := hInv.1; omega)
    RevAt xs0 ((xs.set hi loVal).set lo hiVal) scanPos runLen (j + 1) := by
  rcases hInv with ⟨hLen, hTake, hDrop, hMid⟩
  have hLoLt : scanPos + j < xs.length := by omega
  have hHiLt : scanPos + (runLen - 1 - j) < xs.length := by omega
  have hLoNeHi : scanPos + j ≠ scanPos + (runLen - 1 - j) := by omega
  have hLoOrig : xs[scanPos + j]'hLoLt = xs0[scanPos + j]'(by omega) := by
    have h := hMid j (by omega)
    have hnot : ¬(j < j ∨ runLen - j ≤ j) := by omega
    simp only [hnot, ↓reduceIte, List.getElem?_eq_getElem hLoLt,
      List.getElem?_eq_getElem (by omega : scanPos + j < xs0.length)] at h
    exact Option.some.inj h
  have hHiOrig : xs[scanPos + (runLen - 1 - j)]'hHiLt = xs0[scanPos + (runLen - 1 - j)]'(by omega) := by
    have h := hMid (runLen - 1 - j) (by omega)
    have hnot : ¬(runLen - 1 - j < j ∨ runLen - j ≤ runLen - 1 - j) := by omega
    simp only [hnot, ↓reduceIte, List.getElem?_eq_getElem hHiLt,
      List.getElem?_eq_getElem (by omega : scanPos + (runLen - 1 - j) < xs0.length)] at h
    exact Option.some.inj h
  refine ⟨by simp [hLen], ?_, ?_, ?_⟩
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < scanPos
    · simp only [List.getElem?_take, hk, ↓reduceIte]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have h := congrArg (fun l => l[k]?) hTake
      simpa [List.getElem?_take, hk] using h
    · simp [List.getElem?_take, hk]
  · apply List.ext_getElem?
    intro k
    simp only [List.getElem?_drop]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have h := congrArg (fun l => l[k]?) hDrop
    simpa [List.getElem?_drop] using h
  · intro i hi
    by_cases h1 : i = j
    · subst h1
      have hcond : i < i + 1 ∨ runLen - (i + 1) ≤ i := Or.inl (by omega)
      simp only [hcond, ↓reduceIte]
      rw [List.getElem?_set_self (by simp; omega), hHiOrig,
        List.getElem?_eq_getElem (by omega : scanPos + (runLen - 1 - i) < xs0.length)]
    · by_cases h2 : i = runLen - 1 - j
      · subst h2
        have hcond : runLen - 1 - j < j + 1 ∨ runLen - (j + 1) ≤ runLen - 1 - j := Or.inr (by omega)
        have hSym : runLen - 1 - (runLen - 1 - j) = j := by omega
        simp only [hcond, ↓reduceIte, hSym]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), hLoOrig,
          List.getElem?_eq_getElem (by omega : scanPos + j < xs0.length)]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have h := hMid i hi
        have hIff : (i < j ∨ runLen - j ≤ i) ↔ (i < j + 1 ∨ runLen - (j + 1) ≤ i) := by omega
        by_cases hc : i < j ∨ runLen - j ≤ i
        · simp only [hc, hIff.mp hc, ↓reduceIte] at h ⊢; exact h
        · simp only [hc, show ¬(i < j + 1 ∨ runLen - (j + 1) ≤ i) from fun h' => hc (hIff.mpr h'),
            ↓reduceIte] at h ⊢; exact h

private theorem revAt_done {xs0 xs : List (BitVec 8)} {scanPos runLen : Nat}
    (hRange : scanPos + runLen ≤ xs0.length)
    (hInv : RevAt xs0 xs scanPos runLen (runLen / 2)) :
    (xs.drop scanPos).take runLen = ((xs0.drop scanPos).take runLen).reverse := by
  rcases hInv with ⟨hLen, _, _, hMid⟩
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, hLen]
  · intro i hi1 hi2
    have hi : i < runLen := by simp only [List.length_take, List.length_drop] at hi1; omega
    have hL : ((xs.drop scanPos).take runLen)[i]'hi1 = xs[scanPos + i]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    have hR : (((xs0.drop scanPos).take runLen).reverse)[i]'hi2 =
        xs0[scanPos + (runLen - 1 - i)]'(by omega) := by
      rw [List.getElem_reverse]
      have hlen : ((xs0.drop scanPos).take runLen).length = runLen := by
        simp [List.length_take, List.length_drop]; omega
      simp only [List.getElem_take, List.getElem_drop, hlen]
    rw [hL, hR]
    have h := hMid i hi
    by_cases hc : i < runLen / 2 ∨ runLen - runLen / 2 ≤ i
    · simp only [hc, ↓reduceIte, List.getElem?_eq_getElem (by omega : scanPos + i < xs.length),
        List.getElem?_eq_getElem (by omega : scanPos + (runLen - 1 - i) < xs0.length)] at h
      exact Option.some.inj h
    · have hMidIdx : runLen - 1 - i = i := by omega
      simp only [hc, ↓reduceIte, hMidIdx, List.getElem?_eq_getElem (by omega : scanPos + i < xs.length),
        List.getElem?_eq_getElem (by omega : scanPos + i < xs0.length)] at h ⊢
      exact Option.some.inj h

/-- Partial stack reclamation for the `len < 2` early-exit path at `BLK 0 → BLK 65`:
    only `[4..8)` (`eager`), `[56..64)` (`cmpPtr`), and `[80..88)` (`ptr`) were written. -/
private theorem driftSortU8_early_frame_reclaim (ab : AllocaId → BitVec 64)
    (eager : Bool) (cmpPtr ptr : BitVec 64) :
    (ptsToUninit (ab 0) 4 ∗
     ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
     ptsToUninit (ab 0 + 8#64) 48 ∗
     ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
     ptsToUninit (ab 0 + 64#64) 16 ∗
     ptsToU64 (ab 0 + 80#64) .full ptr ∗
     ptsToUninit (ab 0 + 88#64) 616) ⊢
      |==> ptsToUninit (ab 0) 704 := by
  have bupd_m : ∀ (a : BitVec 64) (m n : Nat) {P Q : SepProp},
      (P ⊢ |==> ptsToUninit a m) →
      (Q ⊢ |==> ptsToUninit (a + BitVec.ofNat 64 m) n) →
      m + n ≤ 2 ^ 64 →
      (P ∗ Q) ⊢ |==> ptsToUninit a (m + n) := fun a m n P Q hP hQ hmn => by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hP hQ) (bupd_mono ?_)
    rw [ptsToUninit_split a m n hmn]; exact Entails.rfl
  have h1 : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager)) ⊢
      |==> ptsToUninit (ab 0) 8 :=
    bupd_m (ab 0) 4 4 (bupd_intro _) (AtomSep.ptsToU32_to_uninit _ _) (by omega)
  have h2 : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
      ptsToUninit (ab 0 + 8#64) 48) ⊢ |==> ptsToUninit (ab 0) 56 := by
    rw [← sepConj_assoc]; exact bupd_m (ab 0) 8 48 h1 (bupd_intro _) (by omega)
  have h3 : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
      ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr) ⊢
      |==> ptsToUninit (ab 0) 64 := by
    have hp : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
        ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr) =
        ((ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
          ptsToUninit (ab 0 + 8#64) 48) ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr) := by sep_perm
    rw [hp]; exact bupd_m (ab 0) 56 8 h2 (AtomSep.ptsToU64_to_uninit _ _) (by omega)
  have h4 : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
      ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
      ptsToUninit (ab 0 + 64#64) 16) ⊢ |==> ptsToUninit (ab 0) 80 := by
    have hp : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
        ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
        ptsToUninit (ab 0 + 64#64) 16) =
        ((ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
          ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr) ∗
         ptsToUninit (ab 0 + 64#64) 16) := by sep_perm
    rw [hp]; exact bupd_m (ab 0) 64 16 h3 (bupd_intro _) (by omega)
  have h5 : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
      ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToU64 (ab 0 + 80#64) .full ptr) ⊢
      |==> ptsToUninit (ab 0) 88 := by
    have hp : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
        ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToU64 (ab 0 + 80#64) .full ptr) =
        ((ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
          ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
          ptsToUninit (ab 0 + 64#64) 16) ∗ ptsToU64 (ab 0 + 80#64) .full ptr) := by sep_perm
    rw [hp]; exact bupd_m (ab 0) 80 8 h4 (AtomSep.ptsToU64_to_uninit _ _) (by omega)
  have hp : (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
      ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToU64 (ab 0 + 80#64) .full ptr ∗
      ptsToUninit (ab 0 + 88#64) 616) =
      ((ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
        ptsToUninit (ab 0 + 8#64) 48 ∗ ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToU64 (ab 0 + 80#64) .full ptr) ∗
       ptsToUninit (ab 0 + 88#64) 616) := by sep_perm
  rw [hp]
  exact bupd_m (ab 0) 88 616 h5 (bupd_intro _) (by omega)

/-- Split `ptsToUninit (ab 0) 704` into the early-exit pieces at `BLK 0`. -/
private theorem driftSortU8_uninit_split_early (ab : AllocaId → BitVec 64) :
    ptsToUninit (ab 0) 704 =
      (ptsToUninit (ab 0) 4 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗
       ptsToUninit (ab 0 + 8#64) 48 ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗
       ptsToUninit (ab 0 + 64#64) 16 ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsToUninit (ab 0 + 88#64) 616) := by
  have s1 := ptsToUninit_split (ab 0) 4 700 (by omega)
  have s2 := ptsToUninit_split (ab 0 + 4#64) 4 696 (by omega)
  have s3 := ptsToUninit_split (ab 0 + 8#64) 48 648 (by omega)
  have s4 := ptsToUninit_split (ab 0 + 56#64) 8 640 (by omega)
  have s5 := ptsToUninit_split (ab 0 + 64#64) 16 624 (by omega)
  have s6 := ptsToUninit_split (ab 0 + 80#64) 8 616 (by omega)
  have a1 : ab 0 + 4#64 + 4#64 = ab 0 + 8#64 := by bv_omega
  have a2 : ab 0 + 8#64 + 48#64 = ab 0 + 56#64 := by bv_omega
  have a3 : ab 0 + 56#64 + 8#64 = ab 0 + 64#64 := by bv_omega
  have a4 : ab 0 + 64#64 + 16#64 = ab 0 + 80#64 := by bv_omega
  have a5 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := by bv_omega
  rw [a1] at s2; rw [a2] at s3; rw [a3] at s4; rw [a4] at s5; rw [a5] at s6
  rw [s1, s2, s3, s4, s5, s6]

/-- Split the remaining uninit ranges (`[8..56)`, `[64..80)`, `[88..704)`) for the main path (`len ≥ 2`). -/
private theorem driftSortU8_uninit_split_main (ab : AllocaId → BitVec 64) :
    (ptsToUninit (ab 0 + 8#64) 48 ∗
     ptsToUninit (ab 0 + 64#64) 16 ∗
     ptsToUninit (ab 0 + 88#64) 616) =
      (ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 8 ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 88#64) 8 ∗
       ptsToUninit (ab 0 + 96#64) 528 ∗
       ptsToUninit (ab 0 + 624#64) 6 ∗
       ptsToUninit (ab 0 + 630#64) 66 ∗
       ptsToUninit (ab 0 + 696#64) 8) := by
  have p1 := ptsToUninit_split (ab 0 + 8#64) 8 40 (by omega)
  have p2 := ptsToUninit_split (ab 0 + 16#64) 8 32 (by omega)
  have p3 := ptsToUninit_split (ab 0 + 24#64) 8 24 (by omega)
  have p4 := ptsToUninit_split (ab 0 + 32#64) 8 16 (by omega)
  have p5 := ptsToUninit_split (ab 0 + 40#64) 8 8 (by omega)
  have q1 := ptsToUninit_split (ab 0 + 64#64) 8 8 (by omega)
  have r1 := ptsToUninit_split (ab 0 + 88#64) 8 608 (by omega)
  have r2 := ptsToUninit_split (ab 0 + 96#64) 528 80 (by omega)
  have r3 := ptsToUninit_split (ab 0 + 624#64) 6 74 (by omega)
  have r4 := ptsToUninit_split (ab 0 + 630#64) 66 8 (by omega)
  have h1 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  have h2 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
  have h3 : ab 0 + 24#64 + 8#64 = ab 0 + 32#64 := by bv_omega
  have h4 : ab 0 + 32#64 + 8#64 = ab 0 + 40#64 := by bv_omega
  have h5 : ab 0 + 40#64 + 8#64 = ab 0 + 48#64 := by bv_omega
  have h6 : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
  have h7 : ab 0 + 88#64 + 8#64 = ab 0 + 96#64 := by bv_omega
  have h8 : ab 0 + 96#64 + 528#64 = ab 0 + 624#64 := by bv_omega
  have h9 : ab 0 + 624#64 + 6#64 = ab 0 + 630#64 := by bv_omega
  have h10 : ab 0 + 630#64 + 66#64 = ab 0 + 696#64 := by bv_omega
  rw [h1] at p1; rw [h2] at p2; rw [h3] at p3; rw [h4] at p4; rw [h5] at p5
  rw [h6] at q1; rw [h7] at r1; rw [h8] at r2; rw [h9] at r3; rw [h10] at r4
  rw [p1, p2, p3, p4, p5, q1, r1, r2, r3, r4]
  sep_perm

/-- Materialize `ptsToUninit a len` into `∀ bs, bs.length = len → ptsTo a .full bs` before a `.load`. -/
private theorem wpOps_materialize_uninit_load_top
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {len : Nat} {F : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k :=
  (instElimUninitWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k).elim_uninit addr len F h

/-- Materialize `ptsToUninit a 8` into `ptsToU64 a .full v` before a `.load`. -/
private theorem wpOps_materialize_u64_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {F : SepProp}
    (h : ∀ v : BitVec 64,
      (ptsToU64 addr .full v ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr 8 ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k := by
  refine wpOps_materialize_uninit_load_top fun bs hLen => ?_
  obtain ⟨vs, hVsLen, hEq⟩ := u64List_of_bytes_u8 1 bs (by omega)
  cases vs with
  | nil => simp at hVsLen
  | cons v rest' =>
    cases rest' with
    | cons _ _ => simp at hVsLen
    | nil =>
      rw [← hEq]
      have hU64 : ptsTo addr .full (u64ListBytes [v]) = ptsToU64 addr .full v := by
        simp [u64ListBytes, ptsToU64, leBytes64]
      rw [hU64]
      exact h v

/-! ## 2. Natural Run Discovery & In-Place Reversal (`BLK 5..14`, `BLK 42..62`) -/

/-- In-place reversal (`BLK 60 → BLK 61 → BLK 62 → BLK 12 → BLK 14`) of a strictly descending
    run `xs[scanPos .. scanPos + runLen)` (`2 ≤ runLen`). -/
private theorem driftSortU8_blk60_reverse
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen minGood scanPos runLen top : Nat}
    {ptr scratchPtr cmpPtr scale curRun : BitVec 64}
    {xs : List (BitVec 8)} {F : SepProp}
    (hLenHi : len0 < 2 ^ 30)
    (hXsLen : xs.length = len0)
    (hRun2 : 2 ≤ runLen)
    (hRange : scanPos + runLen ≤ len0)
    (hDesc : StrictlyDescendingByKey BitVec.toNat ((xs.drop scanPos).take runLen))
    (hBlk14 : ∀ (xs' : List (BitVec 8)),
      xs'.length = len0 →
      xs'.take scanPos = xs.take scanPos →
      xs'.drop (scanPos + runLen) = xs.drop (scanPos + runLen) →
      StableSortedByKey BitVec.toNat ((xs.drop scanPos).take runLen) ((xs'.drop scanPos).take runLen) →
      (ptsTo ptr .full (u8ListBytes xs') ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 14
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (driftRunWord runLen true)]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 60
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (BitVec.ofNat 64 (runLen / 2)),
         .int .w64 (ptr + BitVec.ofNat 64 scanPos),
         .int .w64 (BitVec.ofNat 64 runLen)] := by
  unfold driftSortU8FixedSlots
  prog_steps_block
  -- Loop at BLK 61 on `cnt = runLen / 2 - j` (≥ 1)
  let inv : Nat → List Val → SepProp := fun cnt args =>
    ∃ₛ xs' : List (BitVec 8), ∃ₛ j : Nat,
      ⌜1 ≤ cnt ∧ j + cnt = runLen / 2 ∧ RevAt xs xs' scanPos runLen j ∧
        args = [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
          .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
          .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
          .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
          .int .w64 (BitVec.ofNat 64 cnt),
          .int .w64 (ptr + BitVec.ofNat 64 (scanPos + j)),
          .int .w64 ((ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 j),
          .int .w64 (BitVec.ofNat 64 runLen)]⌝ ∗
      ptsTo ptr .full (u8ListBytes xs') ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 61) inv ?_
  · refine Entails.trans ?_ (hLoop (runLen / 2) _)
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ xs)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    have hSub0 : (ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 0 =
        (ptr - 1#64) + BitVec.ofNat 64 scanPos := by simp
    have hAdd0 : scanPos + 0 = scanPos := Nat.add_zero _
    refine pure_sepConj_intro_left ⟨by omega, by omega, revAt_init xs scanPos runLen, ?_⟩ ?_
    · simp [hSub0, hAdd0]
    · unfold driftSortU8FixedSlots; sep_perm
  · intro cnt args ih
    dsimp only [inv]
    refine sepExists_elim fun xs' => sepExists_elim fun j =>
      pure_sepConj_elim_left fun ⟨hCnt1, hJCnt, hRev, hArgs⟩ => ?_
    subst hArgs
    have hXs'Len : xs'.length = len0 := by rw [hRev.1, hXsLen]
    have hLoIdx : scanPos + j < len0 := by omega
    have hHiIdx : scanPos + (runLen - 1 - j) < len0 := by omega
    have hHiAddr : ((ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 j) +
        BitVec.ofNat 64 runLen = ptr + BitVec.ofNat 64 (scanPos + (runLen - 1 - j)) := by
      have h1 : (ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 j + BitVec.ofNat 64 runLen =
          ptr + ((BitVec.ofNat 64 scanPos + BitVec.ofNat 64 runLen) - (1#64 + BitVec.ofNat 64 j)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        ac_rfl
      have h2 : (BitVec.ofNat 64 scanPos + BitVec.ofNat 64 runLen) - (1#64 + BitVec.ofNat 64 j) =
          BitVec.ofNat 64 (scanPos + (runLen - 1 - j)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      rw [h1, h2]
    prog_enter
    prog_pure_n 1
    -- op 1: load hiByte = xs'[scanPos + (runLen - 1 - j)]
    refine wpOps_load_u8List_u8 (i := scanPos + (runLen - 1 - j)) hHiAddr (by omega) ?_
    -- op 2: load loByte = xs'[scanPos + j]
    refine wpOps_load_u8List_u8 (i := scanPos + j) rfl (by omega) ?_
    prog_pure_n 3
    -- op 6: store loByte at hiAddr
    refine wpOps_store_u8List_u8 (i := scanPos + (runLen - 1 - j)) hHiAddr rfl (by omega) ?_
    prog_pure_n 4
    -- op 11: store hiByte at loAddr
    let xs1 := xs'.set (scanPos + (runLen - 1 - j)) (xs'[scanPos + j]'(by omega))
    let xs2 := xs1.set (scanPos + j) (xs'[scanPos + (runLen - 1 - j)]'(by omega))
    refine wpOps_store_u8List_u8 (i := scanPos + j) rfl rfl (by simp; omega) ?_
    prog_steps_block
    have hRevNext : RevAt xs xs2 scanPos runLen (j + 1) := by
      simpa [xs1, xs2] using revAt_step (by omega) (by omega) hRev
    by_cases hMore : cnt ≠ 1
    · prog_branch_true by
        simp only [bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64)] at h1; omega
      have hSubCnt : BitVec.ofNat 64 cnt - 1#64 = BitVec.ofNat 64 (cnt - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hAddLo : ptr + BitVec.ofNat 64 (scanPos + j) + 1#64 =
          ptr + BitVec.ofNat 64 (scanPos + (j + 1)) := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 (scanPos + j) + 1#64 =
          BitVec.ofNat 64 (scanPos + (j + 1)) by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      have hSubHi : (ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 j - 1#64 =
          (ptr - 1#64) + BitVec.ofNat 64 scanPos - BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.sub_sub, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
      rw [hSubCnt, hAddLo, hSubHi]
      refine Entails.trans ?_ (ih (cnt - 1) _ (by omega))
      dsimp only [inv]
      refine Entails.trans ?_ (sepExists_intro _ xs2)
      refine Entails.trans ?_ (sepExists_intro _ (j + 1))
      exact pure_sepConj_intro_left ⟨by omega, by omega, hRevNext, rfl⟩ Entails.rfl
    · have hCntEq1 : cnt = 1 := by omega
      prog_branch_false by
        simp [hCntEq1]
      -- BLK 62 -> BLK 12 -> BLK 14
      prog_steps_block
      prog_steps_block
      have hNewWord : 1#64 ||| (BitVec.ofNat 64 runLen <<< 1) = driftRunWord runLen true :=
        driftRunWord_make_true (by omega)
      rw [hNewWord]
      have hJDone : j + 1 = runLen / 2 := by omega
      rw [hJDone] at hRevNext
      have hRevEq : (xs2.drop scanPos).take runLen = ((xs.drop scanPos).take runLen).reverse :=
        revAt_done (by omega) hRevNext
      have hStable : StableSortedByKey BitVec.toNat
          ((xs.drop scanPos).take runLen) ((xs2.drop scanPos).take runLen) := by
        rw [hRevEq]; exact StrictlyDescendingByKey.reverse_stable hDesc
      exact hBlk14 xs2 (by rw [hRevNext.1, hXsLen]) hRevNext.2.1 hRevNext.2.2.1 hStable

/-- Fallback run creation (`BLK 6 → BLK 13 / BLK 7 → BLK 14`):
    - `eager = false`: emits an unsorted run of length `min rem minGood ≤ scLen` (`BLK 13`).
    - `eager = true`: sorts `min rem 32` elements via small `quicksort` (`BLK 7`). -/
private theorem driftSortU8_blk6_fallback
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood scanPos top : Nat}
    {ptr scratchPtr cmpPtr scale curRun : BitVec 64}
    {xs : List (BitVec 8)} {F : SepProp}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLenHi : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : scLen ≤ 2 ^ 63)
    (hMinGoodPos : 1 ≤ minGood) (hMinGoodLe : minGood ≤ len0 - len0 / 2)
    (hXsLen : xs.length = len0)
    (hScanLt : scanPos < len0)
    (hBlk14 : ∀ (xs' : List (BitVec 8)) (nextLen : Nat) (nextSorted : Bool),
      xs'.length = len0 →
      1 ≤ nextLen →
      scanPos + nextLen ≤ len0 →
      xs'.take scanPos = xs.take scanPos →
      xs'.drop (scanPos + nextLen) = xs.drop (scanPos + nextLen) →
      (eager = true → nextSorted = true) →
      (nextSorted = true → StableSortedByKey BitVec.toNat
        ((xs.drop scanPos).take nextLen) ((xs'.drop scanPos).take nextLen)) →
      (nextSorted = false → nextLen ≤ scLen ∧
        (xs'.drop scanPos).take nextLen = (xs.drop scanPos).take nextLen) →
      (ptsTo ptr .full (u8ListBytes xs') ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 14
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (driftRunWord nextLen nextSorted)]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 6
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (BitVec.ofNat 64 (len0 - scanPos))] := by
  generalize hRemDef : len0 - scanPos = rem
  have hRemEq : rem = len0 - scanPos := hRemDef.symm
  unfold driftSortU8FixedSlots
  prog_steps_block
  cases hEag : eager with
  | false =>
    prog_branch_true by
      simp [eagerWord32]
    -- BLK 13: nextLen = min rem minGood, unsorted
    prog_steps_block
    have hMinEq : (if (BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 minGood) = true
        then BitVec.ofNat 64 rem else BitVec.ofNat 64 minGood) =
        BitVec.ofNat 64 (min rem minGood) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
      by_cases h : rem < minGood
      · simp [h, Nat.min_eq_left (by omega : rem ≤ minGood)]
      · simp [h, Nat.min_eq_right (by omega : minGood ≤ rem)]
    rw [hMinEq, driftRunWord_make_false (by omega)]
    refine Entails.trans ?_ (hBlk14 xs (min rem minGood) false hXsLen (by omega) (by omega)
      rfl rfl (fun h => Bool.noConfusion (hEag ▸ h)) (fun h => Bool.noConfusion h) (fun _ => ⟨by omega, rfl⟩))
    rw [hEag]; unfold driftSortU8FixedSlots; sep_perm
  | true =>
    prog_branch_false by
      simp [eagerWord32]
    -- BLK 7: nextLen = min rem 32, call small quicksort
    prog_enter
    prog_steps_block
    have hMinEq : (if (BitVec.ofNat 64 rem).ult 32#64 = true
        then BitVec.ofNat 64 rem else 32#64) =
        BitVec.ofNat 64 (min rem 32) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      by_cases h : rem < 32
      · simp [h, Nat.min_eq_left (by omega : rem ≤ 32)]
      · simp [h, Nat.min_eq_right (by omega : 32 ≤ rem)]
    let nextLen := min rem 32
    let sub := (xs.drop scanPos).take nextLen
    have hSubLen : sub.length = nextLen := by simp [sub, nextLen, hXsLen]; omega
    have hSplit := u8List_split3_seg ptr xs scanPos nextLen (by omega) (by omega)
    rw [hSplit, hMinEq]
    have hCall := hExt.hQsortSmall hEag sub
    prog_ext_call! hCall => _
    · exact hExt.hFn1
    · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, hSubLen]
      refine ⟨rfl, by omega, trivial, fun _ => by omega, hScHi⟩
    · refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl)
        (sepExists_elim fun ys => ?_)
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl)
        (pure_sepConj_elim_left fun hYS => ?_)
      simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
      have hYsLen : ys.length = nextLen := by rw [hYS.length_eq, hSubLen]
      let xs' := xs.take scanPos ++ ys ++ xs.drop (scanPos + nextLen)
      have hXs'Join : (ptsTo ptr .full (u8ListBytes (xs.take scanPos)) ∗
          ptsTo (ptr + BitVec.ofNat 64 scanPos) .full (u8ListBytes ys) ∗
          ptsTo (ptr + BitVec.ofNat 64 (scanPos + nextLen)) .full
            (u8ListBytes (xs.drop (scanPos + nextLen)))) =
          ptsTo ptr .full (u8ListBytes xs') :=
        u8List_splice_mem ptr xs ys scanPos nextLen (by omega) (by omega) hYsLen
      have hXs'Len : xs'.length = len0 := by
        simp [xs', List.length_take, List.length_drop, hYsLen, hXsLen]; omega
      have hXs'Take : xs'.take scanPos = xs.take scanPos := by
        dsimp only [xs']; rw [List.append_assoc, List.take_left' (by simp [hXsLen]; omega)]
      have hXs'Drop : xs'.drop (scanPos + nextLen) = xs.drop (scanPos + nextLen) := by
        dsimp only [xs']
        have h1 : (xs.take scanPos ++ ys).length = scanPos + nextLen := by
          simp [List.length_take, hYsLen, hXsLen]; omega
        rw [List.drop_left' h1]
      have hXs'Seg : (xs'.drop scanPos).take nextLen = ys := by
        dsimp only [xs']
        rw [List.append_assoc, List.drop_left' (by simp [hXsLen]; omega), List.take_left' hYsLen]
      prog_steps_block
      have hNewWord : 1#64 ||| (BitVec.ofNat 64 nextLen <<< 1) = driftRunWord nextLen true :=
        driftRunWord_make_true (by omega)
      rw [hNewWord]
      refine Entails.trans ?_ (hBlk14 xs' nextLen true hXs'Len (by omega) (by omega)
        hXs'Take hXs'Drop (fun _ => rfl) (fun _ => by rw [hXs'Seg]; exact hYS)
        (fun hf => Bool.noConfusion hf))
      rw [hEag]; unfold driftSortU8FixedSlots
      rw [← hXs'Join]; sep_perm

/-- Natural run discovery (`BLK 5 → BLK 14`): finds a maximal ascending or strictly descending
    natural run (reversing descending runs in-place), or falls back to `BLK 6` when shorter
    than `minGood`. -/
private theorem driftSortU8_blk5_findRun
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood scanPos top : Nat}
    {ptr scratchPtr cmpPtr scale curRun : BitVec 64}
    {xs : List (BitVec 8)} {F : SepProp}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLenHi : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : scLen ≤ 2 ^ 63)
    (hMinGoodPos : 1 ≤ minGood) (hMinGoodLe : minGood ≤ len0 - len0 / 2)
    (hXsLen : xs.length = len0)
    (hScanLt : scanPos < len0)
    (hBlk14 : ∀ (xs' : List (BitVec 8)) (nextLen : Nat) (nextSorted : Bool),
      xs'.length = len0 →
      1 ≤ nextLen →
      scanPos + nextLen ≤ len0 →
      xs'.take scanPos = xs.take scanPos →
      xs'.drop (scanPos + nextLen) = xs.drop (scanPos + nextLen) →
      (eager = true → nextSorted = true) →
      (nextSorted = true → StableSortedByKey BitVec.toNat
        ((xs.drop scanPos).take nextLen) ((xs'.drop scanPos).take nextLen)) →
      (nextSorted = false → nextLen ≤ scLen ∧
        (xs'.drop scanPos).take nextLen = (xs.drop scanPos).take nextLen) →
      (ptsTo ptr .full (u8ListBytes xs') ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 14
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (driftRunWord nextLen nextSorted)]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 5
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (BitVec.ofNat 64 (len0 - scanPos))] := by
  generalize hRemDef : len0 - scanPos = rem
  have hRemEq : rem = len0 - scanPos := hRemDef.symm
  unfold driftSortU8FixedSlots
  prog_steps_block
  by_cases hRemGeMin : minGood ≤ rem
  · prog_branch_true by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      exact decide_eq_true hRemGeMin
    -- BLK 10: rem ≥ 2?
    prog_steps_block
    by_cases hRem2 : 2 ≤ rem
    · prog_branch_true by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        exact decide_eq_true hRem2
      -- BLK 42: load b1 = xs[scanPos + 1], b0 = xs[scanPos]
      prog_enter
      prog_pure_n 2
      refine wpOps_load_u8List_u8 (i := scanPos + 1)
        (by
          change (ptr + BitVec.ofNat 64 scanPos) + 1#64 = ptr + BitVec.ofNat 64 (scanPos + 1)
          rw [BitVec.add_assoc, show BitVec.ofNat 64 scanPos + 1#64 =
            BitVec.ofNat 64 (scanPos + 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]])
        (by omega) ?_
      prog_pure_n 1
      refine wpOps_load_u8List_u8 (i := scanPos) rfl (by omega) ?_
      prog_steps_block
      let b0 := xs[scanPos]'(by omega)
      let b1 := xs[scanPos + 1]'(by omega)
      -- Shared continuation at BLK 57 for any discovered run of length `runLen` (2 ≤ runLen ≤ rem)
      have hBlk57 : ∀ (runLen : Nat),
          2 ≤ runLen → runLen ≤ rem →
          (b0.toNat ≤ b1.toNat → SortedByKey BitVec.toNat ((xs.drop scanPos).take runLen)) →
          (b1.toNat < b0.toNat → StrictlyDescendingByKey BitVec.toNat ((xs.drop scanPos).take runLen)) →
          (ptsTo ptr .full (u8ListBytes xs) ∗
           ptsToUninit scratchPtr scLen ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            driftSortU8_l2 ab post tailPost onExit 57
            [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
             .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
             .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
             .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
             .int .w64 (BitVec.ofNat 64 rem),
             .int .w64 (ptr + BitVec.ofNat 64 scanPos),
             .int .w64 (BitVec.zeroExtend 64 b1),
             .int .w64 (BitVec.zeroExtend 64 b0),
             .int .w64 (BitVec.ofNat 64 runLen)] := by
        intro runLen hRun2 hRunLe hAsc hDesc
        unfold driftSortU8FixedSlots
        prog_steps_block
        by_cases hShort : runLen < minGood
        · prog_branch_true by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : runLen < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
            exact decide_eq_true hShort
          rw [hRemEq]
          refine Entails.trans ?_ (driftSortU8_blk6_fallback hExt hLenHi hScLo hScHi
            hMinGoodPos hMinGoodLe hXsLen hScanLt hBlk14)
          unfold driftSortU8FixedSlots; sep_perm
        · prog_branch_false by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : runLen < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
            exact decide_eq_false hShort
          -- BLK 58: b1 ≥ b0?
          prog_steps_block
          by_cases hLe : b0.toNat ≤ b1.toNat
          · prog_branch_true by
              simp only [BitVec.ule, bv8_zext64_trunc32_toNat]
              exact decide_eq_true hLe
            -- BLK 12 -> BLK 14 (already sorted!)
            prog_steps_block
            rw [driftRunWord_make_true (by omega)]
            refine Entails.trans ?_ (hBlk14 xs runLen true hXsLen (by omega) (by omega)
              rfl rfl (fun _ => rfl) (fun _ => StableSortedByKey.of_sorted (hAsc hLe))
              (fun hf => Bool.noConfusion hf))
            unfold driftSortU8FixedSlots; sep_perm
          · prog_branch_false by
              simp only [BitVec.ule, bv8_zext64_trunc32_toNat]
              exact decide_eq_false hLe
            -- BLK 59: runLen >>> 1 == 0 is false (since 2 ≤ runLen) -> BLK 60
            prog_steps_block
            have hHalfEq : BitVec.ofNat 64 runLen >>> 1 = BitVec.ofNat 64 (runLen / 2) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
                Nat.mod_eq_of_lt (by omega : runLen < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : runLen / 2 < 2 ^ 64)]
            rw [hHalfEq]
            prog_branch_false by
              apply beq_false_of_ne
              intro h; have h1 := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : runLen / 2 < 2 ^ 64)] at h1; omega
            refine Entails.trans ?_ (driftSortU8_blk60_reverse
              (scale := scale) (cmpPtr := cmpPtr) (scratchPtr := scratchPtr)
              (minGood := minGood) (eager := eager) (F := ptsToUninit scratchPtr scLen ∗ F)
              hLenHi hXsLen hRun2 (by omega) (hDesc (by omega)) fun xs' hXs'Len hTk hDr hSt => ?_)
            · unfold driftSortU8FixedSlots; sep_perm
            · refine Entails.trans ?_ (hBlk14 xs' runLen true hXs'Len (by omega) (by omega)
                hTk hDr (fun _ => rfl) (fun _ => hSt) (fun hf => Bool.noConfusion hf))
              sep_perm
      by_cases hAsc0 : b0.toNat ≤ b1.toNat
      · -- Ascending branch -> BLK 46
        prog_branch_true by
          simp only [BitVec.ule, bv8_zext32_toNat]
          exact decide_eq_true hAsc0
        prog_steps_block
        by_cases hRemNe2 : rem ≠ 2
        · -- rem > 2 -> BLK 53 -> BLK 54/55 loop
          prog_branch_true by
            simp only [bne_iff_ne, ne_eq]
            intro h; have h1 := congrArg BitVec.toNat h
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at h1; omega
          prog_steps_block
          rw [bv8_zext64_trunc32_zext64]
          let invAsc : Nat → List Val → SepProp := fun remK args =>
            ∃ₛ k : Nat,
              ⌜2 ≤ k ∧ k < rem ∧ remK = rem - k ∧
                (∀ i, i + 1 < k → (xs.getD (scanPos + i) 0#8).toNat ≤
                  (xs.getD (scanPos + i + 1) 0#8).toNat) ∧
                args = [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
                  .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
                  .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
                  .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
                  .int .w64 (BitVec.ofNat 64 rem),
                  .int .w64 (ptr + BitVec.ofNat 64 scanPos),
                  .int .w64 (BitVec.zeroExtend 64 b1),
                  .int .w64 (BitVec.zeroExtend 64 b0),
                  .int .w64 (BitVec.ofNat 64 k),
                  .int .w64 (BitVec.zeroExtend 64 (xs.getD (scanPos + (k - 1)) 0#8))]⌝ ∗
              ptsTo ptr .full (u8ListBytes xs) ∗
              ptsToUninit scratchPtr scLen ∗
              driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F
          have hAscLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 54) invAsc ?_
          · refine Entails.trans ?_ (hAscLoop (rem - 2) _)
            dsimp only [invAsc]
            refine Entails.trans ?_ (sepExists_intro _ 2)
            refine pure_sepConj_intro_left ⟨Nat.le_refl 2, by omega, rfl, fun i hi => ?_, ?_⟩ ?_
            · have hi0 : i = 0 := by omega
              subst hi0
              simp only [list_getD_eq_getElem _ _ (by omega : scanPos + 0 < xs.length),
                list_getD_eq_getElem _ _ (by omega : scanPos + 0 + 1 < xs.length)]
              simpa [b0, b1] using hAsc0
            · rw [show (2 : Nat) - 1 = 1 from rfl, list_getD_eq_getElem xs (scanPos + 1) (by omega)]
            · unfold driftSortU8FixedSlots; sep_perm
          · intro remK args ih
            dsimp only [invAsc]
            refine sepExists_elim fun k =>
              pure_sepConj_elim_left fun ⟨hk2, hkLt, hRemK, hAdj, hArgs⟩ => ?_
            subst hArgs
            prog_enter
            prog_pure_n 1
            refine wpOps_load_u8List_u8 (i := scanPos + k)
              (by change (ptr + BitVec.ofNat 64 scanPos) + BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (scanPos + k)
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega) ?_
            prog_steps_block
            have hPrevEq : xs.getD (scanPos + (k - 1)) 0#8 = xs[scanPos + (k - 1)]'(by omega) :=
              list_getD_eq_getElem _ _ (by omega)
            rw [hPrevEq]
            let prevB := xs[scanPos + (k - 1)]'(by omega)
            let curB := xs[scanPos + k]'(by omega)
            by_cases hBreak : curB.toNat < prevB.toNat
            · prog_branch_true by
                simp only [BitVec.ult, bv8_zext32_toNat, bv8_zext64_trunc32_toNat]
                exact decide_eq_true hBreak
              exact hBlk57 k hk2 (by omega) (fun _ => sortedByKey_of_adj_le _ fun i hi => by
                have hLenT : ((xs.drop scanPos).take k).length = k := by
                  simp [List.length_take, List.length_drop, hXsLen]; omega
                simp only [List.getElem_take, List.getElem_drop]
                have h1 := hAdj i (by omega)
                rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)] at h1
                simpa [Nat.add_assoc] using h1)
                (fun h => by omega)
            · prog_branch_false by
                simp only [BitVec.ult, bv8_zext32_toNat, bv8_zext64_trunc32_toNat]
                exact decide_eq_false hBreak
              -- BLK 55: k' = k + 1; if rem ≠ k + 1 loop to BLK 54 else BLK 56 -> BLK 57
              prog_steps_block
              rw [bv8_zext64_trunc32_zext64]
              have hAddK : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
                rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
              rw [hAddK]
              have hAdj' : ∀ i, i + 1 < k + 1 →
                  (xs.getD (scanPos + i) 0#8).toNat ≤ (xs.getD (scanPos + i + 1) 0#8).toNat := by
                intro i hi
                by_cases hlast : i + 1 = k
                · have hiEq : i = k - 1 := by omega
                  have h1 : scanPos + i + 1 = scanPos + k := by omega
                  subst hiEq
                  rw [h1, list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
                  exact Nat.le_of_not_lt hBreak
                · exact hAdj i (by omega)
              by_cases hMore : rem ≠ k + 1
              · prog_branch_true by
                  simp only [bne_iff_ne, ne_eq]
                  intro h; have h1 := congrArg BitVec.toNat h
                  simp [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1; omega
                refine Entails.trans ?_ (ih (rem - (k + 1)) _ (by omega))
                dsimp only [invAsc]
                refine Entails.trans ?_ (sepExists_intro _ (k + 1))
                exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hAdj', by
                  rw [Nat.add_sub_cancel, list_getD_eq_getElem xs (scanPos + k) (by omega)]⟩ Entails.rfl
              · have hEnd : k + 1 = rem := by omega
                prog_branch_false by
                  simp [hEnd]
                -- BLK 56 -> BLK 57
                prog_steps_block
                exact hBlk57 rem (by omega) (Nat.le_refl _) (fun _ => sortedByKey_of_adj_le _ fun i hi => by
                  have hLenT : ((xs.drop scanPos).take rem).length = rem := by
                    simp [List.length_take, List.length_drop, hXsLen]; omega
                  simp only [List.getElem_take, List.getElem_drop]
                  have h1 := hAdj' i (by omega)
                  rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)] at h1
                  simpa [Nat.add_assoc] using h1)
                  (fun h => by omega)
        · -- rem = 2 -> BLK 47
          have hRemEq2 : rem = 2 := by omega
          prog_branch_false by simp [hRemEq2]
          prog_steps_block
          by_cases hMinGt2 : 2 < minGood
          · prog_branch_true by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
              exact decide_eq_true hMinGt2
            rw [hRemEq]
            refine Entails.trans ?_ (driftSortU8_blk6_fallback hExt hLenHi hScLo hScHi
              hMinGoodPos hMinGoodLe hXsLen hScanLt hBlk14)
            unfold driftSortU8FixedSlots; sep_perm
          · prog_branch_false by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
              exact decide_eq_false hMinGt2
            -- BLK 48 -> BLK 12 -> BLK 14
            prog_steps_block
            prog_steps_block
            have hNewWord : 1#64 ||| (2#64 <<< 1) = driftRunWord 2 true :=
              driftRunWord_make_true (by omega)
            rw [hNewWord]
            have hSort2 : SortedByKey BitVec.toNat ((xs.drop scanPos).take 2) :=
              sortedByKey_of_adj_le _ fun i hi => by
                have hLenT : ((xs.drop scanPos).take 2).length = 2 := by
                  simp [List.length_take, List.length_drop, hXsLen]; omega
                have hi0 : i = 0 := by omega
                subst hi0; simpa [List.getElem_take, List.getElem_drop, b0, b1] using hAsc0
            refine Entails.trans ?_ (hBlk14 xs 2 true hXsLen (by omega) (by omega)
              rfl rfl (fun _ => rfl) (fun _ => StableSortedByKey.of_sorted hSort2)
              (fun hf => Bool.noConfusion hf))
            unfold driftSortU8FixedSlots; sep_perm
      · -- Strictly descending branch (b1 < b0) -> BLK 43
        have hDesc0 : b1.toNat < b0.toNat := by omega
        prog_branch_false by
          simp only [BitVec.ule, bv8_zext32_toNat]
          exact decide_eq_false hAsc0
        prog_steps_block
        by_cases hRemNe2 : rem ≠ 2
        · -- rem > 2 -> BLK 49 -> BLK 50/51 loop
          prog_branch_true by
            simp only [bne_iff_ne, ne_eq]
            intro h; have h1 := congrArg BitVec.toNat h
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at h1; omega
          prog_steps_block
          rw [bv8_zext64_trunc32_zext64]
          let invDesc : Nat → List Val → SepProp := fun remK args =>
            ∃ₛ k : Nat,
              ⌜2 ≤ k ∧ k < rem ∧ remK = rem - k ∧
                (∀ i, i + 1 < k → (xs.getD (scanPos + i + 1) 0#8).toNat <
                  (xs.getD (scanPos + i) 0#8).toNat) ∧
                args = [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
                  .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
                  .int .w64 curRun, .int .w64 (BitVec.ofNat 64 top),
                  .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
                  .int .w64 (BitVec.ofNat 64 rem),
                  .int .w64 (ptr + BitVec.ofNat 64 scanPos),
                  .int .w64 (BitVec.zeroExtend 64 b1),
                  .int .w64 (BitVec.zeroExtend 64 b0),
                  .int .w64 (BitVec.ofNat 64 k),
                  .int .w64 (BitVec.zeroExtend 64 (xs.getD (scanPos + (k - 1)) 0#8))]⌝ ∗
              ptsTo ptr .full (u8ListBytes xs) ∗
              ptsToUninit scratchPtr scLen ∗
              driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F
          have hDescLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 50) invDesc ?_
          · refine Entails.trans ?_ (hDescLoop (rem - 2) _)
            dsimp only [invDesc]
            refine Entails.trans ?_ (sepExists_intro _ 2)
            refine pure_sepConj_intro_left ⟨Nat.le_refl 2, by omega, rfl, fun i hi => ?_, ?_⟩ ?_
            · have hi0 : i = 0 := by omega
              subst hi0
              simp only [list_getD_eq_getElem _ _ (by omega : scanPos + 0 < xs.length),
                list_getD_eq_getElem _ _ (by omega : scanPos + 0 + 1 < xs.length)]
              simpa [b0, b1] using hDesc0
            · rw [show (2 : Nat) - 1 = 1 from rfl, list_getD_eq_getElem xs (scanPos + 1) (by omega)]
            · unfold driftSortU8FixedSlots; sep_perm
          · intro remK args ih
            dsimp only [invDesc]
            refine sepExists_elim fun k =>
              pure_sepConj_elim_left fun ⟨hk2, hkLt, hRemK, hAdj, hArgs⟩ => ?_
            subst hArgs
            prog_enter
            prog_pure_n 1
            refine wpOps_load_u8List_u8 (i := scanPos + k)
              (by change (ptr + BitVec.ofNat 64 scanPos) + BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (scanPos + k)
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]) (by omega) ?_
            prog_steps_block
            have hPrevEq : xs.getD (scanPos + (k - 1)) 0#8 = xs[scanPos + (k - 1)]'(by omega) :=
              list_getD_eq_getElem _ _ (by omega)
            rw [hPrevEq]
            let prevB := xs[scanPos + (k - 1)]'(by omega)
            let curB := xs[scanPos + k]'(by omega)
            by_cases hBreak : prevB.toNat ≤ curB.toNat
            · prog_branch_true by
                simp only [BitVec.ule, bv8_zext32_toNat, bv8_zext64_trunc32_toNat]
                exact decide_eq_true hBreak
              exact hBlk57 k hk2 (by omega) (fun h => by omega)
                (fun _ => strictlyDescendingByKey_of_adj_lt _ fun i hi => by
                  have hLenT : ((xs.drop scanPos).take k).length = k := by
                    simp [List.length_take, List.length_drop, hXsLen]; omega
                  simp only [List.getElem_take, List.getElem_drop]
                  have h1 := hAdj i (by omega)
                  rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)] at h1
                  simpa [Nat.add_assoc] using h1)
            · prog_branch_false by
                simp only [BitVec.ule, bv8_zext32_toNat, bv8_zext64_trunc32_toNat]
                exact decide_eq_false hBreak
              prog_steps_block
              rw [bv8_zext64_trunc32_zext64]
              have hAddK : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
                rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
              rw [hAddK]
              have hAdj' : ∀ i, i + 1 < k + 1 →
                  (xs.getD (scanPos + i + 1) 0#8).toNat < (xs.getD (scanPos + i) 0#8).toNat := by
                intro i hi
                by_cases hlast : i + 1 = k
                · have hiEq : i = k - 1 := by omega
                  have h1 : scanPos + i + 1 = scanPos + k := by omega
                  subst hiEq
                  rw [h1, list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
                  exact Nat.lt_of_not_le hBreak
                · exact hAdj i (by omega)
              by_cases hMore : rem ≠ k + 1
              · prog_branch_true by
                  simp only [bne_iff_ne, ne_eq]
                  intro h; have h1 := congrArg BitVec.toNat h
                  simp [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1; omega
                refine Entails.trans ?_ (ih (rem - (k + 1)) _ (by omega))
                dsimp only [invDesc]
                refine Entails.trans ?_ (sepExists_intro _ (k + 1))
                exact pure_sepConj_intro_left ⟨by omega, by omega, rfl, hAdj', by
                  rw [Nat.add_sub_cancel, list_getD_eq_getElem xs (scanPos + k) (by omega)]⟩ Entails.rfl
              · have hEnd : k + 1 = rem := by omega
                prog_branch_false by
                  simp [hEnd]
                -- BLK 52 -> BLK 56 -> BLK 57
                prog_steps_block
                prog_steps_block
                exact hBlk57 rem (by omega) (Nat.le_refl _) (fun h => by omega)
                  (fun _ => strictlyDescendingByKey_of_adj_lt _ fun i hi => by
                    have hLenT : ((xs.drop scanPos).take rem).length = rem := by
                      simp [List.length_take, List.length_drop, hXsLen]; omega
                    simp only [List.getElem_take, List.getElem_drop]
                    have h1 := hAdj' i (by omega)
                    rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)] at h1
                    simpa [Nat.add_assoc] using h1)
        · -- rem = 2 -> BLK 44 -> BLK 6 or BLK 45 -> BLK 60
          have hRemEq2 : rem = 2 := by omega
          prog_branch_false by simp [hRemEq2]
          prog_steps_block
          by_cases hMinGt2 : 2 < minGood
          · prog_branch_true by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
              exact decide_eq_true hMinGt2
            rw [hRemEq]
            refine Entails.trans ?_ (driftSortU8_blk6_fallback hExt hLenHi hScLo hScHi
              hMinGoodPos hMinGoodLe hXsLen hScanLt hBlk14)
            unfold driftSortU8FixedSlots; sep_perm
          · prog_branch_false by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
              exact decide_eq_false hMinGt2
            -- BLK 45 -> BLK 60
            prog_steps_block
            have hDesc2 : StrictlyDescendingByKey BitVec.toNat ((xs.drop scanPos).take 2) :=
              strictlyDescendingByKey_of_adj_lt _ fun i hi => by
                have hLenT : ((xs.drop scanPos).take 2).length = 2 := by
                  simp [List.length_take, List.length_drop, hXsLen]; omega
                have hi0 : i = 0 := by omega
                subst hi0; simpa [List.getElem_take, List.getElem_drop, b0, b1] using hDesc0
            refine Entails.trans ?_ (driftSortU8_blk60_reverse (runLen := 2)
              (scale := scale) (cmpPtr := cmpPtr) (scratchPtr := scratchPtr)
              (minGood := minGood) (eager := eager) (F := ptsToUninit scratchPtr scLen ∗ F)
              hLenHi hXsLen (Nat.le_refl 2) (by omega) hDesc2 fun xs' hXs'Len hTk hDr hSt => ?_)
            · unfold driftSortU8FixedSlots; sep_perm
            · refine Entails.trans ?_ (hBlk14 xs' 2 true hXs'Len (by omega) (by omega)
                hTk hDr (fun _ => rfl) (fun _ => hSt) (fun hf => Bool.noConfusion hf))
              sep_perm
    · -- rem = 1 -> BLK 11 -> BLK 12 -> BLK 14
      have hRemEq1 : rem = 1 := by omega
      prog_branch_false by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        exact decide_eq_false hRem2
      prog_steps_block
      prog_steps_block
      have hNewWord : 1#64 ||| (BitVec.ofNat 64 1 <<< 1) = driftRunWord 1 true :=
        driftRunWord_make_true (by omega)
      rw [hRemEq1, hNewWord]
      have hSort1 : SortedByKey BitVec.toNat ((xs.drop scanPos).take 1) :=
        sortedByKey_of_adj_le _ fun i hi => by
          have hLenT : ((xs.drop scanPos).take 1).length = 1 := by
            simp [List.length_take, List.length_drop, hXsLen]; omega
          omega
      refine Entails.trans ?_ (hBlk14 xs 1 true hXsLen (by omega) (by omega)
        rfl rfl (fun _ => rfl) (fun _ => StableSortedByKey.of_sorted hSort1)
        (fun hf => Bool.noConfusion hf))
      unfold driftSortU8FixedSlots; sep_perm
  · -- rem < minGood -> BLK 6
    prog_branch_false by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      exact decide_eq_false hRemGeMin
    rw [hRemEq]
    refine Entails.trans ?_ (driftSortU8_blk6_fallback hExt hLenHi hScLo hScHi
      hMinGoodPos hMinGoodLe hXsLen hScanLt hBlk14)
    unfold driftSortU8FixedSlots; sep_perm

/-! ## 3. Epilogue (`BLK 63..65`), Final Collapse (`BLK 8`), & Outer Loop (`BLK 5 / BLK 39 / BLK 40`) -/

/-- Epilogue (`BLK 63 → BLK 64/65`): when `curSorted = true`, returns directly;
    when `curSorted = false` (only possible when `eager = false` and `len0 ≤ scLen`),
    calls full `quicksort` (`BLK 64`) before returning. Reclaims the 704-byte stack frame. -/
private theorem driftSortU8_blk63_epilogue
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood : Nat}
    {ptr scratchPtr cmpPtr scale s40 s48 s64 : BitVec 64}
    {xs0 xs : List (BitVec 8)} {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {curSorted : Bool}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLen2 : 2 ≤ len0) (hLenHi : len0 < 2 ^ 30)
    (hXs0Len : xs0.length = len0) (hXsLen : xs.length = len0)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen) (hScHi : scLen ≤ 2 ^ 63)
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66)
    (hRM : DriftRunsMatch id BitVec.toNat xs0 xs scLen eager 0 [(len0, curSorted)]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8Pads ab ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU8SpillSlots ab s40 s48 s64 ∗
     ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab
        (fun rets =>
          ⌜rets = []⌝ ∗
          |==> (ptsToUninit (ab 0) 704 ∗
                (∃ₛ ys : List (BitVec 8),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u8ListBytes ys) ∗
                  ptsToUninit scratchPtr scLen)))
        tailPost onExit 63
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 (driftRunWord len0 curSorted)] := by
  prog_steps_block
  cases hCS : curSorted with
  | true =>
    subst hCS
    prog_branch_true by
      have h1 : (driftRunWord len0 true &&& 1#64) ≠ 0#64 := by
        intro hz
        have hb := driftRunWord_bit0 (rLen := len0) (rSorted := true)
        simp [hz] at hb
      simp [bne_iff_ne, h1]
    prog_steps_block
    have hSorted : StableSortedByKey BitVec.toNat xs0 xs := by
      simpa [List.map_id] using hRM.singleton_sorted hXs0Len hXsLen
    have hFrame := driftSortU8_frame_reclaim ab ptr scratchPtr cmpPtr scale s40 s48 s64
      len0 scLen minGood eager runsMem powersMem hRunsLen hPowLen
    have hPost : (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scratchPtr scLen) ⊢
        (∃ₛ ys : List (BitVec 8),
          ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u8ListBytes ys) ∗
          ptsToUninit scratchPtr scLen) := by
      refine Entails.trans (pure_sepConj_intro_left hSorted Entails.rfl)
        (sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scratchPtr scLen) xs)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (ProofLib.Arm64.V5.bupd_pair hFrame (bupd_intro _ |>.trans (bupd_mono hPost)))
    sep_perm
  | false =>
    subst hCS
    prog_branch_false by
      have h1 : (driftRunWord len0 false &&& 1#64) = 0#64 := by
        have hb := driftRunWord_bit0 (rLen := len0) (rSorted := false)
        simpa using hb
      simp [h1]
    obtain ⟨hEagF, hLenLeSc, hXsEq⟩ := hRM.singleton_unsorted hXs0Len hXsLen
    subst xs
    -- BLK 64: call full quicksort on whole slice
    unfold driftSortU8FixedSlots
    prog_enter
    prog_steps_block
    have hClzEq : BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 len0 ||| 1#64)) =
        (BitVec.ofNat 64 len0 ||| 1#64).clz := by
      apply BitVec.eq_of_toNat_eq; simp [bvClz64_eq_clz_toNat]
    have hLim := driftsort_clz_limit_bv32 (n := len0)
    have hCall := hExt.hQsortFull hEagF xs0 (driftsortQsortMaxLimit len0)
      (by omega) (Nat.le_refl _)
    rw [hClzEq]
    prog_ext_call! hCall => _
    · exact hExt.hFn1
    · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, hXs0Len]
      refine ⟨trivial, trivial, ?_, ?_, hLenHi, by omega, hScHi⟩
      · rw [← hLim]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
      · rw [driftsortQsortLimit_eq_two_mul_log2 (by omega) (by omega)]
        have : Nat.log2 len0 < 64 := (Nat.log2_lt (by omega : len0 ≠ 0)).mpr (by omega)
        omega
    · refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl)
        (sepExists_elim fun ys => ?_)
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl)
        (pure_sepConj_elim_left fun hYS => ?_)
      simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, ancPivotU8Res]
      prog_steps_block
      have hFrame := driftSortU8_frame_reclaim ab ptr scratchPtr cmpPtr scale s40 s48 s64
        len0 scLen minGood eager runsMem powersMem hRunsLen hPowLen
      have hPost : (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scratchPtr scLen) ⊢
          (∃ₛ ys' : List (BitVec 8),
            ⌜StableSortedByKey BitVec.toNat xs0 ys'⌝ ∗
            ptsTo ptr .full (u8ListBytes ys') ∗
            ptsToUninit scratchPtr scLen) := by
        refine Entails.trans (pure_sepConj_intro_left hYS Entails.rfl)
          (sepExists_intro (fun ys' => ⌜StableSortedByKey BitVec.toNat xs0 ys'⌝ ∗
            ptsTo ptr .full (u8ListBytes ys') ∗ ptsToUninit scratchPtr scLen) ys)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (ProofLib.Arm64.V5.bupd_pair hFrame (bupd_intro _ |>.trans (bupd_mono hPost)))
      unfold driftSortU8FixedSlots; sep_perm

/-- Final collapse when `scanPos = len0` (`BLK 8 → BLK 9/15 → BLK 39 → BLK 63..65`):
    collapses the entire stack down to a single run `(len0, curSorted)` and enters `BLK 63`. -/
private theorem driftSortU8_blk8_finalCollapse
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood top curLen : Nat}
    {ptr scratchPtr cmpPtr scale s40 s48 s64 : BitVec 64}
    {xs0 xs : List (BitVec 8)} {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {below : List (Nat × Bool)} {curSorted : Bool}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLen2 : 2 ≤ len0) (hLenHi : len0 < 2 ^ 30)
    (hXs0Len : xs0.length = len0) (hXsLen : xs.length = len0)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen) (hScHi : scLen ≤ 2 ^ 63)
    (hTop1 : 1 ≤ top) (hBelowLen : below.length = top - 1)
    (hRM : DriftRunsMatch id BitVec.toNat xs0 xs scLen eager 0 (below ++ [(curLen, curSorted)]))
    (hTot : runsTotal (below ++ [(curLen, curSorted)]) = len0)
    (hRA : DriftRunsArrayMatch runsMem below)
    (hPI : DriftPowersInv powersMem top) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8Pads ab ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU8SpillSlots ab s40 s48 s64 ∗
     ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab
        (fun rets =>
          ⌜rets = []⌝ ∗
          |==> (ptsToUninit (ab 0) 704 ∗
                (∃ₛ ys : List (BitVec 8),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u8ListBytes ys) ∗
                  ptsToUninit scratchPtr scLen)))
        tailPost onExit 8
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 (driftRunWord curLen curSorted), .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 len0)] := by
  have hBlk39Done : ∀ (xs' : List (BitVec 8)) (below' : List (Nat × Bool)) (curLen' top' : Nat)
      (curSorted' : Bool) (s40' s48' s64' : BitVec 64),
      xs'.length = len0 →
      xs'.drop len0 = xs0.drop len0 →
      1 ≤ top' → top' ≤ top →
      below'.length = top' - 1 →
      DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0 (below' ++ [(curLen', curSorted')]) →
      runsTotal (below' ++ [(curLen', curSorted')]) = len0 →
      DriftRunsArrayMatch runsMem below' →
      DriftPowersInv powersMem top' →
      (2 ≤ top' → (powersMem.getD (top' - 1) 0#8).toNat < 0) →
      (ptsTo ptr .full (u8ListBytes xs') ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8Pads ab ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU8SpillSlots ab s40' s48' s64' ∗
       ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab
        (fun rets =>
          ⌜rets = []⌝ ∗
          |==> (ptsToUninit (ab 0) 704 ∗
                (∃ₛ ys : List (BitVec 8),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u8ListBytes ys) ∗
                  ptsToUninit scratchPtr scLen)))
        tailPost onExit 39
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 (driftRunWord curLen' curSorted'), .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 1#64, .int .w64 (BitVec.ofNat 64 0)] := by
    intro xs' below' curLen' top' curSorted' s40' s48' s64' hXs'Len _ hT1 _ hBLen' hRM' hTot' hRA' hPI' hPowLt0
    have hTopEq1 : top' = 1 := by
      cases Nat.eq_or_lt_of_le hT1 with
      | inl h => exact h.symm
      | inr h => have := hPowLt0 h; omega
    have hBelowNil : below' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hBelowNil
    have hCurEqLen : curLen' = len0 := by
      simp [runsTotal_cons, runsTotal_nil] at hTot'; omega
    subst curLen'
    have hRunsLen : runsMem.length = 66 := hRA'.1
    have hPowLen : powersMem.length = 66 := hPI'.1
    -- BLK 39: write runsMem[1], powersMem[1], then len0 ≤ len0 is true -> BLK 63
    prog_enter
    prog_pure_n 3
    have hPermR : (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
        driftSortU8Pads ab ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
        driftSortU8SpillSlots ab s40' s48' s64' ∗
        ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
        ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) =
        (ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
         (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
          driftSortU8Pads ab ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab s40' s48' s64' ∗
          ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem))) := by sep_perm
    rw [hPermR]
    refine wpOps_store_u64List_u8 (i := top') ?_ rfl (by omega) ?_
    · change (ab 0 + 96#64) + (BitVec.ofNat 64 top' <<< 3) = (ab 0 + 96#64) + BitVec.ofNat 64 (8 * top')
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    prog_pure_n 2
    have hPermP : (ptsTo (ab 0 + 96#64) .full (u64ListBytes (runsMem.set top' (driftRunWord len0 curSorted'))) ∗
        (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
         driftSortU8Pads ab ∗
         driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         driftSortU8SpillSlots ab s40' s48' s64' ∗
         ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem))) =
        (ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem) ∗
         (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
          driftSortU8Pads ab ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab s40' s48' s64' ∗
          ptsTo (ab 0 + 96#64) .full (u64ListBytes (runsMem.set top' (driftRunWord len0 curSorted'))))) := by sep_perm
    rw [hPermP]
    refine wpOps_store_u8List_u8 (i := top') rfl rfl (by omega) ?_
    prog_steps_block
    prog_branch_true by
      simp [BitVec.ule]
    refine Entails.trans ?_ (driftSortU8_blk63_epilogue
      (minGood := minGood) (cmpPtr := cmpPtr) (scale := scale)
      (s40 := s40') (s48 := s48') (s64 := s64')
      (runsMem := runsMem.set top' (driftRunWord len0 curSorted'))
      (powersMem := powersMem.set top' 0#8)
      hExt hLen2 hLenHi hXs0Len hXs'Len hScLo hScHi
      (by simp [hRunsLen]) (by simp [hPowLen]) (by simpa using hRM'))
    sep_perm
  -- BLK 8: check top ≥ 2
  have hTopLe65 : top ≤ 65 := hPI.top_le
  have hDropNil : xs.drop len0 = xs0.drop len0 := by
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  prog_steps_block
  by_cases hTop2 : 2 ≤ top
  · prog_branch_true by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : top < 2 ^ 64)]
      exact decide_eq_true hTop2
    exact driftSortU8_blk15_collapse (newPow := 0) hExt hLen2 hLenHi hXs0Len hXsLen hScLo hScHi
      (Nat.le_refl _) hTop2 hBelowLen hRM hTot hDropNil hRA hPI (by omega) hBlk39Done
  · prog_branch_false by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : top < 2 ^ 64)]
      exact decide_eq_false hTop2
    -- BLK 9 -> BLK 39
    prog_steps_block
    exact hBlk39Done xs below curLen top curSorted s40 s48 s64 hXsLen
      hDropNil hTop1 (Nat.le_refl _) hBelowLen hRM hTot hRA hPI (fun h => by omega)

/-- Main outer powersort loop (`BLK 5 → BLK 14 → BLK 15/39 → BLK 40 → BLK 5/8`). -/
private theorem driftSortU8_outer_loop
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood : Nat}
    {ptr scratchPtr cmpPtr s40 s48 s64 : BitVec 64}
    {xs0 : List (BitVec 8)} {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLen2 : 2 ≤ len0) (hLenHi : len0 < 2 ^ 30)
    (hXs0Len : xs0.length = len0)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen) (hScHi : scLen ≤ 2 ^ 63)
    (hMinGoodPos : 1 ≤ minGood) (hMinGoodLe : minGood ≤ len0 - len0 / 2)
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66) :
    let scale := BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)
    (ptsTo ptr .full (u8ListBytes xs0) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8Pads ab ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU8SpillSlots ab s40 s48 s64 ∗
     ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab
        (fun rets =>
          ⌜rets = []⌝ ∗
          |==> (ptsToUninit (ab 0) 704 ∗
                (∃ₛ ys : List (BitVec 8),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u8ListBytes ys) ∗
                  ptsToUninit scratchPtr scLen)))
        tailPost onExit 5
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
         .int .w64 1#64, .int .w64 0#64,
         .int .w64 (ab 0 + 630#64), .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 len0)] := by
  let scaleNat := (2 ^ 62 + len0 - 1) / len0
  let scale := BitVec.ofNat 64 scaleNat
  let finalPost : List Val → SepProp := fun rets =>
    ⌜rets = []⌝ ∗
    |==> (ptsToUninit (ab 0) 704 ∗
          (∃ₛ ys : List (BitVec 8),
            ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
            ptsTo ptr .full (u8ListBytes ys) ∗
            ptsToUninit scratchPtr scLen))
  -- Loop invariant at BLK 5 indexed by `rem = len0 - scanPos ≥ 1`
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ xs : List (BitVec 8), ∃ₛ runsM : List (BitVec 64), ∃ₛ powersM : List (BitVec 8),
    ∃ₛ below : List (Nat × Bool), ∃ₛ scanPos : Nat, ∃ₛ top : Nat,
    ∃ₛ curLen : Nat, ∃ₛ curSorted : Bool,
    ∃ₛ s40' : BitVec 64, ∃ₛ s48' : BitVec 64, ∃ₛ s64' : BitVec 64,
      ⌜xs.length = len0 ∧
        scanPos < len0 ∧
        rem = len0 - scanPos ∧
        xs.drop scanPos = xs0.drop scanPos ∧
        (top = 0 → scanPos = 0 ∧ curLen = 0 ∧ curSorted = true ∧ below = [] ∧ xs = xs0) ∧
        (1 ≤ top → below.length = top - 1 ∧
          DriftRunsMatch id BitVec.toNat xs0 xs scLen eager 0 (below ++ [(curLen, curSorted)]) ∧
          runsTotal (below ++ [(curLen, curSorted)]) = scanPos) ∧
        DriftRunsArrayMatch runsM below ∧
        DriftPowersInv powersM top ∧
        args = [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
          .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
          .int .w64 (driftRunWord curLen curSorted), .int .w64 (BitVec.ofNat 64 top),
          .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
          .int .w64 (BitVec.ofNat 64 (len0 - scanPos))]⌝ ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scratchPtr scLen ∗
      driftSortU8Pads ab ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
      driftSortU8SpillSlots ab s40' s48' s64' ∗
      ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
      ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
    (post := finalPost) (tailPost := tailPost) (onExit := onExit) (loopBlk := 5) inv ?_
  · -- Initialize loop at `scanPos = 0, top = 0, curLen = 0, curSorted = true, below = []`
    refine Entails.trans ?_ (hLoop len0 _)
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ xs0)
    refine Entails.trans ?_ (sepExists_intro _ runsMem)
    refine Entails.trans ?_ (sepExists_intro _ powersMem)
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ true)
    refine Entails.trans ?_ (sepExists_intro _ s40)
    refine Entails.trans ?_ (sepExists_intro _ s48)
    refine Entails.trans ?_ (sepExists_intro _ s64)
    have hRA0 : DriftRunsArrayMatch runsMem [] := ⟨hRunsLen, by simp, fun _ hi => by simp at hi⟩
    have hPI0 : DriftPowersInv powersMem 0 := ⟨hPowLen, fun _ _ h => by omega, fun _ _ _ _ h => by omega⟩
    have hWord0 : driftRunWord 0 true = 1#64 := by decide
    refine pure_sepConj_intro_left ⟨hXs0Len, by omega, by omega, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h1 => by omega, hRA0, hPI0, ?_⟩ Entails.rfl
    simp [hWord0]
  · intro rem args ih
    dsimp only [inv]
    refine sepExists_elim fun xs => sepExists_elim fun runsM => sepExists_elim fun powersM =>
      sepExists_elim fun below => sepExists_elim fun scanPos => sepExists_elim fun top =>
      sepExists_elim fun curLen => sepExists_elim fun curSorted =>
      sepExists_elim fun s40' => sepExists_elim fun s48' => sepExists_elim fun s64' =>
      pure_sepConj_elim_left fun ⟨hXsLen, hScanLt, hRemEq, hTail, hTop0, hTopPos, hRA, hPI, hArgs⟩ => ?_
    subst hArgs
    have hCurLeScan : curLen ≤ scanPos := by
      by_cases ht0 : top = 0
      · have := hTop0 ht0; omega
      · have htot := (hTopPos (by omega)).2.2
        simp only [runsTotal_append, runsTotal_cons, runsTotal_nil] at htot; omega
    -- Step 1: Discover next run (`BLK 5 → BLK 14`)
    have hPerm5 :
        (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scratchPtr scLen ∗
         driftSortU8Pads ab ∗
         driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         driftSortU8SpillSlots ab s40' s48' s64' ∗
         ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
         ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM)) =
        (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scratchPtr scLen ∗
         driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         (driftSortU8Pads ab ∗
          driftSortU8SpillSlots ab s40' s48' s64' ∗
          ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
          ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM))) := by sep_perm
    rw [hPerm5]
    refine driftSortU8_blk5_findRun hExt hLenHi hScLo hScHi hMinGoodPos hMinGoodLe hXsLen hScanLt ?_
    intro xs1 nextLen nextSorted hXs1Len hNextPos hNextLe hTake1 hDrop1 hNextEag hNextSort hNextUns
    -- Step 2: BLK 14 computes `newPow` via powersort_power_eq
    unfold driftSortU8FixedSlots
    prog_steps_block
    have hShlScan : BitVec.ofNat 64 scanPos <<< 1 = BitVec.ofNat 64 (2 * scanPos) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hLsrCur : driftRunWord curLen curSorted >>> 1 = BitVec.ofNat 64 curLen :=
      driftRunWord_lsr1 (by omega)
    have hLsrNext : driftRunWord nextLen nextSorted >>> 1 = BitVec.ofNat 64 nextLen :=
      driftRunWord_lsr1 (by omega)
    have hSubA : BitVec.ofNat 64 (2 * scanPos) - BitVec.ofNat 64 curLen =
        BitVec.ofNat 64 (2 * scanPos - curLen) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hAddB : BitVec.ofNat 64 (2 * scanPos) + BitVec.ofNat 64 nextLen =
        BitVec.ofNat 64 (2 * scanPos + nextLen) := (BitVec.ofNat_add (2 * scanPos) nextLen).symm
    have hCurLeScan : curLen ≤ scanPos := by
      by_cases ht0 : top = 0
      · have := (hTop0 ht0).2.1; omega
      · have ⟨_, _, hTot⟩ := hTopPos (by omega)
        simp only [runsTotal_append, runsTotal_cons, runsTotal_nil] at hTot; omega
    have hPowEq := powersort_power_eq hLen2 hLenHi hCurLeScan (by omega) hNextPos
    let newPow :=
      ((BitVec.ofNat 64 (2 * scanPos + nextLen) * BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)) ^^^
       (BitVec.ofNat 64 (2 * scanPos - curLen) * BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0))).clz.toNat
    have hPowLo : 1 ≤ newPow := hPowEq.1
    have hPowHi : newPow ≤ 63 := hPowEq.2.1
    have hClzNewPow : BitVec.ofNat 64 (bvClz
        ((BitVec.ofNat 64 (2 * scanPos + nextLen) * scale) ^^^
         (BitVec.ofNat 64 (2 * scanPos - curLen) * scale))) = BitVec.ofNat 64 newPow := by
      rw [bvClz64_eq_clz_toNat]
    rw [hShlScan, hLsrCur, hLsrNext, hSubA, hAddB, hClzNewPow]
    -- Preserve DriftRunsMatch & tail for xs1
    have hTail1 : xs1.drop (scanPos + nextLen) = xs0.drop (scanPos + nextLen) := by
      rw [hDrop1]
      have h2 := congrArg (List.drop nextLen) hTail
      simpa [List.drop_drop] using h2
    have hNextOrig : (xs.drop scanPos).take nextLen = (xs0.drop scanPos).take nextLen := by
      rw [hTail]
    -- Shared continuation at BLK 39 after optional collapse
    have hBlk39Step : ∀ (xs' : List (BitVec 8)) (below' : List (Nat × Bool))
        (curLen' top' : Nat) (curSorted' : Bool) (s40'' s48'' s64'' : BitVec 64),
        xs'.length = len0 →
        xs'.drop scanPos = xs1.drop scanPos →
        (top' = 0 → scanPos = 0 ∧ curLen' = 0 ∧ curSorted' = true ∧ below' = [] ∧ xs' = xs1) →
        (1 ≤ top' → below'.length = top' - 1 ∧
          DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0 (below' ++ [(curLen', curSorted')]) ∧
          runsTotal (below' ++ [(curLen', curSorted')]) = scanPos) →
        DriftRunsArrayMatch runsM below' →
        DriftPowersInv powersM top' →
        (2 ≤ top' → (powersM.getD (top' - 1) 0#8).toNat < newPow) →
        (ptsTo ptr .full (u8ListBytes xs') ∗
         ptsToUninit scratchPtr scLen ∗
         driftSortU8Pads ab ∗
         driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         driftSortU8SpillSlots ab s40'' s48'' s64'' ∗
         ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
         ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU8_l2 ab finalPost tailPost onExit 39
          [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
           .int .w64 (BitVec.ofNat 64 len0), .int .w64 (ab 0 + 96#64),
           .int .w64 (driftRunWord curLen' curSorted'), .int .w64 (BitVec.ofNat 64 top'),
           .int .w64 (ab 0 + 630#64), .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 (driftRunWord nextLen nextSorted), .int .w64 (BitVec.ofNat 64 newPow)] := by
      intro xs' below' curLen' top' curSorted' s40'' s48'' s64''
        hXs'Len hDropScan hT0' hTPos' hRA' hPI' hPowLt'
      have hTopLe64 : top' ≤ 64 := by
        by_cases h2 : 2 ≤ top'
        · exact hPI'.top_le_64_of_lt h2 (by omega) (hPowLt' h2)
        · omega
      have hRunsLen' : runsM.length = 66 := hRA'.1
      have hPowLen' : powersM.length = 66 := hPI'.1
      -- BLK 39: store runsM[top'] := curRun', powersM[top'] := newPow.truncate 8
      prog_enter
      prog_pure_n 3
      have hPermR : (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
          driftSortU8Pads ab ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab s40'' s48'' s64'' ∗
          ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
          ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM)) =
          (ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM) ∗
           (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
            driftSortU8Pads ab ∗
            driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
            driftSortU8SpillSlots ab s40'' s48'' s64'' ∗
            ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM))) := by sep_perm
      rw [hPermR]
      refine wpOps_store_u64List_u8 (i := top') ?_ rfl (by omega) ?_
      · change (ab 0 + 96#64) + (BitVec.ofNat 64 top' <<< 3) = (ab 0 + 96#64) + BitVec.ofNat 64 (8 * top')
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      prog_pure_n 2
      let runsM' := runsM.set top' (driftRunWord curLen' curSorted')
      have hPermP : (ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM') ∗
          (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
           driftSortU8Pads ab ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
           driftSortU8SpillSlots ab s40'' s48'' s64'' ∗
           ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM))) =
          (ptsTo (ab 0 + 630#64) .full (u8ListBytes powersM) ∗
           (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
            driftSortU8Pads ab ∗
            driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
            driftSortU8SpillSlots ab s40'' s48'' s64'' ∗
            ptsTo (ab 0 + 96#64) .full (u64ListBytes runsM'))) := by sep_perm
      rw [hPermP]
      refine wpOps_store_u8List_u8 (i := top') rfl rfl (by omega) ?_
      prog_steps_block
      -- len0 ≤ scanPos is false (since scanPos < len0) -> BLK 40
      prog_branch_false by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scanPos < 2 ^ 64)]
        exact decide_eq_false (by omega)
      -- BLK 40: advance scanPos' = scanPos + nextLen, top'' = top' + 1, curRun'' = nextRun
      prog_steps_block
      have hTruncPow : BitVec.truncate 8 (BitVec.ofNat 64 newPow) = BitVec.ofNat 8 newPow := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat]
      rw [hTruncPow]
      let powersM' := powersM.set top' (BitVec.ofNat 8 newPow)
      have hPI_next : DriftPowersInv powersM' (top' + 1) :=
        hPI'.push_set (by omega) (fun _ => ⟨hPowLo, by omega⟩) hPowLt'
      -- Build new stack `belowNext ++ [(nextLen, nextSorted)]`
      let belowNext : List (Nat × Bool) :=
        if top' = 0 then [] else below' ++ [(curLen', curSorted')]
      have hBelowNextLen : belowNext.length = (top' + 1) - 1 := by
        by_cases ht0 : top' = 0
        · simp [belowNext, ht0]
        · have := (hTPos' (by omega)).1; simp [belowNext, ht0, this]; omega
      have hRA_next : DriftRunsArrayMatch runsM' belowNext := by
        by_cases ht0 : top' = 0
        · refine ⟨by simp [runsM', hRunsLen'], by simp [belowNext, ht0], fun i hi => by simp [belowNext, ht0] at hi⟩
        · have hbl := (hTPos' (by omega)).1
          simp only [belowNext, ht0, ↓reduceIte]
          refine ⟨by simp [runsM', hRunsLen'], by simp; omega, fun i hi hri => ?_⟩
          by_cases hlast : i = below'.length
          · subst hlast
            have hIdxEq : below'.length + 1 = top' := by omega
            simp only [runsM', hIdxEq, List.getElem_set_self,
              List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          · have hilt : i < below'.length := by simp at hi; omega
            have hne : top' ≠ i + 1 := by omega
            simp only [runsM', List.getElem_set_ne hne, List.getElem_append_left hilt]
            exact hRA'.2.2 i hilt (by omega)
      have hNextRM : DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager scanPos [(nextLen, nextSorted)] := by
        have hSegEq : (xs'.drop scanPos).take nextLen = (xs1.drop scanPos).take nextLen := by
          rw [hDropScan]
        refine ⟨by omega, hNextEag, fun ht => ?_, fun hf => ?_, trivial⟩
        · simpa [List.map_id, hSegEq, ← hNextOrig] using hNextSort ht
        · obtain ⟨hle, heq⟩ := hNextUns hf
          exact ⟨hle, by rw [hSegEq, heq, hNextOrig]⟩
      have hRM_next : DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0
          (belowNext ++ [(nextLen, nextSorted)]) := by
        by_cases ht0 : top' = 0
        · have ⟨hS0, _, _, _, _⟩ := hT0' ht0
          subst hS0
          simpa [belowNext, ht0] using hNextRM
        · have ⟨_, hRM_prev, hTot_prev⟩ := hTPos' (by omega)
          simp only [belowNext, ht0, ↓reduceIte]
          refine hRM_prev.append ?_
          simpa [Nat.zero_add, hTot_prev] using hNextRM
      have hTot_next : runsTotal (belowNext ++ [(nextLen, nextSorted)]) = scanPos + nextLen := by
        by_cases ht0 : top' = 0
        · have ⟨hS0, _, _, _, _⟩ := hT0' ht0
          simp [belowNext, ht0, hS0, runsTotal_cons, runsTotal_nil]
        · have hTot_prev := (hTPos' (by omega)).2.2
          simp only [belowNext, ht0, ↓reduceIte, runsTotal_append, runsTotal_cons, runsTotal_nil] at hTot_prev ⊢
          omega
      have hTail_next : xs'.drop (scanPos + nextLen) = xs0.drop (scanPos + nextLen) := by
        have h2 := congrArg (List.drop nextLen) hDropScan
        rw [List.drop_drop, List.drop_drop] at h2
        exact h2.trans hTail1
      have hAddScan : BitVec.ofNat 64 scanPos + BitVec.ofNat 64 nextLen =
          BitVec.ofNat 64 (scanPos + nextLen) := (BitVec.ofNat_add scanPos nextLen).symm
      have hAddTop : BitVec.ofNat 64 top' + 1#64 = BitVec.ofNat 64 (top' + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hSubRem : BitVec.ofNat 64 len0 - BitVec.ofNat 64 (scanPos + nextLen) =
          BitVec.ofNat 64 (len0 - (scanPos + nextLen)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rw [hLsrNext, hAddScan, hAddTop, hSubRem]
      by_cases hDone : len0 ≤ scanPos + nextLen
      · have hEqLen : scanPos + nextLen = len0 := by omega
        prog_branch_true by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scanPos + nextLen < 2 ^ 64)]
          exact decide_eq_true hDone
        rw [hEqLen] at hTot_next ⊢
        refine Entails.trans ?_ (driftSortU8_blk8_finalCollapse
          (minGood := minGood) (cmpPtr := cmpPtr) (scale := scale)
          (s40 := s40'') (s48 := s48'') (s64 := s64'')
          hExt hLen2 hLenHi hXs0Len hXs'Len
          hScLo hScHi (by omega) hBelowNextLen hRM_next hTot_next hRA_next hPI_next)
        sep_perm
      · prog_branch_false by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scanPos + nextLen < 2 ^ 64)]
          exact decide_eq_false hDone
        -- BLK 41 -> BLK 5 (recursive loop iteration with strictly smaller `len0 - (scanPos + nextLen)`)
        prog_steps_block
        refine Entails.trans ?_ (ih (len0 - (scanPos + nextLen)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ xs')
        refine Entails.trans ?_ (sepExists_intro _ runsM')
        refine Entails.trans ?_ (sepExists_intro _ powersM')
        refine Entails.trans ?_ (sepExists_intro _ belowNext)
        refine Entails.trans ?_ (sepExists_intro _ (scanPos + nextLen))
        refine Entails.trans ?_ (sepExists_intro _ (top' + 1))
        refine Entails.trans ?_ (sepExists_intro _ nextLen)
        refine Entails.trans ?_ (sepExists_intro _ nextSorted)
        refine Entails.trans ?_ (sepExists_intro _ s40'')
        refine Entails.trans ?_ (sepExists_intro _ s48'')
        refine Entails.trans ?_ (sepExists_intro _ s64'')
        refine pure_sepConj_intro_left ⟨hXs'Len, by omega, rfl, hTail_next,
          fun h0 => by omega, fun _ => ⟨hBelowNextLen, hRM_next, hTot_next⟩,
          hRA_next, hPI_next, rfl⟩ ?_
        sep_perm
    -- Now branch on `top < 2` at BLK 14!
    have hTopLe65 : top ≤ 65 := hPI.top_le
    by_cases hTopLt2 : top < 2
    · prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : top < 2 ^ 64)]
        exact decide_eq_true hTopLt2
      have hTop0' : top = 0 → scanPos = 0 ∧ curLen = 0 ∧ curSorted = true ∧ below = [] ∧ xs1 = xs1 := by
        intro ht0; have := hTop0 ht0; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, rfl⟩
      have hTopPos' : 1 ≤ top → below.length = top - 1 ∧
          DriftRunsMatch id BitVec.toNat xs0 xs1 scLen eager 0 (below ++ [(curLen, curSorted)]) ∧
          runsTotal (below ++ [(curLen, curSorted)]) = scanPos := by
        intro h1
        have ⟨hbl, hrm, htot⟩ := hTopPos h1
        exact ⟨hbl, hrm.congr_prefix (by simpa [Nat.zero_add, htot] using hTake1), htot⟩
      refine Entails.trans ?_ (hBlk39Step xs1 below curLen top curSorted s40' s48' s64'
        hXs1Len rfl hTop0' hTopPos' hRA hPI (fun h2 => by omega))
      unfold driftSortU8FixedSlots; sep_perm
    · -- top ≥ 2: call `driftSortU8_blk15_collapse`!
      prog_branch_false by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : top < 2 ^ 64)]
        exact decide_eq_false hTopLt2
      have ⟨hBL, hRM, hTot⟩ := hTopPos (by omega)
      have hRM1 : DriftRunsMatch id BitVec.toNat xs0 xs1 scLen eager 0 (below ++ [(curLen, curSorted)]) :=
        hRM.congr_prefix (by simpa [Nat.zero_add, hTot] using hTake1)
      -- Note: collapse needs `xs1.drop scanPos = xs0.drop scanPos`? Wait: collapse ONLY modifies `[0..scanPos)`,
      -- so we pass `xs0' := xs0.take scanPos ++ xs1.drop scanPos`! That matches `xs0` on `[0..scanPos)`
      -- AND agrees with `xs1` on `[scanPos..len0)`!
      let xs0_mod := xs0.take scanPos ++ xs1.drop scanPos
      have hXs0ModLen : xs0_mod.length = len0 := by
        simp [xs0_mod, List.length_take, List.length_drop, hXs0Len, hXs1Len]; omega
      have hXs0ModTake : xs0_mod.take scanPos = xs0.take scanPos := by
        dsimp only [xs0_mod]; exact List.take_left' (by simp [hXs0Len]; omega)
      have hXs0ModDrop : xs0_mod.drop scanPos = xs1.drop scanPos := by
        dsimp only [xs0_mod]; exact List.drop_left' (by simp [hXs0Len]; omega)
      have hRM1_mod : DriftRunsMatch id BitVec.toNat xs0_mod xs1 scLen eager 0
          (below ++ [(curLen, curSorted)]) :=
        hRM1.congr_ws0 (by simpa [Nat.zero_add, hTot] using hXs0ModTake)
      refine Entails.trans ?_ (driftSortU8_blk15_collapse (xs0 := xs0_mod) (newPow := newPow)
        (ptr := ptr) (scratchPtr := scratchPtr)
        (minGood := minGood) (cmpPtr := cmpPtr) (scale := scale)
        (s40 := s40') (s48 := s48') (s64 := s64')
        hExt hLen2 hLenHi hXs0ModLen hXs1Len hScLo hScHi (by omega) (by omega) hBL hRM1_mod hTot
        hXs0ModDrop.symm hRA hPI hPowHi ?_)
      · unfold driftSortU8FixedSlots; sep_perm
      · intro xs' below' curLen' top' curSorted' s40'' s48'' s64''
          hXs'Len hDropMod hT1' _ hBL' hRM' hTot' hRA' hPI' hPowLt'
        have hRM'_orig : DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0
            (below' ++ [(curLen', curSorted')]) :=
          hRM'.congr_ws0 (by simpa [Nat.zero_add, hTot'] using hXs0ModTake.symm)
        exact hBlk39Step xs' below' curLen' top' curSorted' s40'' s48'' s64''
          hXs'Len (hDropMod.trans hXs0ModDrop) (fun h0 => by omega)
          (fun _ => ⟨hBL', hRM'_orig, hTot'⟩) hRA' hPI' hPowLt'

/-! ## 4. Entry Prologue (`BLK 0..4`) & Full `wpProgCall` Proof -/

private theorem matchGprList_elim {n : Nat} {args : List Val} {k : List (BitVec 64) → SepProp}
    {Q : List Val → SepProp}
    (h : ∀ xs : List (BitVec 64), xs.length = n →
      k xs ⊢ Q (xs.map (Val.int .w64))) :
    matchGprList n args k ⊢ Q args := by
  induction n generalizing args k Q with
  | zero =>
    cases args with
    | nil => exact h [] rfl
    | cons _ _ => exact AtomSep.pure_elim False.elim
  | succ n ih =>
    cases args with
    | nil => exact AtomSep.pure_elim False.elim
    | cons v rest =>
      cases v with
      | int w x =>
        cases w with
        | w64 =>
          exact ih (Q := fun rs => Q (.int .w64 x :: rs)) fun xs hxs => by
            simpa [List.map] using h (x :: xs) (by simp [hxs])
        | _ => exact AtomSep.pure_elim False.elim
      | _ => exact AtomSep.pure_elim False.elim

private theorem driftSortU8_wpProgCall
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {sym : SymId} {eager : Bool} {scLen mcs qsortStack stackNeed : Nat}
    {xs0 : List (BitVec 8)}
    (hFnSym : P.fns sym = some { fn := driftSortU8_l2, cc := 0 })
    (hExt : DriftSortU8ExtHyps P ext eager xs0.length scLen mcs qsortStack) :
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU8Spec xs0 scLen eager stackNeed)).pre args ⊢
      wpProgCall arm64V4Arch .erased P ext cfg (fun o _ => onExit o) sym 0 args
        ((V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU8Spec xs0 scLen eager stackNeed)).post args) := by
  intro args
  unfold V4CallSpec.ofCallSpecExact ProofLib.Arm64.V4.Bridges.mkV4GprSpec
  dsimp only
  refine matchGprList_elim (Q := fun args' =>
    wpProgCall arm64V4Arch .erased P ext cfg (fun o _ => onExit o) sym 0 args'
      (fun rets => matchGprList 6 args' fun xs => matchGprList 0 rets fun rs =>
        (driftSortU8Spec xs0 scLen eager stackNeed).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr)))
    fun gprs hGprsLen => ?_
  rcases gprs with _ | ⟨ptr, _ | ⟨lenBv, _ | ⟨scratchPtr, _ | ⟨scCapBv, _ | ⟨eagerBv, _ | ⟨cmpPtr, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try simp at hGprsLen
  simp only [List.map, driftSortU8Spec, CallSpec.fn6_void, CallSpec.a64, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLenEq, hScEq, hEagEq, hLenHi, hScLo, hScHi⟩ => ?_
  subst hLenEq hScEq hEagEq
  -- Unfold `wpProgCall` to `wpFnTerm` with 704-byte alloca `ab 0`
  refine wpProgCall_enter (A := arm64V4Arch) hFnSym rfl fun ab _ => ?_
  obtain ⟨allocAlign, hAllocList⟩ : ∃ a, driftSortU8_l2.allocas = [{ size := 704, align := a }] := ⟨_, rfl⟩
  have hAlloc : midAllocaRes arm64V4Arch.logic driftSortU8_l2.allocas ab =
      (⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 704) := by
    rw [hAllocList, midAllocaRes_singleton]
    change (⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 704 ∗ emp)) = _
    rw [sepConj_emp]
  rw [hAlloc]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗
      (ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen ∗ ptsToUninit (ab 0) 704))
    (by
      change ((ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen) ∗
        (⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 704)) ⊢ _
      sep_perm)
    (pure_sepConj_elim_left fun hAbBound => ?_)
  let retPost : List Val → SepProp := fun rets =>
    ⌜rets = []⌝ ∗
    |==> (ptsToUninit (ab 0) 704 ∗
      (∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys) ∗
        ptsToUninit scratchPtr scLen))
  have hLift : ∀ rets, retPost rets ⊢
      |==> ((⌜(ab 0).toNat + 704 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 704) ∗
        matchGprList 6 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
          .int .w64 scratchPtr, .int .w64 (BitVec.ofNat 64 scLen),
          .int .w64 (if eager = true then 1#64 else 0#64), .int .w64 cmpPtr] fun xs =>
        matchGprList 0 rets fun rs =>
          (driftSortU8Spec xs0 scLen eager stackNeed).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr)) := fun rets =>
    pure_sepConj_elim_left fun hRets => by
      subst hRets
      refine bupd_mono ?_
      simp only [matchGprList, List.map, driftSortU8Spec, CallSpec.fn6_void, CallSpec.a64, AbiVal.as64]
      rw [sepConj_assoc]
      exact pure_sepConj_intro_left hAbBound Entails.rfl
  refine Entails.trans ?_ (wpFnTerm_mono (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    .erased ext cfg driftSortU8_l2 ab hLift hLift (fun _ _ h => h) _)
  -- Split `ptsToUninit (ab 0) 704` for BLK 0 stores: [4..8), [56..64), [80..88)
  rw [driftSortU8_uninit_split_early ab]
  -- BLK 0: store cmpPtr at [56..64), trunc32(eager) at [4..8), ptr at [80..88), branch on len < 2
  have hTruncEag : BitVec.truncate 32 (if eager = true then 1#64 else 0#64) = eagerWord32 eager := by
    cases eager <;> decide
  have hNorm64 : ∀ a v, ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v :=
    fun a v => by rw [val_encodeLE_w64]; rfl
  have hNorm32 : ∀ a v, ptsTo a .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a .full v :=
    fun a v => by rw [val_encodeLE_w32]; rfl
  prog_steps_block
  rw [hTruncEag]
  simp only [hNorm64, hNorm32]
  by_cases hLt2 : xs0.length < 2
  · -- Early exit: len < 2 -> BLK 65 (ret)
    prog_branch_true by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
      exact decide_eq_true hLt2
    prog_steps_block
    have hSort : StableSortedByKey BitVec.toNat xs0 xs0 := stableSortedByKey_of_lt_two hLt2
    have hPost : (ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen) ⊢
        (∃ₛ ys : List (BitVec 8),
          ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u8ListBytes ys) ∗
          ptsToUninit scratchPtr scLen) := by
      refine Entails.trans (pure_sepConj_intro_left hSort Entails.rfl)
        (sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scratchPtr scLen) xs0)
    have hFrame := driftSortU8_early_frame_reclaim ab eager cmpPtr ptr
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (ProofLib.Arm64.V5.bupd_pair hFrame (bupd_intro _ |>.trans (bupd_mono hPost)))
    sep_perm
  · -- Main path: 2 ≤ len -> BLK 1
    have hLen2 : 2 ≤ xs0.length := by omega
    prog_branch_false by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
      exact decide_eq_false hLt2
    -- Split remaining uninit stack slots for BLK 1..4
    refine Entails.trans (Q :=
        ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen ∗
        ptsToUninit (ab 0) 4 ∗
        ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
        ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 80#64) .full ptr ∗
        (ptsToUninit (ab 0 + 8#64) 48 ∗
         ptsToUninit (ab 0 + 64#64) 16 ∗
         ptsToUninit (ab 0 + 88#64) 616)) (by sep_perm) ?_
    rw [driftSortU8_uninit_split_main ab]
    -- BLK 1: compute scale = ceil(2^62 / len), store scLen at [88..96), scratchPtr at [72..80), scale at [8..16)
    prog_steps_block
    simp only [hNorm64]
    have hUdiv : evalBinOp .udiv .w64 0x4000000000000000#64 (BitVec.ofNat 64 xs0.length) =
        0x4000000000000000#64 / BitVec.ofNat 64 xs0.length := by
      simp only [evalBinOp]
      split
      · rename_i hz
        have hEq : BitVec.ofNat 64 xs0.length = 0#64 := eq_of_beq hz
        rw [hEq]; rfl
      · rfl
    rw [hUdiv]
    have hScaleEq :
        (if ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) * BitVec.ofNat 64 xs0.length ==
              0x4000000000000000#64) = true
          then 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length
          else 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length + 1#64) =
        BitVec.ofNat 64 ((2 ^ 62 + xs0.length - 1) / xs0.length) := by
      have h := powersort_scale_eq (len := xs0.length) (by omega) (by omega)
      dsimp only at h
      cases hc : ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) * BitVec.ofNat 64 xs0.length ==
        0x4000000000000000#64) <;> simp [hc] at h ⊢ <;> exact h
    let scale := BitVec.ofNat 64 ((2 ^ 62 + xs0.length - 1) / xs0.length)
    rw [hScaleEq]
    -- Shared continuation at BLK 4 once `minGood` is stored at [32..40)
    have hBlk4 : ∀ (minGood : Nat),
        1 ≤ minGood → minGood ≤ xs0.length - xs0.length / 2 →
        (ptsTo ptr .full (u8ListBytes xs0) ∗
         ptsToUninit scratchPtr scLen ∗
         ptsToUninit (ab 0) 4 ∗
         ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
         ptsToU64 (ab 0 + 8#64) .full scale ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsToUninit (ab 0 + 48#64) 8 ∗
         ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
         ptsToUninit (ab 0 + 64#64) 8 ∗
         ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen) ∗
         ptsToUninit (ab 0 + 96#64) 528 ∗
         ptsToUninit (ab 0 + 624#64) 6 ∗
         ptsToUninit (ab 0 + 630#64) 66 ∗
         ptsToUninit (ab 0 + 696#64) 8) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg
          driftSortU8_l2 ab retPost retPost
          (fun o _ => onExit o) 4
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 704#64),
           .int .w64 (BitVec.ofNat 64 xs0.length)] := by
      intro minGood hMG1 hMGLe
      -- Materialize spills (40, 48, 64), runsMem (96..624), powersMem (630..696) before BLK 4's first `.load`!
      prog_enter
      prog_pure_n 1
      have hMatPerm1 : ∀ (P1 P2 P3 P4 P5 R : SepProp),
          (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ R) = (P1 ∗ (P2 ∗ (P3 ∗ (P4 ∗ (P5 ∗ R))))) := by
        intros; sep_perm
      have hPermS :
          (ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen ∗
           ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
           ptsToU64 (ab 0 + 8#64) .full scale ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
           ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
           ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗ ptsToU64 (ab 0 + 80#64) .full ptr ∗
           ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen) ∗
           ptsToUninit (ab 0 + 96#64) 528 ∗ ptsToUninit (ab 0 + 624#64) 6 ∗
           ptsToUninit (ab 0 + 630#64) 66 ∗ ptsToUninit (ab 0 + 696#64) 8) =
          (ptsToUninit (ab 0 + 40#64) 8 ∗
           (ptsToUninit (ab 0 + 48#64) 8 ∗
            (ptsToUninit (ab 0 + 64#64) 8 ∗
             (ptsToUninit (ab 0 + 96#64) 528 ∗
              (ptsToUninit (ab 0 + 630#64) 66 ∗
               (ptsTo ptr .full (u8ListBytes xs0) ∗ ptsToUninit scratchPtr scLen ∗
                ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
                ptsToU64 (ab 0 + 8#64) .full scale ∗
                ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
                ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
                ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗ ptsToU64 (ab 0 + 80#64) .full ptr ∗
                ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen) ∗
                ptsToUninit (ab 0 + 624#64) 6 ∗ ptsToUninit (ab 0 + 696#64) 8)))))) := by sep_perm
      rw [hPermS]
      refine wpOps_materialize_u64_load fun s40 => ?_
      refine Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) ?_
      repeat rw [sepConj_assoc]
      refine wpOps_materialize_u64_load fun s48 => ?_
      refine Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) ?_
      repeat rw [sepConj_assoc]
      refine wpOps_materialize_u64_load fun s64 => ?_
      refine Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) ?_
      repeat rw [sepConj_assoc]
      refine wpOps_materialize_uninit_load_top fun runsBytes hRunsBLen => ?_
      obtain ⟨runsMem, hRunsLen, hRunsBytesEq⟩ := u64List_of_bytes_u8 66 runsBytes (by omega)
      rw [← hRunsBytesEq]
      refine Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) ?_
      repeat rw [sepConj_assoc]
      refine wpOps_materialize_uninit_load_top fun powersMem hPowLen => ?_
      -- Now step BLK 4 to branch `len0 ≤ 0` (false) -> BLK 5
      prog_steps_block
      prog_branch_false by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
        exact decide_eq_false (by omega)
      simp only [hNorm64]
      refine Entails.trans ?_ (driftSortU8_outer_loop (cmpPtr := cmpPtr) (s40 := s40) (s48 := s48) (s64 := s64)
        hExt hLen2 hLenHi rfl hScLo hScHi hMG1 hMGLe hRunsLen hPowLen)
      unfold driftSortU8Pads driftSortU8FixedSlots driftSortU8SpillSlots
      sep_perm
    -- Dispatch `len > 4096` (BLK 3: sqrt_approx) vs `len ≤ 4096` (BLK 2: minGood_small_eq)
    by_cases hGt4096 : 4096 < xs0.length
    · prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
        exact decide_eq_true hGt4096
      -- BLK 3: call sqrt_approx(len)
      prog_enter
      prog_steps_block
      prog_ext_call! hExt.hSqrt => _
      · exact hExt.hFn0
      · intro rets
        dsimp only [driftSqrtApproxV4Spec]
        cases rets with
        | nil => exact pure_sepConj_elim_left False.elim
        | cons rv rest =>
          cases rv with
          | int w rv64 =>
            cases w with
            | w64 =>
              cases rest with
              | nil =>
                refine pure_sepConj_elim_left fun hSqrtEq => ?_
                prog_steps_block
                simp only [hNorm64]
                have hBnd := sqrtApprox_bounds (BitVec.ofNat 64 xs0.length) (by
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
                  exact hGt4096)
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)] at hBnd
                let mg := (Pure.sqrtApprox (BitVec.ofNat 64 xs0.length)).toNat
                have hMgBv : Pure.sqrtApprox (BitVec.ofNat 64 xs0.length) = BitVec.ofNat 64 mg := by
                  apply BitVec.eq_of_toNat_eq; simp [mg]
                rw [hSqrtEq, hMgBv]
                refine Entails.trans ?_ (hBlk4 mg hBnd.1 (by omega))
                sep_perm
              | cons _ _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
    · prog_branch_false by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
        exact decide_eq_false hGt4096
      -- BLK 2: minGood = min (len - len / 2) 64
      prog_steps_block
      simp only [hNorm64]
      have hMG := minGood_small_eq hLen2 (by omega)
      dsimp only at hMG
      rw [hMG]
      refine Entails.trans ?_ (hBlk4 (min (xs0.length - xs0.length / 2) 64) (by omega) (by omega))
      sep_perm

/-! ## 5. Linking Against `driftSortU8_lowerSoundWith` & Public Exports -/

private theorem driftQuicksortU8StackNeed_mono {l1 l2 n1 n2 mcs : Nat}
    (hl : l1 ≤ l2) (hn : n1 ≤ n2) :
    driftQuicksortU8StackNeed l1 n1 mcs ≤ driftQuicksortU8StackNeed l2 n2 mcs := by
  unfold driftQuicksortU8StackNeed
  have hm := median3StackNeed_mono (Nat.div_le_div_right (c := 8) hn)
  omega

private theorem driftSqrtApproxV4Spec_eq_mkV4GprSpec :
    driftSqrtApproxV4Spec =
      ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 (fun _ => emp)
        (fun xs rs => ⌜rs.getD 0 0#64 = Pure.sqrtApprox (xs.getD 0 0#64)⌝) := by
  cases h : driftSqrtApproxV4Spec
  dsimp only [driftSqrtApproxV4Spec] at h
  cases h
  dsimp only [ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  congr 1
  · funext args
    cases args with
    | nil => rfl
    | cons v rest =>
      cases v with
      | int w x =>
        cases w with
        | w64 => cases rest <;> rfl
        | _ => rfl
      | _ => rfl
  · funext args rets
    cases args with
    | nil => rfl
    | cons v rest =>
      cases v with
      | int w x =>
        cases w with
        | w64 =>
          cases rest with
          | cons _ _ => rfl
          | nil =>
            cases rets with
            | nil => rfl
            | cons rv rrest =>
              cases rv with
              | int rw rx =>
                cases rw with
                | w64 => cases rrest <;> rfl
                | _ => rfl
              | _ => rfl
        | _ => rfl
      | _ => rfl

private theorem driftSortU8_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (eager : Bool) (mcs stackNeed : Nat)
    (hStack : driftSortU8StackNeed eager xs.length mcs ≤ stackNeed)
    (hMatch : isDriftSortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hQsortSmall : eager = true → ∀ (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU8Spec sub scLen))
    (hQsortFull : eager = false → ∀ (sub : List (BitVec 8)) (limit : Nat),
      sub.length ≤ xs.length →
      limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortU8Spec sub scLen none limit
          (driftQuicksortU8StackNeed limit sub.length mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU8Spec xs scLen eager stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftSortU8AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded driftSortU8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isDriftSortU8Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded driftSortU8CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isDriftSortU8Atom hMatch)
  let qsortStack : Nat :=
    if eager then driftQuicksortSmallU8StackNeed
    else driftQuicksortU8StackNeed (driftsortQsortMaxLimit xs.length) xs.length mcs
  let maxCallee : Nat := max qsortStack mcs
  let symAddr : SymId → BitVec 64
    | 0 => pl'.targetBase (.sym "__ruststd_drift_sqrt_approx" false)
    | 1 => pl'.targetBase (.sym "__ruststd_drift_quicksort" false)
    | 2 => pl'.targetBase (.sym "__ruststd_drift_memcpy" false)
    | 10 => pl'.atomAddr canonDriftSortU8AtomId
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => qsortStack
    | 2 => mcs
    | 10 => 800 + maxCallee
    | _ => 0
  have hAddrSqrt : symAddr 0 = pl.targetBase t.sqrtApproxTarget := by
    simp [symAddr, pl', driftPullPlacementTarget, DriftSortTargets.symMap, driftSymSqrtApprox]
  have hAddrQsort : symAddr 1 = pl.targetBase t.quicksortTarget := by
    simp [symAddr, pl', driftPullPlacementTarget, DriftSortTargets.symMap,
      driftSymSqrtApprox, driftSymQuicksort]
  have hAddrMemcpy : symAddr 2 = pl.targetBase t.memcpyTarget := by
    simp [symAddr, pl', driftPullPlacementTarget, DriftSortTargets.symMap,
      driftSymSqrtApprox, driftSymQuicksort, driftSymMemcpy]
  have hAddrSelf : symAddr 10 = pl.atomAddr atom.id := by
    simp [symAddr, pl', driftPullPlacementTarget]
  -- Build external callee context `ext` and prove `Arm64ExtSound`
  have hCc0 : driftSortU8_ccTable.lookup 0 = some (aapcs64CallConv 6 0 0 0 false) := by decide
  have hCc1 : driftSortU8_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hCc2 : driftSortU8_ccTable.lookup 2 = some (aapcs64CallConv 7 0 0 0 false) := by decide
  have hCc3 : driftSortU8_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  let ext0 := Arm64EnvCtx.empty symAddr driftSortU8_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr driftSortU8_ccTable stackOf
  let ext1 := ext0.withCall 0 1 driftSqrtApproxV4Spec
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv := by
    have hSqrt' : AbiCallOk onExit (ext0.symAddr 0) ctx sqrtApproxSpec .sysv := by
      simpa [ext0, Arm64EnvCtx.empty, hAddrSqrt] using hSqrt
    have h1 := arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 1)
      (preFn := fun _ => emp)
      (postFn := fun xs rs => ⌜rs.getD 0 0#64 = Pure.sqrtApprox (xs.getD 0 0#64)⌝)
      hExt0 hCc1 (by simp [sqrtApproxSpec, stackOf])
      (fun _ => Entails.rfl)
      (fun rb rb' => by simp [sqrtApproxSpec, aapcs64GprVals]; exact Entails.rfl) hSqrt'
    simpa [ext1, driftSqrtApproxV4Spec_eq_mkV4GprSpec] using h1
  let ext2 := ext1.withCallFam 2 3
    (fun (p : Dfrac × List (BitVec 8) × List (BitVec 8)) =>
      V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec p.1 p.2.1 p.2.2 mcs))
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_callSpec (nArgs := 3) (nRets := 0) (sn := fun _ => mcs)
      (specFam := fun (p : Dfrac × List (BitVec 8) × List (BitVec 8)) =>
        ipnsortMemcpySpec p.1 p.2.1 p.2.2 mcs)
      hExt1 hCc3 (fun _ => rfl) (fun _ => Nat.le_refl _)
      (fun p => by simpa [ext1, ext0, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        Arm64EnvCtx.empty, hAddrMemcpy] using hMemcpy p.1 p.2.1 p.2.2)
  -- Helper to finalize once `ext` and `hExtSound`, `hExtHyps` are constructed
  let P : MidProg := MidProg.add MidProg.empty 10 { fn := driftSortU8_l2, cc := 0 }
  have hFinish : ∀ (ext : Arm64EnvCtx),
      ext.symAddr = symAddr →
      ext.callConvs = driftSortU8_ccTable →
      ext.callsInd = (fun _ _ _ => False) →
      Arm64ExtSound onExit ctx ext stackOf .sysv →
      DriftSortU8ExtHyps P ext eager xs.length scLen mcs qsortStack →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
        (driftSortU8Spec xs scLen eager stackNeed) := by
    intro ext hSymExt hCcExt hIndExt hExtSound hExtHyps
    have hStackLe : stackOf 10 ≤ stackNeed := by
      cases eager with
      | true =>
        dsimp only [stackOf, maxCallee, qsortStack]
        simpa [driftSortU8StackNeed, driftSortEagerU8StackNeed] using hStack
      | false =>
        change 800 + max qsortStack mcs ≤ stackNeed
        dsimp only [qsortStack]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hMcsLe : mcs ≤ driftQuicksortU8StackNeed (driftsortQsortMaxLimit xs.length) xs.length mcs := by
          unfold driftQuicksortU8StackNeed driftSortEagerU8StackNeed; omega
        rw [Nat.max_eq_left hMcsLe]
        simpa [driftSortU8StackNeed] using hStack
    have hRes := fnSpecAt_of_callSpec_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 10) (ccId := 0) (nArgs := 6) (nRets := 0)
      (sn := stackNeed) (fn := driftSortU8_l2) (spec := driftSortU8Spec xs scLen eager stackNeed)
      hExtSound (by rw [hCcExt]; exact hCc0) rfl hStackLe ?_
      (driftSortU8_wpProgCall (P := P) (by simp [P, MidProg.add]) hExtHyps)
    · simpa [hSymExt, hAddrSelf] using hRes
    · intro envCtx hSymEq hIndEq hCcEq hCalls
      have hLower := (driftSortU8_lowerSoundWith onExit pl' ctx envCtx maxCallee
        (fun d => stackOf d.sym) hCode' hVen' ?_ ?_).forget
      · rw [hSymExt]; exact hLower
      · intro d hd
        simp only [driftSortU8_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [stackOf, maxCallee] <;> omega
      · intro desc calleeCc sig sp hMem hLk hSig hCall
        have hLk' : ext.callConvs.lookup desc.ccId = some calleeCc := by
          rw [hCcExt]; exact hLk
        have hFlav : desc.flavor = .sysv := by
          simp only [driftSortU8_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> rfl
        rw [hFlav] at hSig
        have hFn := hCalls desc.sym desc.ccId calleeCc sig sp hLk' hSig hCall
        have hTargetEq : pl'.resolveTarget desc.target desc.addend = ext.symAddr desc.sym := by
          simp only [driftSortU8_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> simp [hSymExt, symAddr]
        have hNonWeak : pl'.isUndefWeakTarget desc.target = false := by
          simp only [driftSortU8_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl <;> rfl
        rw [hTargetEq]
        exact ⟨hNonWeak, hFn⟩
  -- Split on `eager` to register the exact quicksort family (`Small` vs `Full`)
  cases eager with
  | true =>
    let ext := ext2.withCallFam 1 2
      (fun (sub : List (BitVec 8)) =>
        V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU8Spec sub scLen))
    have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
      arm64ExtSound_withCallFam_callSpec (nArgs := 7) (nRets := 0)
        (sn := fun _ => driftQuicksortSmallU8StackNeed)
        (specFam := fun sub => driftQuicksortSmallU8Spec sub scLen)
        hExt2 hCc2 (fun _ => rfl) (fun _ => by simp [stackOf, qsortStack])
        (fun sub => by simpa [ext2, ext1, ext0, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
          ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, hAddrQsort]
          using hQsortSmall rfl sub)
    have hExtHyps : DriftSortU8ExtHyps P ext true xs.length scLen mcs qsortStack := by
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · intro _ sub
        exact Or.inl ⟨rfl, rfl, sub, rfl⟩
      · intro hf; exact Bool.noConfusion hf
      · intro dq dst src
        exact Or.inr (Or.inl ⟨rfl, rfl, (dq, dst, src), rfl⟩)
    exact hFinish ext rfl rfl rfl hExtSound hExtHyps
  | false =>
    let QSub := { p : List (BitVec 8) × Nat // p.1.length ≤ xs.length ∧ p.2 ≤ driftsortQsortMaxLimit xs.length }
    let ext := ext2.withCallFam 1 2
      (fun (p : QSub) =>
        V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortU8Spec p.1.1 scLen none p.1.2 qsortStack))
    have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
      arm64ExtSound_withCallFam_callSpec (nArgs := 7) (nRets := 0)
        (sn := fun _ => qsortStack)
        (specFam := fun (p : QSub) => driftQuicksortU8Spec p.1.1 scLen none p.1.2 qsortStack)
        hExt2 hCc2 (fun _ => rfl) (fun _ => by simp [stackOf])
        (fun p => by
          have hFn := hQsortFull rfl p.1.1 p.1.2 p.2.1 p.2.2
          have hMon : driftQuicksortU8StackNeed p.1.2 p.1.1.length mcs ≤ qsortStack := by
            simpa [qsortStack] using driftQuicksortU8StackNeed_mono (mcs := mcs) p.2.2 p.2.1
          have hWeak : ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
              (driftQuicksortU8Spec p.1.1 scLen none p.1.2 qsortStack) :=
            Entails.trans hFn (fnSpecAt_mono
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
              (by simp [driftQuicksortU8Spec, CallSpec.fn7_void]; exact hMon))
          simpa [ext2, ext1, ext0, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, hAddrQsort] using hWeak)
    have hExtHyps : DriftSortU8ExtHyps P ext false xs.length scLen mcs qsortStack := by
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · intro hf; exact Bool.noConfusion hf
      · intro _ sub limit hSubLe hLimLe
        exact Or.inl ⟨rfl, rfl, ⟨(sub, limit), hSubLe, hLimLe⟩, rfl⟩
      · intro dq dst src
        exact Or.inr (Or.inl ⟨rfl, rfl, (dq, dst, src), rfl⟩)
    exact hFinish ext rfl rfl rfl hExtSound hExtHyps

/-- Eager-mode (`eager = true`) `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u8>`:
    requires only `driftQuicksortSmallU8Spec`, `sqrtApproxSpec`, and `ipnsortMemcpySpec`. -/
public theorem ruststd_drift_sort_u8_eager_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (mcs stackNeed : Nat)
    (hStack : driftSortEagerU8StackNeed mcs ≤ stackNeed)
    (hMatch : isDriftSortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hQsortSmall : ∀ (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU8Spec sub scLen)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU8Spec xs scLen true stackNeed) :=
  driftSortU8_canon_fnSpecAt atom t xs scLen true mcs stackNeed hStack hMatch hCode hVen
    hSqrt hMemcpy (fun _ => hQsortSmall) (fun hf => Bool.noConfusion hf)

/-- Eager-mode (`eager = true`) `AbiCallOk` contract for `core::slice::sort::stable::drift::sort<u8>`. -/
public theorem ruststd_drift_sort_u8_eager_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (mcs stackNeed : Nat)
    (hStack : driftSortEagerU8StackNeed mcs ≤ stackNeed)
    (hMatch : isDriftSortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hQsortSmall : ∀ (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU8Spec sub scLen)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU8Spec xs scLen true stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_sort_u8_eager_fnSpecAt atom t xs scLen mcs stackNeed hStack hMatch hCode hVen
      hSqrt hMemcpy hQsortSmall)

/-- Lazy-mode (`eager = false`) `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u8>`:
    requires `driftQuicksortSmallU8Spec`, `driftQuicksortU8Spec`, `sqrtApproxSpec`, and
    `ipnsortMemcpySpec`. -/
public theorem ruststd_drift_sort_u8_lazy_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (mcs stackNeed : Nat)
    (hStack : driftSortU8StackNeed false xs.length mcs ≤ stackNeed)
    (hMatch : isDriftSortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (_hQsortSmall : ∀ (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU8Spec sub scLen))
    (hQsortFull : ∀ (sub : List (BitVec 8)) (limit : Nat),
      sub.length ≤ xs.length →
      limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortU8Spec sub scLen none limit
          (driftQuicksortU8StackNeed limit sub.length mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU8Spec xs scLen false stackNeed) :=
  driftSortU8_canon_fnSpecAt atom t xs scLen false mcs stackNeed hStack hMatch hCode hVen
    hSqrt hMemcpy (fun hf => Bool.noConfusion hf) (fun _ => hQsortFull)

/-- Lazy-mode (`eager = false`) `AbiCallOk` contract for `core::slice::sort::stable::drift::sort<u8>`. -/
public theorem ruststd_drift_sort_u8_lazy_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (mcs stackNeed : Nat)
    (hStack : driftSortU8StackNeed false xs.length mcs ≤ stackNeed)
    (hMatch : isDriftSortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hQsortSmall : ∀ (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU8Spec sub scLen))
    (hQsortFull : ∀ (sub : List (BitVec 8)) (limit : Nat),
      sub.length ≤ xs.length →
      limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortU8Spec sub scLen none limit
          (driftQuicksortU8StackNeed limit sub.length mcs))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU8Spec xs scLen false stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_sort_u8_lazy_fnSpecAt atom t xs scLen mcs stackNeed hStack hMatch hCode hVen
      hSqrt hMemcpy hQsortSmall hQsortFull)

end VerifiedLibraries.RustStd.Sort
