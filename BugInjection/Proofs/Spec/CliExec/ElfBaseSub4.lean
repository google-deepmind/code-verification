/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process.Types
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect

/-!
# Mod-16 Filtered Direct-ELF `baseLines` Loader (`ElfBaseSub4`)

Computes each depth-4 low-bit residue slice (`hi % 16 = m`) of `loadRegionsLines elf.segments`
directly (`loadRegionsLinesSub4 m elf.segments`) by skipping `btSet` and `buildLine64Direct` on
the `15/16` non-matching cache lines. Proves structural equality with the twig-splitting projection
`btSub4 m (loadRegionsLines elf.segments)` and reconstructs both `isFullDepth4` and `mkDepth4`
from the 16 non-empty slices (`elfFullValidElf_of_sub4`), keeping every `BaseCheck<i>` module well
below the `16 GiB` per-module Lean memory budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.ElfBaseSub4

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (CliElfAddrs)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree Cell Line64 UniformLoadRes
  bool_rec_eq btGet btGet_twig btSet btSet6Cell btSet6Cell_eq btSet58Line btSet58Line_eq
  buildLine64Direct drop63Bytes flushAndSetCells loadRegionFast loadUniform64
  mkBranchL_eq mkBranchR_eq mkTwig_eq nat_rec_mod2_eq regionToCells setCellsAt
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemLine (loadRegionsLines)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced addrsOfFullPlaced isFullDepth3 isFullDepth4 mkDepth3 mkDepth4
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullValidElf elfFullValidElf_of_parts extractElfBaseLinesElf
  extractElfScalarsAndOkElf extractImageHooksElf
)

/-! ## 1. Twig-Splitting Depth-4 Projections (`btChildL`, `btChildR`, `btSub4`) -/

/-- Left (`k % 2 = 0`) child of a `BinTree`, splitting `.twig` nodes by low bit. -/
def btChildL {α : Type} : BinTree α → BinTree α
  | .empty => .empty
  | .twig kj u => if Nat.beq (Nat.mod kj 2) 0 then .twig (Nat.div kj 2) u else .empty
  | .branch lo _ => lo

/-- Right (`k % 2 = 1`) child of a `BinTree`, splitting `.twig` nodes by low bit. -/
def btChildR {α : Type} : BinTree α → BinTree α
  | .empty => .empty
  | .twig kj u => if Nat.beq (Nat.mod kj 2) 0 then .empty else .twig (Nat.div kj 2) u
  | .branch _ hi => hi

/-- Select child bit `b` (`0` = left, nonzero = right) via `btChildL`/`btChildR`. -/
def btChildBit {α : Type} (b : Nat) (t : BinTree α) : BinTree α :=
  if Nat.beq b 0 then btChildL t else btChildR t

/-- Twig-splitting depth-3 subtree for low-bit residue `hi % 8 = m`. -/
def btSub3 {α : Type} (m : Nat) (t : BinTree α) : BinTree α :=
  match m with
  | 0 => btChildL (btChildL (btChildL t))
  | 1 => btChildL (btChildL (btChildR t))
  | 2 => btChildL (btChildR (btChildL t))
  | 3 => btChildL (btChildR (btChildR t))
  | 4 => btChildR (btChildL (btChildL t))
  | 5 => btChildR (btChildL (btChildR t))
  | 6 => btChildR (btChildR (btChildL t))
  | _ => btChildR (btChildR (btChildR t))

/-- Twig-splitting depth-4 subtree for low-bit residue `hi % 16 = m`. -/
def btSub4 {α : Type} (m : Nat) (t : BinTree α) : BinTree α :=
  match m with
  | 0  => btSub3 0 (btChildL t)
  | 1  => btSub3 0 (btChildR t)
  | 2  => btSub3 1 (btChildL t)
  | 3  => btSub3 1 (btChildR t)
  | 4  => btSub3 2 (btChildL t)
  | 5  => btSub3 2 (btChildR t)
  | 6  => btSub3 3 (btChildL t)
  | 7  => btSub3 3 (btChildR t)
  | 8  => btSub3 4 (btChildL t)
  | 9  => btSub3 4 (btChildR t)
  | 10 => btSub3 5 (btChildL t)
  | 11 => btSub3 5 (btChildR t)
  | 12 => btSub3 6 (btChildL t)
  | 13 => btSub3 6 (btChildR t)
  | 14 => btSub3 7 (btChildL t)
  | _  => btSub3 7 (btChildR t)

/-- `true` iff `t` is `.twig _` or `.branch _ _`. -/
def btNonEmpty {α : Type} : BinTree α → Bool
  | .empty => false
  | _ => true

@[simp] theorem btSub4_empty {α : Type} (m : Nat) :
    btSub4 m (.empty : BinTree α) = .empty := by
  unfold btSub4
  repeat (split <;> try rfl)

private theorem btSet_empty_eq_twig {α : Type} (d k : Nat) (v : α) :
    btSet d (.empty : BinTree α) k v = .twig k v := by
  cases d <;> simp [btSet]

private theorem btSet_twig_same_eq {α : Type} (d k : Nat) (u v : α) :
    btSet d (.twig k u) k v = .twig k v := by
  cases d with
  | zero => simp [btSet]
  | succ d => simp [btSet]

private theorem btChildL_btSet_succ {α : Type} (d : Nat) (t : BinTree α) (k : Nat) (v : α) :
    btChildL (btSet (d + 1) t k v) =
      if Nat.beq (Nat.mod k 2) 0 then btSet d (btChildL t) (Nat.div k 2) v else btChildL t := by
  cases t with
  | empty =>
    simp only [btSet, mkTwig_eq, btChildL]
    cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp [btSet_empty_eq_twig]
  | branch lo hi =>
    simp only [btSet, nat_rec_mod2_eq, mkBranchL_eq, mkBranchR_eq, btChildL]
    cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp
  | twig kj u =>
    simp only [btSet, bool_rec_eq, nat_rec_mod2_eq, btChildL]
    cases hkkj : Nat.beq k kj with
    | true =>
      have heq : k = kj := Nat.beq_eq.mp hkkj
      subst heq
      simp only [↓reduceIte]
      cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp [btSet_twig_same_eq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mkTwig_eq, mkBranchL_eq, mkBranchR_eq]
      cases hkj : Nat.beq (Nat.mod kj 2) 0 <;> cases hk : Nat.beq (Nat.mod k 2) 0 <;>
        simp [btSet_empty_eq_twig]

private theorem btChildR_btSet_succ {α : Type} (d : Nat) (t : BinTree α) (k : Nat) (v : α) :
    btChildR (btSet (d + 1) t k v) =
      if Nat.beq (Nat.mod k 2) 0 then btChildR t else btSet d (btChildR t) (Nat.div k 2) v := by
  cases t with
  | empty =>
    simp only [btSet, mkTwig_eq, btChildR]
    cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp [btSet_empty_eq_twig]
  | branch lo hi =>
    simp only [btSet, nat_rec_mod2_eq, mkBranchL_eq, mkBranchR_eq, btChildR]
    cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp
  | twig kj u =>
    simp only [btSet, bool_rec_eq, nat_rec_mod2_eq, btChildR]
    cases hkkj : Nat.beq k kj with
    | true =>
      have heq : k = kj := Nat.beq_eq.mp hkkj
      subst heq
      simp only [↓reduceIte]
      cases hk : Nat.beq (Nat.mod k 2) 0 <;> simp [btSet_twig_same_eq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mkTwig_eq, mkBranchL_eq, mkBranchR_eq]
      cases hkj : Nat.beq (Nat.mod kj 2) 0 <;> cases hk : Nat.beq (Nat.mod k 2) 0 <;>
        simp [btSet_empty_eq_twig]

private theorem btChildBit_btSet_succ {α : Type} (b : Nat) (hb : b < 2)
    (d : Nat) (t : BinTree α) (k : Nat) (v : α) :
    btChildBit b (btSet (d + 1) t k v) =
      if Nat.beq (Nat.mod k 2) b then btSet d (btChildBit b t) (Nat.div k 2) v
      else btChildBit b t := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · simp only [btChildBit, Nat.beq_eq, ↓reduceIte, btChildL_btSet_succ]
  · have h10 : Nat.beq 1 0 = false := rfl
    simp only [btChildBit, h10, Bool.false_eq_true, ↓reduceIte, btChildR_btSet_succ]
    have hiff : Nat.beq (Nat.mod k 2) 0 = !(Nat.beq (Nat.mod k 2) 1) := by
      have hlt : Nat.mod k 2 < 2 := Nat.mod_lt k (by omega)
      match h : Nat.mod k 2, hlt with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, hlt => omega
    rw [hiff]
    cases Nat.beq (Nat.mod k 2) 1 <;> rfl

private theorem btSub4_eq_bits {α : Type} (m : Nat) (hm : m < 16) (t : BinTree α) :
    btSub4 m t =
      btChildBit (m / 8 % 2)
        (btChildBit (m / 4 % 2)
          (btChildBit (m / 2 % 2)
            (btChildBit (m % 2) t))) := by
  match m, hm with
  | 0, _  => rfl
  | 1, _  => rfl
  | 2, _  => rfl
  | 3, _  => rfl
  | 4, _  => rfl
  | 5, _  => rfl
  | 6, _  => rfl
  | 7, _  => rfl
  | 8, _  => rfl
  | 9, _  => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, hm => omega

/-- Exact structural commutation of `btSub4` with `btSet (d + 4)`. -/
theorem btSub4_btSet_add4 {α : Type} (m : Nat) (hm : m < 16) (d : Nat) (t : BinTree α)
    (k : Nat) (v : α) :
    btSub4 m (btSet (d + 4) t k v) =
      if Nat.beq (Nat.mod k 16) m then btSet d (btSub4 m t) (Nat.div k 16) v
      else btSub4 m t := by
  rw [btSub4_eq_bits m hm, btSub4_eq_bits m hm]
  have hd0 : Nat.div k 2 = k / 2 := rfl
  have hd1 : Nat.div (k / 2) 2 = k / 4 := by change (k / 2) / 2 = k / 4; omega
  have hd2 : Nat.div (k / 4) 2 = k / 8 := by change (k / 4) / 2 = k / 8; omega
  have hd3 : Nat.div (k / 8) 2 = Nat.div k 16 := by change (k / 8) / 2 = k / 16; omega
  rw [btChildBit_btSet_succ (m % 2) (by omega) (d + 3) t k v, hd0]
  by_cases h0 : Nat.beq (Nat.mod k 2) (m % 2) = true
  · simp only [h0, ↓reduceIte]
    rw [btChildBit_btSet_succ (m / 2 % 2) (by omega) (d + 2) _ (k / 2) v, hd1]
    by_cases h1 : Nat.beq (Nat.mod (k / 2) 2) (m / 2 % 2) = true
    · simp only [h1, ↓reduceIte]
      rw [btChildBit_btSet_succ (m / 4 % 2) (by omega) (d + 1) _ (k / 4) v, hd2]
      by_cases h2 : Nat.beq (Nat.mod (k / 4) 2) (m / 4 % 2) = true
      · simp only [h2, ↓reduceIte]
        rw [btChildBit_btSet_succ (m / 8 % 2) (by omega) d _ (k / 8) v, hd3]
        by_cases h3 : Nat.beq (Nat.mod (k / 8) 2) (m / 8 % 2) = true
        · have heq : Nat.beq (Nat.mod k 16) m = true := by
            rw [Nat.beq_eq] at h0 h1 h2 h3 ⊢
            change k % 16 = m
            change k % 2 = m % 2 at h0
            change k / 2 % 2 = m / 2 % 2 at h1
            change k / 4 % 2 = m / 4 % 2 at h2
            change k / 8 % 2 = m / 8 % 2 at h3
            omega
          simp [h3, heq]
        · have hne : Nat.beq (Nat.mod k 16) m = false := by
            apply Bool.eq_false_iff.mpr; intro heq
            apply h3; rw [Nat.beq_eq] at heq ⊢
            change k % 16 = m at heq; change k / 8 % 2 = m / 8 % 2; omega
          simp [h3, hne]
      · have hne : Nat.beq (Nat.mod k 16) m = false := by
          apply Bool.eq_false_iff.mpr; intro heq
          apply h2; rw [Nat.beq_eq] at heq ⊢
          change k % 16 = m at heq; change k / 4 % 2 = m / 4 % 2; omega
        simp [h2, hne]
    · have hne : Nat.beq (Nat.mod k 16) m = false := by
        apply Bool.eq_false_iff.mpr; intro heq
        apply h1; rw [Nat.beq_eq] at heq ⊢
        change k % 16 = m at heq; change k / 2 % 2 = m / 2 % 2; omega
      simp [h1, hne]
  · have hne : Nat.beq (Nat.mod k 16) m = false := by
      apply Bool.eq_false_iff.mpr; intro heq
      apply h0; rw [Nat.beq_eq] at heq ⊢
      change k % 16 = m at heq; change k % 2 = m % 2; omega
    simp [h0, hne]

private theorem btGet_succ_bit {α : Type} (d : Nat) (t : BinTree α) (k : Nat) :
    btGet (d + 1) t k = btGet d (btChildBit (k % 2) t) (k / 2) := by
  have hmod : Nat.mod k 2 = k % 2 := rfl
  have hdiv : Nat.div k 2 = k / 2 := rfl
  cases t with
  | empty =>
    cases hk : k % 2 <;> simp [btGet, btChildBit, btChildL, btChildR]
  | branch lo hi =>
    simp only [btGet, btChildBit, btChildL, btChildR, hmod, hdiv]
    cases Nat.beq (k % 2) 0 <;> rfl
  | twig kj u =>
    simp only [btGet, btChildBit, btChildL, btChildR]
    have hmkj : Nat.mod kj 2 = kj % 2 := rfl
    have hdkj : Nat.div kj 2 = kj / 2 := rfl
    rw [hmkj, hdkj]
    by_cases hk0 : k % 2 = 0
    · have hb0 : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hk0
      simp only [hb0, ↓reduceIte]
      by_cases hkj0 : kj % 2 = 0
      · have hbkj : Nat.beq (kj % 2) 0 = true := Nat.beq_eq.mpr hkj0
        simp only [hbkj, ↓reduceIte, btGet_twig]
        have hiff : Nat.beq k kj = Nat.beq (k / 2) (kj / 2) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.beq_eq]; omega
        rw [hiff]
      · have hbkj : Nat.beq (kj % 2) 0 = false :=
          Bool.eq_false_iff.mpr (fun h => hkj0 (Nat.beq_eq.mp h))
        have hne : Nat.beq k kj = false :=
          Bool.eq_false_iff.mpr (fun h => hkj0 (Nat.beq_eq.mp h ▸ hk0))
        simp [hbkj, hne]
    · have hb0 : Nat.beq (k % 2) 0 = false :=
        Bool.eq_false_iff.mpr (fun h => hk0 (Nat.beq_eq.mp h))
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hkj0 : kj % 2 = 0
      · have hbkj : Nat.beq (kj % 2) 0 = true := Nat.beq_eq.mpr hkj0
        have hne : Nat.beq k kj = false :=
          Bool.eq_false_iff.mpr (fun h => hk0 (Nat.beq_eq.mp h ▸ hkj0))
        simp [hbkj, hne]
      · have hbkj : Nat.beq (kj % 2) 0 = false :=
          Bool.eq_false_iff.mpr (fun h => hkj0 (Nat.beq_eq.mp h))
        simp only [hbkj, Bool.false_eq_true, ↓reduceIte, btGet_twig]
        have hiff : Nat.beq k kj = Nat.beq (k / 2) (kj / 2) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.beq_eq]; omega
        rw [hiff]

/-- Exact lookup through `btSub4`: `btGet (d + 4) t k = btGet d (btSub4 (k % 16) t) (k / 16)`. -/
theorem btGet_add4_eq_btSub4 {α : Type} (d : Nat) (t : BinTree α) (k : Nat) :
    btGet (d + 4) t k = btGet d (btSub4 (Nat.mod k 16) t) (Nat.div k 16) := by
  have hm : Nat.mod k 16 < 16 := Nat.mod_lt k (by omega)
  rw [btSub4_eq_bits (Nat.mod k 16) hm t]
  rw [btGet_succ_bit (d + 3) t k,
      btGet_succ_bit (d + 2) _ (k / 2),
      btGet_succ_bit (d + 1) _ (k / 2 / 2),
      btGet_succ_bit d _ (k / 2 / 2 / 2)]
  have hb0 : k % 2 = Nat.mod k 16 % 2 := by change k % 2 = k % 16 % 2; omega
  have hb1 : k / 2 % 2 = Nat.mod k 16 / 2 % 2 := by change k / 2 % 2 = k % 16 / 2 % 2; omega
  have hb2 : k / 2 / 2 % 2 = Nat.mod k 16 / 4 % 2 := by change k / 2 / 2 % 2 = k % 16 / 4 % 2; omega
  have hb3 : k / 2 / 2 / 2 % 2 = Nat.mod k 16 / 8 % 2 := by
    change k / 2 / 2 / 2 % 2 = k % 16 / 8 % 2; omega
  have hd : k / 2 / 2 / 2 / 2 = Nat.div k 16 := by change k / 2 / 2 / 2 / 2 = k / 16; omega
  rw [hb0, hb1, hb2, hb3, hd]

/-! ## 2. Depth-4 Spine and `mkDepth4` Reconstruction from Non-Empty `btSub4` Slices -/

private theorem eq_branch_of_children_nonEmpty {α : Type} {t : BinTree α}
    (hl : btNonEmpty (btChildL t) = true) (hr : btNonEmpty (btChildR t) = true) :
    t = .branch (btChildL t) (btChildR t) := by
  cases t with
  | empty => simp [btChildL, btNonEmpty] at hl
  | twig kj u =>
    simp only [btChildL, btChildR] at hl hr
    cases h : Nat.beq (Nat.mod kj 2) 0
    · simp [h, btNonEmpty] at hl
    · simp [h, btNonEmpty] at hr
  | branch _ _ => rfl

theorem eq_mkDepth3_of_btSub3 {α : Type} {t b0 b1 b2 b3 b4 b5 b6 b7 : BinTree α}
    (h0 : btSub3 0 t = b0) (h1 : btSub3 1 t = b1) (h2 : btSub3 2 t = b2) (h3 : btSub3 3 t = b3)
    (h4 : btSub3 4 t = b4) (h5 : btSub3 5 t = b5) (h6 : btSub3 6 t = b6) (h7 : btSub3 7 t = b7)
    (n0 : btNonEmpty b0 = true) (n1 : btNonEmpty b1 = true) (n2 : btNonEmpty b2 = true) (n3 : btNonEmpty b3 = true)
    (n4 : btNonEmpty b4 = true) (n5 : btNonEmpty b5 = true) (n6 : btNonEmpty b6 = true) (n7 : btNonEmpty b7 = true) :
    isFullDepth3 t = true ∧ t = mkDepth3 b0 b1 b2 b3 b4 b5 b6 b7 := by
  change btChildL (btChildL (btChildL t)) = b0 at h0
  change btChildL (btChildL (btChildR t)) = b1 at h1
  change btChildL (btChildR (btChildL t)) = b2 at h2
  change btChildL (btChildR (btChildR t)) = b3 at h3
  change btChildR (btChildL (btChildL t)) = b4 at h4
  change btChildR (btChildL (btChildR t)) = b5 at h5
  change btChildR (btChildR (btChildL t)) = b6 at h6
  change btChildR (btChildR (btChildR t)) = b7 at h7
  have hll : btChildL (btChildL t) = .branch b0 b4 := by
    rw [← h0, ← h4]; exact eq_branch_of_children_nonEmpty (h0.symm ▸ n0) (h4.symm ▸ n4)
  have hlr : btChildR (btChildL t) = .branch b2 b6 := by
    rw [← h2, ← h6]; exact eq_branch_of_children_nonEmpty (h2.symm ▸ n2) (h6.symm ▸ n6)
  have hrl : btChildL (btChildR t) = .branch b1 b5 := by
    rw [← h1, ← h5]; exact eq_branch_of_children_nonEmpty (h1.symm ▸ n1) (h5.symm ▸ n5)
  have hrr : btChildR (btChildR t) = .branch b3 b7 := by
    rw [← h3, ← h7]; exact eq_branch_of_children_nonEmpty (h3.symm ▸ n3) (h7.symm ▸ n7)
  have hl : btChildL t = .branch (.branch b0 b4) (.branch b2 b6) := by
    rw [← hll, ← hlr]; exact eq_branch_of_children_nonEmpty (by rw [hll]; rfl) (by rw [hlr]; rfl)
  have hr : btChildR t = .branch (.branch b1 b5) (.branch b3 b7) := by
    rw [← hrl, ← hrr]; exact eq_branch_of_children_nonEmpty (by rw [hrl]; rfl) (by rw [hrr]; rfl)
  have ht : t = mkDepth3 b0 b1 b2 b3 b4 b5 b6 b7 := by
    unfold mkDepth3
    rw [← hl, ← hr]
    exact eq_branch_of_children_nonEmpty (by rw [hl]; rfl) (by rw [hr]; rfl)
  exact ⟨by rw [ht]; rfl, ht⟩

theorem eq_mkDepth4_of_btSub4 {α : Type}
    {t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BinTree α}
    (h0  : btSub4 0  t = b0)  (h1  : btSub4 1  t = b1)
    (h2  : btSub4 2  t = b2)  (h3  : btSub4 3  t = b3)
    (h4  : btSub4 4  t = b4)  (h5  : btSub4 5  t = b5)
    (h6  : btSub4 6  t = b6)  (h7  : btSub4 7  t = b7)
    (h8  : btSub4 8  t = b8)  (h9  : btSub4 9  t = b9)
    (h10 : btSub4 10 t = b10) (h11 : btSub4 11 t = b11)
    (h12 : btSub4 12 t = b12) (h13 : btSub4 13 t = b13)
    (h14 : btSub4 14 t = b14) (h15 : btSub4 15 t = b15)
    (n0  : btNonEmpty b0  = true) (n1  : btNonEmpty b1  = true)
    (n2  : btNonEmpty b2  = true) (n3  : btNonEmpty b3  = true)
    (n4  : btNonEmpty b4  = true) (n5  : btNonEmpty b5  = true)
    (n6  : btNonEmpty b6  = true) (n7  : btNonEmpty b7  = true)
    (n8  : btNonEmpty b8  = true) (n9  : btNonEmpty b9  = true)
    (n10 : btNonEmpty b10 = true) (n11 : btNonEmpty b11 = true)
    (n12 : btNonEmpty b12 = true) (n13 : btNonEmpty b13 = true)
    (n14 : btNonEmpty b14 = true) (n15 : btNonEmpty b15 = true) :
    isFullDepth4 t = true ∧ t = mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
  dsimp only [btSub4] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨_, hl⟩ := eq_mkDepth3_of_btSub3 h0 h2 h4 h6 h8 h10 h12 h14 n0 n2 n4 n6 n8 n10 n12 n14
  obtain ⟨_, hr⟩ := eq_mkDepth3_of_btSub3 h1 h3 h5 h7 h9 h11 h13 h15 n1 n3 n5 n7 n9 n11 n13 n15
  have ht : t = mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    unfold mkDepth4
    rw [← hl, ← hr]
    exact eq_branch_of_children_nonEmpty (by rw [hl]; rfl) (by rw [hr]; rfl)
  exact ⟨by rw [ht]; rfl, ht⟩

/-! ## 3. Mod-16 Filtered Region Loader (`loadRegionsLinesSub4`) and Exact Soundness -/

/-- Strict depth-54 cache-line update matching `btSet58Line` on a single mod-16 slice. -/
def btSet54Line (sub : BinTree Line64) (hiDiv16 : Nat) (ln : Line64) : BinTree Line64 :=
  match ln with
  | .empty => btSet 54 sub hiDiv16 .empty
  | .twig j u => btSet 54 sub hiDiv16 (.twig j u)
  | .branch x y => btSet 54 sub hiDiv16 (.branch x y)

@[simp] theorem btSet54Line_eq (sub : BinTree Line64) (hiDiv16 : Nat) (ln : Line64) :
    btSet54Line sub hiDiv16 ln = btSet 54 sub hiDiv16 ln := by
  cases ln <;> rfl

attribute [local irreducible] drop63Bytes buildLine64Direct

/-- Mod-16 filtered counterpart of `loadUniform64`: skips `buildLine64Direct` and `btSet` on the
`15/16` lines with `hi % 16 ≠ m`. -/
def loadUniform64Sub4 (m : Nat) (cp : Option (Perm × LinuxVmMeta)) :
    Nat → Nat → Nat → BinTree Line64 → List (BitVec 8) → UniformLoadRes
  | 0, _, loaded, sub, bs => ⟨sub, loaded, bs⟩
  | q + 1, hi, loaded, sub, bs =>
    match drop63Bytes bs with
    | [] => ⟨sub, loaded, bs⟩
    | _ :: rest =>
      let hi' := Nat.add hi 1
      match Nat.add loaded 1 with
      | 0 => ⟨sub, 0, rest⟩
      | l + 1 =>
        if Nat.beq (Nat.mod hi 16) m then
          let lazyLn := buildLine64Direct cp bs
          match btSet 54 sub (Nat.div hi 16) lazyLn with
          | .empty => loadUniform64Sub4 m cp q hi' (Nat.succ l) .empty rest
          | .twig j u => loadUniform64Sub4 m cp q hi' (Nat.succ l) (.twig j u) rest
          | .branch x y => loadUniform64Sub4 m cp q hi' (Nat.succ l) (.branch x y) rest
        else
          loadUniform64Sub4 m cp q hi' (Nat.succ l) sub rest

theorem loadUniform64Sub4_eq (m : Nat) (hm : m < 16) (cp : Option (Perm × LinuxVmMeta)) :
    ∀ (q hi loaded : Nat) (lines : BinTree Line64) (bs : List (BitVec 8)),
      loadUniform64Sub4 m cp q hi loaded (btSub4 m lines) bs =
        let r := loadUniform64 cp q hi loaded lines bs
        ⟨btSub4 m r.lines, r.loaded, r.rest⟩
  | 0, _, _, _, _ => rfl
  | q + 1, hi, loaded, lines, bs => by
    rw [loadUniform64.eq_2, loadUniform64Sub4.eq_2]
    cases hd : drop63Bytes bs with
    | nil => rfl
    | cons _ rest =>
      dsimp only
      have hcomm := btSub4_btSet_add4 m hm 54 lines hi (buildLine64Direct cp bs)
      cases hmod : Nat.beq (Nat.mod hi 16) m with
      | true =>
        simp only [↓reduceIte]
        simp only [hmod, ↓reduceIte] at hcomm
        have hrec := loadUniform64Sub4_eq m hm cp q (Nat.add hi 1) (Nat.succ loaded)
          (btSet 58 lines hi (buildLine64Direct cp bs)) rest
        rw [hcomm] at hrec
        generalize btSet 58 lines hi (buildLine64Direct cp bs) = tFull at hrec ⊢
        generalize btSet 54 (btSub4 m lines) (Nat.div hi 16) (buildLine64Direct cp bs) = tSub at hrec ⊢
        cases tFull <;> cases tSub <;> exact hrec
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hcomm
        have hrec := loadUniform64Sub4_eq m hm cp q (Nat.add hi 1) (Nat.succ loaded)
          (btSet 58 lines hi (buildLine64Direct cp bs)) rest
        rw [hcomm] at hrec
        generalize btSet 58 lines hi (buildLine64Direct cp bs) = tFull at hrec ⊢
        cases tFull <;> exact hrec

/-- Mod-16 filtered counterpart of `flushAndSetCells`. -/
def flushAndSetCellsSub4 (m : Nat) (sub : BinTree Line64) (curHi : Nat) (curLine : Line64)
    (addr : Nat) : List Cell → BinTree Line64
  | [] =>
    if Nat.beq (Nat.mod curHi 16) m then btSet54Line sub (Nat.div curHi 16) curLine else sub
  | (p, b) :: cs =>
    if Nat.blt addr (2 ^ 64) then
      let hi := addr / 64
      let lo := addr % 64
      if hi == curHi then
        if Nat.beq (Nat.mod curHi 16) m then
          flushAndSetCellsSub4 m sub curHi (btSet6Cell curLine lo p b) (addr + 1) cs
        else
          flushAndSetCellsSub4 m sub curHi curLine (addr + 1) cs
      else
        let sub' :=
          if Nat.beq (Nat.mod curHi 16) m then btSet54Line sub (Nat.div curHi 16) curLine
          else sub
        let nextLine :=
          if Nat.beq (Nat.mod hi 16) m then
            btSet6Cell ((btGet 54 sub' (Nat.div hi 16)).getD .empty) lo p b
          else
            .empty
        match sub' with
        | .empty => flushAndSetCellsSub4 m .empty hi nextLine (addr + 1) cs
        | .twig j u => flushAndSetCellsSub4 m (.twig j u) hi nextLine (addr + 1) cs
        | .branch x y => flushAndSetCellsSub4 m (.branch x y) hi nextLine (addr + 1) cs
    else
      if Nat.beq (Nat.mod curHi 16) m then btSet54Line sub (Nat.div curHi 16) curLine else sub

theorem btSub4_flushAndSetCells (m : Nat) (hm : m < 16)
    (lines : BinTree Line64) (curHi : Nat) (curLine curLineSub : Line64)
    (hline : Nat.beq (Nat.mod curHi 16) m = true → curLineSub = curLine)
    (addr : Nat) (cs : List Cell) :
    btSub4 m (flushAndSetCells lines curHi curLine addr cs) =
      flushAndSetCellsSub4 m (btSub4 m lines) curHi curLineSub addr cs := by
  induction cs generalizing lines curHi curLine curLineSub addr with
  | nil =>
    simp only [flushAndSetCells, flushAndSetCellsSub4, btSet58Line_eq, btSet54Line_eq,
      btSub4_btSet_add4 m hm 54 lines curHi curLine]
    cases hcur : Nat.beq (Nat.mod curHi 16) m with
    | true => simp [hline hcur]
    | false => simp
  | cons c cs ih =>
    rcases c with ⟨p, b⟩
    simp only [flushAndSetCells, flushAndSetCellsSub4]
    cases hblt : Nat.blt addr (2 ^ 64) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, btSet58Line_eq, btSet54Line_eq,
        btSub4_btSet_add4 m hm 54 lines curHi curLine]
      cases hcur : Nat.beq (Nat.mod curHi 16) m with
      | true => simp [hline hcur]
      | false => simp
    | true =>
      simp only [↓reduceIte]
      cases heq : (addr / 64 == curHi) with
      | true =>
        simp only [↓reduceIte]
        cases hcur : Nat.beq (Nat.mod curHi 16) m with
        | true =>
          simp only [↓reduceIte]
          exact ih lines curHi (btSet6Cell curLine (addr % 64) p b)
            (btSet6Cell curLineSub (addr % 64) p b) (fun _ => by rw [hline hcur]) (addr + 1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih lines curHi (btSet6Cell curLine (addr % 64) p b) curLineSub
            (fun hc => by rw [hcur] at hc; cases hc) (addr + 1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, btSet58Line_eq, btSet54Line_eq]
        have hsub' : btSub4 m (btSet 58 lines curHi curLine) =
            (if Nat.beq (Nat.mod curHi 16) m then btSet 54 (btSub4 m lines) (Nat.div curHi 16) curLineSub
             else btSub4 m lines) := by
          rw [btSub4_btSet_add4 m hm 54 lines curHi curLine]
          cases hcur : Nat.beq (Nat.mod curHi 16) m with
          | true => simp [hline hcur]
          | false => simp
        have hstep :
            btSub4 m (flushAndSetCells (btSet 58 lines curHi curLine) (addr / 64)
              (btSet6Cell ((btGet 58 (btSet 58 lines curHi curLine) (addr / 64)).getD .empty) (addr % 64) p b)
              (addr + 1) cs) =
            flushAndSetCellsSub4 m (btSub4 m (btSet 58 lines curHi curLine)) (addr / 64)
              (if Nat.beq (Nat.mod (addr / 64) 16) m then
                 btSet6Cell ((btGet 54 (btSub4 m (btSet 58 lines curHi curLine)) (Nat.div (addr / 64) 16)).getD .empty)
                   (addr % 64) p b
               else .empty)
              (addr + 1) cs := by
          refine ih (btSet 58 lines curHi curLine) (addr / 64) _ _ ?_ (addr + 1)
          intro hhi
          simp only [hhi, ↓reduceIte]
          have hmod : Nat.mod (addr / 64) 16 = m := Nat.beq_eq.mp hhi
          rw [btGet_add4_eq_btSub4 54 (btSet 58 lines curHi curLine) (addr / 64), hmod]
        rw [hsub'] at hstep
        generalize h1 : btSet 58 lines curHi curLine = tFull at hstep ⊢
        generalize h2 :
          (if Nat.beq (Nat.mod curHi 16) m then btSet 54 (btSub4 m lines) (Nat.div curHi 16) curLineSub
           else btSub4 m lines) = tSub at hstep ⊢
        cases tFull <;> cases tSub <;> exact hstep

/-- Mod-16 filtered counterpart of `setCellsAt`. -/
def setCellsAtSub4 (m : Nat) (sub : BinTree Line64) (addr : Nat) (cs : List Cell) : BinTree Line64 :=
  match cs with
  | [] => sub
  | (p, b) :: rest =>
    if Nat.blt addr (2 ^ 64) then
      let hi := addr / 64
      let curLine :=
        if Nat.beq (Nat.mod hi 16) m then
          btSet6Cell ((btGet 54 sub (Nat.div hi 16)).getD .empty) (addr % 64) p b
        else
          .empty
      flushAndSetCellsSub4 m sub hi curLine (addr + 1) rest
    else
      sub

theorem btSub4_setCellsAt (m : Nat) (hm : m < 16) (lines : BinTree Line64)
    (addr : Nat) (cs : List Cell) :
    btSub4 m (setCellsAt lines addr cs) = setCellsAtSub4 m (btSub4 m lines) addr cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    rcases c with ⟨p, b⟩
    simp only [setCellsAt, setCellsAtSub4]
    cases Nat.blt addr (2 ^ 64) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      refine btSub4_flushAndSetCells m hm lines (addr / 64) _ _ ?_ (addr + 1) rest
      intro hhi
      simp only [hhi, ↓reduceIte]
      have hmod : Nat.mod (addr / 64) 16 = m := Nat.beq_eq.mp hhi
      rw [btGet_add4_eq_btSub4 54 lines (addr / 64), hmod]

/-- Mod-16 filtered counterpart of `loadRegionFast`. -/
def loadRegionFastSub4 (m : Nat) (sub : BinTree Line64) (start nonAnonLen : Nat) (perm : Perm)
    (bytes : List (BitVec 8)) : BinTree Line64 :=
  let q := Nat.div nonAnonLen 64
  if Nat.beq (Nat.mod start 64) 0 && Nat.ble (start + q * 64) (2 ^ 64) then
    let cp : Option (Perm × LinuxVmMeta) := some (perm, { lazyFree := false, anon := false })
    match loadUniform64Sub4 m cp q (Nat.div start 64) 0 sub bytes with
    | ⟨sub1, loaded, rest⟩ =>
      setCellsAtSub4 m sub1 (start + loaded * 64)
        (regionToCells perm nonAnonLen (loaded * 64) rest)
  else
    setCellsAtSub4 m sub start (regionToCells perm nonAnonLen 0 bytes)

theorem btSub4_loadRegionFast (m : Nat) (hm : m < 16) (lines : BinTree Line64)
    (start nonAnonLen : Nat) (perm : Perm) (bytes : List (BitVec 8)) :
    btSub4 m (loadRegionFast lines start nonAnonLen perm bytes) =
      loadRegionFastSub4 m (btSub4 m lines) start nonAnonLen perm bytes := by
  unfold loadRegionFast loadRegionFastSub4
  dsimp only
  split
  · have hEq := loadUniform64Sub4_eq m hm
      (some (perm, { lazyFree := false, anon := false }))
      (Nat.div nonAnonLen 64) (Nat.div start 64) 0 lines bytes
    rw [hEq]
    cases loadUniform64 (some (perm, { lazyFree := false, anon := false }))
        (Nat.div nonAnonLen 64) (Nat.div start 64) 0 lines bytes with
    | mk lines1 loaded1 rest1 =>
      exact btSub4_setCellsAt m hm lines1 (start + loaded1 * 64) _
  · exact btSub4_setCellsAt m hm lines start _

/-- Mod-16 filtered counterpart of `loadRegionsLines`. -/
def loadRegionsLinesSub4 (m : Nat) : List Snapshot.Region → BinTree Line64
  | [] => .empty
  | r :: rs =>
    match loadRegionsLinesSub4 m rs with
    | .empty => loadRegionFastSub4 m .empty r.start.toNat r.nonAnonLen r.perm r.bytes
    | .twig j u => loadRegionFastSub4 m (.twig j u) r.start.toNat r.nonAnonLen r.perm r.bytes
    | .branch x y => loadRegionFastSub4 m (.branch x y) r.start.toNat r.nonAnonLen r.perm r.bytes

theorem btSub4_loadRegionsLines (m : Nat) (hm : m < 16) (regions : List Snapshot.Region) :
    btSub4 m (loadRegionsLines regions) = loadRegionsLinesSub4 m regions := by
  induction regions with
  | nil => exact btSub4_empty m
  | cons r rs ih =>
    simp only [loadRegionsLines, loadRegionsLinesSub4]
    have hstep := btSub4_loadRegionFast m hm (loadRegionsLines rs) r.start.toNat r.nonAnonLen r.perm r.bytes
    rw [ih] at hstep
    generalize loadRegionsLines rs = tFull at hstep ⊢
    generalize loadRegionsLinesSub4 m rs = tSub at hstep ⊢
    cases tFull <;> cases tSub <;> exact hstep

/-! ## 4. Direct-ELF Assembly Theorem (`elfFullValidElf_of_sub4`) -/

/-- Direct-ELF mod-16 filtered `baseLines` extractor (`hi % 16 = m`). -/
def extractElfBaseLinesElfSub4 (m : Nat) (_addrs : CliElfAddrs) (elf : ElfImage) : BinTree Line64 :=
  loadRegionsLinesSub4 m elf.segments

theorem btSub4_extractElfBaseLinesElf (m : Nat) (hm : m < 16) (addrs : CliElfAddrs) (elf : ElfImage) :
    btSub4 m (extractElfBaseLinesElf addrs elf) = extractElfBaseLinesElfSub4 m addrs elf :=
  btSub4_loadRegionsLines m hm elf.segments

/-- Assemble `ElfFullValidElf addrs elf fs` from `extractElfScalarsAndOkElf`, `extractImageHooksElf`,
and the 16 independent non-empty `extractElfBaseLinesElfSub4 m` slices without ever building the
full 16-way `BinTree` in a single kernel reduction. -/
theorem elfFullValidElf_of_sub4
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BinTree Line64}
    (hsc : extractElfScalarsAndOkElf addrs elf = some (
      fs.entry, fs.phdrVaddr, fs.phnum, fs.brkStart))
    (hhk : extractImageHooksElf addrs = fs.hooks)
    (h0  : extractElfBaseLinesElfSub4 0  addrs elf = b0)
    (h1  : extractElfBaseLinesElfSub4 1  addrs elf = b1)
    (h2  : extractElfBaseLinesElfSub4 2  addrs elf = b2)
    (h3  : extractElfBaseLinesElfSub4 3  addrs elf = b3)
    (h4  : extractElfBaseLinesElfSub4 4  addrs elf = b4)
    (h5  : extractElfBaseLinesElfSub4 5  addrs elf = b5)
    (h6  : extractElfBaseLinesElfSub4 6  addrs elf = b6)
    (h7  : extractElfBaseLinesElfSub4 7  addrs elf = b7)
    (h8  : extractElfBaseLinesElfSub4 8  addrs elf = b8)
    (h9  : extractElfBaseLinesElfSub4 9  addrs elf = b9)
    (h10 : extractElfBaseLinesElfSub4 10 addrs elf = b10)
    (h11 : extractElfBaseLinesElfSub4 11 addrs elf = b11)
    (h12 : extractElfBaseLinesElfSub4 12 addrs elf = b12)
    (h13 : extractElfBaseLinesElfSub4 13 addrs elf = b13)
    (h14 : extractElfBaseLinesElfSub4 14 addrs elf = b14)
    (h15 : extractElfBaseLinesElfSub4 15 addrs elf = b15)
    (hbl : mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 = fs.baseLines := by rfl)
    (n0  : btNonEmpty b0  = true := by rfl) (n1  : btNonEmpty b1  = true := by rfl)
    (n2  : btNonEmpty b2  = true := by rfl) (n3  : btNonEmpty b3  = true := by rfl)
    (n4  : btNonEmpty b4  = true := by rfl) (n5  : btNonEmpty b5  = true := by rfl)
    (n6  : btNonEmpty b6  = true := by rfl) (n7  : btNonEmpty b7  = true := by rfl)
    (n8  : btNonEmpty b8  = true := by rfl) (n9  : btNonEmpty b9  = true := by rfl)
    (n10 : btNonEmpty b10 = true := by rfl) (n11 : btNonEmpty b11 = true := by rfl)
    (n12 : btNonEmpty b12 = true := by rfl) (n13 : btNonEmpty b13 = true := by rfl)
    (n14 : btNonEmpty b14 = true := by rfl) (n15 : btNonEmpty b15 = true := by rfl)
    (haddrs : addrsOfFullPlaced fs = {} := by rfl) :
    ElfFullValidElf addrs elf fs := by
  obtain ⟨hd4, htree⟩ := eq_mkDepth4_of_btSub4
    ((btSub4_extractElfBaseLinesElf 0  (by omega) addrs elf).trans h0)
    ((btSub4_extractElfBaseLinesElf 1  (by omega) addrs elf).trans h1)
    ((btSub4_extractElfBaseLinesElf 2  (by omega) addrs elf).trans h2)
    ((btSub4_extractElfBaseLinesElf 3  (by omega) addrs elf).trans h3)
    ((btSub4_extractElfBaseLinesElf 4  (by omega) addrs elf).trans h4)
    ((btSub4_extractElfBaseLinesElf 5  (by omega) addrs elf).trans h5)
    ((btSub4_extractElfBaseLinesElf 6  (by omega) addrs elf).trans h6)
    ((btSub4_extractElfBaseLinesElf 7  (by omega) addrs elf).trans h7)
    ((btSub4_extractElfBaseLinesElf 8  (by omega) addrs elf).trans h8)
    ((btSub4_extractElfBaseLinesElf 9  (by omega) addrs elf).trans h9)
    ((btSub4_extractElfBaseLinesElf 10 (by omega) addrs elf).trans h10)
    ((btSub4_extractElfBaseLinesElf 11 (by omega) addrs elf).trans h11)
    ((btSub4_extractElfBaseLinesElf 12 (by omega) addrs elf).trans h12)
    ((btSub4_extractElfBaseLinesElf 13 (by omega) addrs elf).trans h13)
    ((btSub4_extractElfBaseLinesElf 14 (by omega) addrs elf).trans h14)
    ((btSub4_extractElfBaseLinesElf 15 (by omega) addrs elf).trans h15)
    n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
  have hbl_eq : extractElfBaseLinesElf addrs elf = fs.baseLines := htree.trans hbl
  exact elfFullValidElf_of_parts hsc haddrs hhk (hbl_eq ▸ hd4) hbl_eq

end Symbolic.BugInjection.Proofs.CliExec.ElfBaseSub4
