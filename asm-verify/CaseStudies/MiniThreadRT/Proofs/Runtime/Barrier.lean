/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Object.ElfSlice

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.Decode
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Reusable Generation Barrier (`CaseStudies.MiniThreadRT.Proofs.Runtime.Barrier`)

Placement-generic, `{Extra}`-polymorphic higher-order Iris-ARM64 (`MtWpUnified`,
`wpStop Program.pureMem`) specifications for the `MiniThreadRT` reusable `N`-thread generation
barrier (`mt_barrier_init`, `mt_barrier_wait`) using ONLY built-in `MtGF` Slot-7 `ExclAuth Nat`
ghost cells (requiring zero extra user `GFunctor` cameras).

- **Ghost Protocol**:
  - `γ.genG`: `ExclAuth Nat` tracking the exact current completed round `curGen : Nat`.
    `ownAuthNat γ.genG curGen` lives in `N_gen`; `ownFragNat γ.genG g` lives in `R_mu` (protected
    by the mutex at `b + 12`), so only the mutex holder can increment `generation`.
  - `γ.threadG i`: per-thread `ExclAuth Nat` encoding thread `i`'s phase:
    - `2 * r`: ready to enter round `r` (caller holds `BarrierTok γ r i := ownFragNat (γ.threadG i) (2 * r)`).
    - `2 * r + 1`: arrived in round `r` and waiting for `Q r i` (waiter holds `ownFragNat (γ.threadG i) (2 * r + 1)`).
  - `γ.arrG i`: per-thread `ExclAuth Nat` (`0` or `1`) coupling `R_mu`'s arrival bitset `arr`
    with `N_gen`'s per-thread state `decide (st i = 2 * curGen + 1)`.
  - Because thread `i` cannot enter round `r + 1` until it wakes and claims `Q r i`, `curGen`
    can advance at most once from `r` to `r + 1` while thread `i` is waiting; hence
    `BitVec.ofNat 32 curGen ≠ BitVec.ofNat 32 r` holds for ALL `r : Nat` without overflow guards.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime.Barrier

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 0. Private BI, Subset-Sep, and Slot-7 `ExclAuth Nat` Vector Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, Iris.BI.Entails (BIBase.sep (Φ x) P) Q) :
    Iris.BI.Entails (BIBase.sep (BIBase.exists Φ) P) Q :=
  BI.sep_exists_right.mp.trans (BI.exists_elim h)

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem bupd_fupd_bi {Extra : Nat → Iris.GFunctor} {E : CoPset} {P : MtIPropFor Extra} :
    iprop(|==> P) ⊢ iprop(|={E}=> P) :=
  bupd_fupd

private theorem fupd_mask_mono_bi {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset}
    {P : MtIPropFor Extra} (hsub : E1 ⊆ E2) :
    iprop(|={E1}=> P) ⊢ iprop(|={E2}=> P) :=
  Iris.fupd_mask_mono hsub

private theorem coPset_sub_top (E : CoPset) : E ⊆ (⊤ : CoPset) :=
  fun _ _ => CoPset.mem_full

private theorem pure_observe_sep {Extra : Nat → Iris.GFunctor} {φ : Prop} {P : MtIPropFor Extra}
    (h : P ⊢ (⌜φ⌝ : MtIPropFor Extra)) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (and_intro (h.trans (Persistent.persistent (P := iprop(⌜φ⌝)))) .rfl).trans
    persistently_and_l

private theorem pure_observe {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : P ⊢ (⌜φ⌝ : MtIPropFor Extra)) :
    iprop(P ∗ (∀ _ : φ, P -∗ Q)) ⊢ Q := by
  refine (sep_mono (pure_observe_sep h) .rfl).trans ?_
  mt_start as ⟨⟨%hφ, hP⟩, hK⟩
  mt_specialize hK with %hφ hP
  mt_exact hK

private theorem wand_pure_elim {Extra : Nat → Iris.GFunctor} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ) : iprop(⌜φ⌝ -∗ Q) ⊢ Q :=
  (emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)).trans (sep_comm.mp.trans (wand_elim .rfl))

/-- Exposed cardinality of a boolean mask `S : Fin n → Bool`. -/
@[expose] public def cardBool : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => (if S 0 then 1 else 0) + cardBool n (fun i => S i.succ)

/-- Exposed masked separating conjunction over `Fin n`. -/
@[expose] public def bigSepMask {Extra : Nat → Iris.GFunctor} :
    (n : Nat) → (Fin n → Bool) → (Fin n → MtIPropFor Extra) → MtIPropFor Extra
  | 0, _, _ => iprop(emp)
  | n + 1, S, P => iprop((if S 0 then P 0 else emp) ∗ bigSepMask n (fun i => S i.succ) (fun i => P i.succ))

private theorem cardBool_false (n : Nat) : cardBool n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [cardBool] using ih

private theorem cardBool_le (n : Nat) (S : Fin n → Bool) : cardBool n S ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (fun i => S i.succ)
    simp only [cardBool]
    cases S 0 <;> simp <;> omega

private theorem cardBool_eq_iff_all_true (n : Nat) (S : Fin n → Bool) :
    cardBool n S = n ↔ ∀ i : Fin n, S i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h i
      have hle := cardBool_le n (fun j => S j.succ)
      simp only [cardBool] at h
      cases h0 : S 0 with
      | false => rw [h0] at h; simp at h; omega
      | true =>
        rw [h0] at h; simp at h
        have htail : ∀ j : Fin n, S j.succ = true := (ih _).mp (by omega)
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact htail j
    · intro hall
      simp only [cardBool, hall 0, ↓reduceIte]
      have htail := (ih (fun j => S j.succ)).mpr (fun j => hall j.succ)
      omega

private theorem cardBool_set_true (n : Nat) (S : Fin n → Bool) (i : Fin n) (hfalse : S i = false) :
    cardBool n (fun j => if j = i then true else S j) = cardBool n S + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [cardBool, ↓reduceIte, hfalse, Bool.false_eq_true]
      have hsub : (fun j : Fin n => if j.succ = 0 then true else S j.succ) =
          (fun j : Fin n => S j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      rw [hsub]; omega
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [cardBool, hne, ↓reduceIte]
      have hsub : (fun j : Fin n => if j.succ = i'.succ then true else S j.succ) =
          (fun j : Fin n => if j = i' then true else S j.succ) := by
        funext j; simp [Fin.succ_inj]
      rw [hsub, ih (fun j => S j.succ) i' hfalse]; omega

private theorem cardBool_insert_eq_iff {n : Nat} {S : Fin n → Bool} {i : Fin n}
    (hfalse : S i = false) :
    cardBool n S + 1 = n ↔ ∀ j : Fin n, j ≠ i → S j = true := by
  have hset := cardBool_set_true n S i hfalse
  rw [← hset, cardBool_eq_iff_all_true]
  constructor
  · intro hall j hne
    have hj := hall j
    simpa [hne] using hj
  · intro hall j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, hall j hji]

private theorem bigSepMask_congr_mask {Extra : Nat → Iris.GFunctor} {n : Nat}
    {S1 S2 : Fin n → Bool} (P : Fin n → MtIPropFor Extra) (h : ∀ j, S1 j = S2 j) :
    bigSepMask n S1 P = bigSepMask n S2 P := by
  rw [funext h]

private theorem bigSepMask_congr_pred {Extra : Nat → Iris.GFunctor} {n : Nat}
    {S : Fin n → Bool} {P1 P2 : Fin n → MtIPropFor Extra}
    (h : ∀ j, S j = true → P1 j = P2 j) :
    bigSepMask n S P1 = bigSepMask n S P2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bigSepMask]
    rw [ih (fun j hj => h j.succ hj)]
    cases h0 : S 0 with
    | false => rfl
    | true => rw [h 0 h0]

private theorem bigSepMask_false {Extra : Nat → Iris.GFunctor} (n : Nat)
    (P : Fin n → MtIPropFor Extra) :
    bigSepMask n (fun _ => false) P ⊣⊢ (iprop(emp) : MtIPropFor Extra) := by
  induction n with
  | zero => exact ⟨.rfl, .rfl⟩
  | succ n ih =>
    simp only [bigSepMask, Bool.false_eq_true, ↓reduceIte]
    exact emp_sep.trans (ih (fun j => P j.succ))

private theorem bigSepMask_true {Extra : Nat → Iris.GFunctor} (n : Nat)
    (P : Fin n → MtIPropFor Extra) :
    bigSepMask n (fun _ => true) P ⊣⊢ bigSepFin n P := by
  induction n with
  | zero => simp only [bigSepMask, bigSepFin_zero]; exact ⟨.rfl, .rfl⟩
  | succ n ih =>
    simp only [bigSepMask, ↓reduceIte, bigSepFin_succ]
    exact sep_congr .rfl (ih (fun j => P j.succ))

private theorem bigSepMask_insert {Extra : Nat → Iris.GFunctor} {n : Nat} {S : Fin n → Bool}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) (hfalse : S i = false) :
    iprop(P i ∗ bigSepMask n S P) ⊣⊢ bigSepMask n (fun j => if j = i then true else S j) P := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [bigSepMask, ↓reduceIte, hfalse, Bool.false_eq_true]
      have hsub : (fun j : Fin n => if j.succ = 0 then true else S j.succ) =
          (fun j : Fin n => S j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      rw [hsub]
      exact ⟨sep_mono .rfl emp_sep.mp, sep_mono .rfl emp_sep.mpr⟩
    | succ i' =>
      have hne : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [bigSepMask, hne, ↓reduceIte]
      have hsub : (fun j : Fin n => if j.succ = i'.succ then true else S j.succ) =
          (fun j : Fin n => if j = i' then true else S j.succ) := by
        funext j; simp [Fin.succ_inj]
      rw [hsub]
      have hih := ih (S := fun j => S j.succ) (fun j => P j.succ) i' hfalse
      exact ⟨(entails_of_eq (by ac_rfl)).trans (sep_mono .rfl hih.mp),
             (sep_mono .rfl hih.mpr).trans (entails_of_eq (by ac_rfl))⟩

private theorem bigSepMask_remove {Extra : Nat → Iris.GFunctor} {n : Nat} {S : Fin n → Bool}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) (htrue : S i = true) :
    bigSepMask n S P ⊣⊢ iprop(P i ∗ bigSepMask n (fun j => if j = i then false else S j) P) := by
  let S' : Fin n → Bool := fun j => if j = i then false else S j
  have hback : ∀ j, (if j = i then true else S' j) = S j := by
    intro j; by_cases hji : j = i
    · subst hji; simp [htrue]
    · simp [S', hji]
  have hins := bigSepMask_insert (S := S') P i (by simp [S'])
  rw [bigSepMask_congr_mask P hback] at hins
  exact hins.symm

private theorem bigSepFin_extract_mask {Extra : Nat → Iris.GFunctor} {n : Nat}
    (P : Fin n → MtIPropFor Extra) (i : Fin n) :
    bigSepFin n P ⊣⊢ iprop(P i ∗ bigSepMask n (fun j => decide (j ≠ i)) P) := by
  have h2 := bigSepMask_remove (S := fun _ => true) P i rfl
  have h3 : bigSepMask n (fun j : Fin n => if j = i then false else true) P =
      bigSepMask n (fun j => decide (j ≠ i)) P :=
    bigSepMask_congr_mask P fun j => by by_cases hji : j = i <;> simp [hji]
  rw [h3] at h2
  exact (bigSepMask_true n P).symm.trans h2

private theorem allocAuthNatVec {Extra : Nat → Iris.GFunctor} (n : Nat) (v0 : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ f : Nat → GName,
            bigSepFin n (fun j => ownAuthNat (f j.val) v0) ∗
            bigSepFin n (fun j => ownFragNat (f j.val) v0)) := by
  induction n with
  | zero =>
    mt_start
    mt_modintro
    mt_exists (fun _ => 0)
    simp only [bigSepFin_zero]
    mt_splitl []; · mt_frame
    · mt_frame
  | succ n ih =>
    mt_start
    mt_apply (entails_cut (ownAuthNat_alloc (Extra := Extra) v0))
    mt_splitl []; · mt_frame
    · mt_intro hM0; mt_mod hM0 as hR0; mt_cases hR0 as ⟨%g0, ⟨hA0, hF0⟩⟩
      mt_apply (entails_cut ih)
      mt_splitl []; · mt_frame
      · mt_intro hMR; mt_mod hMR as hRR; mt_cases hRR as ⟨%fRest, ⟨hAR, hFR⟩⟩
        mt_modintro
        mt_exists (fun k => match k with | 0 => g0 | k' + 1 => fRest k')
        simp only [bigSepFin_succ, Fin.val_zero, Fin.val_succ]
        mt_frame

private theorem authNatVec_agree {Extra : Nat → Iris.GFunctor} {n : Nat}
    (f : Nat → GName) (a b : Fin n → Nat) :
    iprop(bigSepFin (Extra := Extra) n (fun j => ownAuthNat (f j.val) (a j)) ∗
          bigSepFin n (fun j => ownFragNat (f j.val) (b j))) ⊢
      iprop(⌜∀ j : Fin n, a j = b j⌝ ∗
            bigSepFin n (fun j => ownAuthNat (f j.val) (a j)) ∗
            bigSepFin n (fun j => ownFragNat (f j.val) (b j))) := by
  induction n generalizing f with
  | zero =>
    mt_start as ⟨hA, hF⟩
    mt_splitl []; · mt_pure; intro j; exact Fin.elim0 j
    · mt_frame
  | succ n ih =>
    simp only [bigSepFin_succ, Fin.val_zero, Fin.val_succ]
    mt_start as ⟨⟨hA0, hAR⟩, ⟨hF0, hFR⟩⟩
    mt_apply (pure_observe (ownAuthNat_frag_agree (f 0) (a 0) (b 0)))
    mt_splitl [hA0, hF0]; · mt_frame
    · mt_intro %h0 hPair; mt_cases hPair as ⟨hA0, hF0⟩
      mt_apply (entails_cut (ih (fun k => f (k + 1)) (fun j => a j.succ) (fun j => b j.succ)))
      mt_splitl [hAR, hFR]; · mt_frame
      · mt_intro hRes; mt_cases hRes as ⟨%hRest, ⟨hAR, hFR⟩⟩
        mt_splitl []
        · mt_pure
          intro j
          cases j using Fin.cases with
          | zero => exact h0
          | succ j' => exact hRest j'
        · mt_frame

private theorem authNatVec_update_all {Extra : Nat → Iris.GFunctor} {n : Nat}
    (f : Nat → GName) (a b c : Fin n → Nat) :
    iprop(bigSepFin (Extra := Extra) n (fun j => ownAuthNat (f j.val) (a j)) ∗
          bigSepFin n (fun j => ownFragNat (f j.val) (b j))) ⊢
      |==> iprop(bigSepFin n (fun j => ownAuthNat (f j.val) (c j)) ∗
                 bigSepFin n (fun j => ownFragNat (f j.val) (c j))) := by
  induction n generalizing f with
  | zero =>
    simp only [bigSepFin_zero]; mt_start as ⟨_, _⟩; mt_modintro
    mt_splitl []; · mt_frame
    · mt_frame
  | succ n ih =>
    simp only [bigSepFin_succ, Fin.val_zero, Fin.val_succ]
    mt_start as ⟨⟨hA0, hAR⟩, ⟨hF0, hFR⟩⟩
    mt_apply (entails_cut (ownAuthNat_frag_update (f 0) (a 0) (b 0) (c 0)))
    mt_splitl [hA0, hF0]; · mt_frame
    · mt_intro hM0; mt_mod hM0 as hP0; mt_cases hP0 as ⟨hA0', hF0'⟩
      mt_apply (entails_cut (ih (fun k => f (k + 1)) (fun j => a j.succ) (fun j => b j.succ) (fun j => c j.succ)))
      mt_splitl [hAR, hFR]; · mt_frame
      · mt_intro hMR; mt_mod hMR as hPR; mt_cases hPR as ⟨hAR', hFR'⟩
        mt_modintro; mt_frame

private theorem authNatVec_focus_agree {Extra : Nat → Iris.GFunctor} {n : Nat}
    (f : Nat → GName) (a : Fin n → Nat) (i : Fin n) (b : Nat) :
    iprop(bigSepFin (Extra := Extra) n (fun j => ownAuthNat (f j.val) (a j)) ∗
          ownFragNat (f i.val) b) ⊢
      iprop(⌜a i = b⌝ ∗
            bigSepFin n (fun j => ownAuthNat (f j.val) (a j)) ∗
            ownFragNat (f i.val) b) := by
  have hext := bigSepFin_extract_mask (Extra := Extra) (fun j : Fin n => ownAuthNat (f j.val) (a j)) i
  mt_start as ⟨hAll, hF⟩
  mt_apply (entails_cut hext.mp)
  mt_splitl [hAll]; · mt_exact hAll
  · mt_intro hSp; mt_cases hSp as ⟨hAi, hRest⟩
    mt_apply (pure_observe (ownAuthNat_frag_agree (f i.val) (a i) b))
    mt_splitl [hAi, hF]; · mt_frame
    · mt_intro %heq hPair; mt_cases hPair as ⟨hAi, hF⟩
      mt_splitl []; · mt_pure; exact heq
      · mt_splitl [hAi, hRest]
        · mt_apply hext.mpr; mt_frame
        · mt_exact hF

private theorem authNatVec_update_one {Extra : Nat → Iris.GFunctor} {n : Nat}
    (f : Nat → GName) (a : Fin n → Nat) (i : Fin n) (b c : Nat) :
    iprop(bigSepFin (Extra := Extra) n (fun j => ownAuthNat (f j.val) (a j)) ∗
          ownFragNat (f i.val) b) ⊢
      |==> iprop(⌜a i = b⌝ ∗
                 bigSepFin n (fun j => ownAuthNat (f j.val) (if j = i then c else a j)) ∗
                 ownFragNat (f i.val) c) := by
  have hext1 := bigSepFin_extract_mask (Extra := Extra) (fun j : Fin n => ownAuthNat (f j.val) (a j)) i
  have hext2 := bigSepFin_extract_mask (Extra := Extra)
    (fun j : Fin n => ownAuthNat (f j.val) (if j = i then c else a j)) i
  have hsub_eq :
      bigSepMask (Extra := Extra) n (fun j => decide (j ≠ i)) (fun j => ownAuthNat (f j.val) (a j)) =
      bigSepMask n (fun j => decide (j ≠ i)) (fun j => ownAuthNat (f j.val) (if j = i then c else a j)) :=
    bigSepMask_congr_pred fun j hj => by
      have hne : j ≠ i := of_decide_eq_true hj
      simp [hne]
  mt_start as ⟨hAll, hF⟩
  mt_apply (entails_cut hext1.mp)
  mt_splitl [hAll]; · mt_exact hAll
  · mt_intro hSp; mt_cases hSp as ⟨hAi, hRest⟩
    mt_apply (pure_observe (ownAuthNat_frag_agree (f i.val) (a i) b))
    mt_splitl [hAi, hF]; · mt_frame
    · mt_intro %heq hPair; mt_cases hPair as ⟨hAi, hF⟩
      mt_apply (entails_cut (ownAuthNat_frag_update (f i.val) (a i) b c))
      mt_splitl [hAi, hF]; · mt_frame
      · mt_intro hM; mt_mod hM as hP; mt_cases hP as ⟨hAi', hF'⟩
        mt_modintro
        mt_splitl []; · mt_pure; exact heq
        · mt_splitl [hAi', hRest]
          · mt_apply hext2.mpr
            rw [← hsub_eq]
            simp only [↓reduceIte]
            mt_frame
          · mt_exact hF'

private theorem authNatVec_update_pair {Extra : Nat → Iris.GFunctor} {n : Nat}
    (f : Nat → GName) (a b : Fin n → Nat) (i : Fin n) (c : Nat) :
    iprop(bigSepFin (Extra := Extra) n (fun j => ownAuthNat (f j.val) (a j)) ∗
          bigSepFin n (fun j => ownFragNat (f j.val) (b j))) ⊢
      |==> iprop(bigSepFin n (fun j => ownAuthNat (f j.val) (if j = i then c else a j)) ∗
                 bigSepFin n (fun j => ownFragNat (f j.val) (if j = i then c else b j))) := by
  have hextA1 := bigSepFin_extract_mask (Extra := Extra) (fun j : Fin n => ownAuthNat (f j.val) (a j)) i
  have hextA2 := bigSepFin_extract_mask (Extra := Extra)
    (fun j : Fin n => ownAuthNat (f j.val) (if j = i then c else a j)) i
  have hextF1 := bigSepFin_extract_mask (Extra := Extra) (fun j : Fin n => ownFragNat (f j.val) (b j)) i
  have hextF2 := bigSepFin_extract_mask (Extra := Extra)
    (fun j : Fin n => ownFragNat (f j.val) (if j = i then c else b j)) i
  have hsubA :
      bigSepMask (Extra := Extra) n (fun j => decide (j ≠ i)) (fun j => ownAuthNat (f j.val) (a j)) =
      bigSepMask n (fun j => decide (j ≠ i)) (fun j => ownAuthNat (f j.val) (if j = i then c else a j)) :=
    bigSepMask_congr_pred fun j hj => by simp [of_decide_eq_true hj]
  have hsubF :
      bigSepMask (Extra := Extra) n (fun j => decide (j ≠ i)) (fun j => ownFragNat (f j.val) (b j)) =
      bigSepMask n (fun j => decide (j ≠ i)) (fun j => ownFragNat (f j.val) (if j = i then c else b j)) :=
    bigSepMask_congr_pred fun j hj => by simp [of_decide_eq_true hj]
  mt_start as ⟨hAllA, hAllF⟩
  mt_apply (entails_cut hextA1.mp); mt_splitl [hAllA]; · mt_exact hAllA
  · mt_intro hSA; mt_cases hSA as ⟨hAi, hRA⟩
    mt_apply (entails_cut hextF1.mp); mt_splitl [hAllF]; · mt_exact hAllF
    · mt_intro hSF; mt_cases hSF as ⟨hFi, hRF⟩
      mt_apply (entails_cut (ownAuthNat_frag_update (f i.val) (a i) (b i) c))
      mt_splitl [hAi, hFi]; · mt_frame
      · mt_intro hM; mt_mod hM as hP; mt_cases hP as ⟨hAi', hFi'⟩
        mt_modintro
        mt_splitl [hAi', hRA]
        · mt_apply hextA2.mpr; rw [← hsubA]; simp only [↓reduceIte]; mt_frame
        · mt_apply hextF2.mpr; rw [← hsubF]; simp only [↓reduceIte]; mt_frame

private theorem bv32_ofNat_succ_ne (r : Nat) :
    BitVec.ofNat 32 (r + 1) ≠ BitVec.ofNat 32 r := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hnat
  omega

private theorem bv32_arr_ne_of_lt {a N : Nat} (hN : N < 2 ^ 31) (hlt : a < N) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 N := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hnat
  have h1 : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : N % 2 ^ 32 = N := Nat.mod_eq_of_lt (by omega)
  omega

private theorem bv64_add_add (a x y z : BitVec 64) (h : x + y = z) :
    a + x + y = a + z := by
  rw [BitVec.add_assoc, h]

private theorem mod4_add_const {pc c : BitVec 64} (h : pc.toNat % 4 = 0) (hc : c.toNat % 4 = 0) :
    (pc + c).toNat % 4 = 0 := by
  have : (pc + c).toNat = (pc.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add pc c
  omega

/-! ## 1. Barrier Handle, Invariants, and `barrier_alloc` -/

/-- Ghost handle for a reusable `N`-thread generation barrier using built-in Slot-7 `ExclAuth Nat`. -/
@[ext] public structure BarrierHandle where
  genG : GName
  threadG : Nat → GName
  arrG : Nat → GName

/-- Initialized 16-byte `mt_barrier_t` struct (`count = n`, `arrived = 0`, `generation = 0`,
    `mu.state = 0`) produced by `mt_barrier_init`. -/
public def BarrierInit {Extra : Nat → Iris.GFunctor} (b : BitVec 64) (n : Nat) : MtIPropFor Extra :=
  iprop(ptsTo32 b (.own 1) (BitVec.ofNat 32 n) ∗
        ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
        ptsTo32 (b + 8#64) (.own 1) 0#32 ∗
        ptsTo32 (b + 12#64) (.own 1) 0#32)

/-- Per-thread round token authorizing thread `i` to enter round `r` of barrier `γ`. -/
public def BarrierTok {Extra : Nat → Iris.GFunctor} {N : Nat}
    (γ : BarrierHandle) (r : Nat) (i : Fin N) : MtIPropFor Extra :=
  ownFragNat (γ.threadG i.val) (2 * r)

/-- Waiting token held internally by thread `i` after depositing `P r i` in round `r` until
    observing `generation ≠ r` and claiming `Q r i`. -/
private def barrierWaitTok {Extra : Nat → Iris.GFunctor} {N : Nat}
    (γ : BarrierHandle) (r : Nat) (i : Fin N) : MtIPropFor Extra :=
  ownFragNat (γ.threadG i.val) (2 * r + 1)

/-- Pure coherence invariant on per-thread phases `st : Fin N → Nat` at generation `curGen`. -/
private def barrierPhaseWf (N curGen : Nat) (st : Fin N → Nat) : Prop :=
  ∀ j : Fin N, st j = 2 * curGen ∨ st j = 2 * curGen + 1 ∨ (curGen > 0 ∧ st j = 2 * curGen - 1)

/-- Mutex-protected resource for `b->mu` (`b + 12`): owns `b->count`, `b->arrived`, the
    generation fragment `ownFragNat γ.genG g`, the arrival-bitset fragments `γ.arrG`, and all
    pre-resources `P g j` already deposited in round `g`. -/
public def barrierMuRes {Extra : Nat → Iris.GFunctor}
    (b : BitVec 64) (γ : BarrierHandle) (N : Nat) (P : Nat → Fin N → MtIPropFor Extra) :
    MtIPropFor Extra :=
  iprop(ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
        ∃ (g : Nat) (arr : Fin N → Bool),
          ⌜cardBool N arr < N⌝ ∗
          ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
          ownFragNat γ.genG g ∗
          bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
          bigSepMask N arr (P g))

/-- Generation invariant body at `N_gen`: owns `b->generation`, the authoritative generation
    `ownAuthNat γ.genG curGen`, authoritative per-thread phases `γ.threadG`, authoritative
    arrival bits `γ.arrG`, and all unclaimed post-resources `Q (curGen - 1) j` of threads still
    waking from round `curGen - 1`. -/
public def barrierGenInv {Extra : Nat → Iris.GFunctor}
    (b : BitVec 64) (γ : BarrierHandle) (N : Nat) (Q : Nat → Fin N → MtIPropFor Extra) :
    MtIPropFor Extra :=
  iprop(∃ (curGen : Nat) (st : Fin N → Nat),
        ⌜barrierPhaseWf N curGen st⌝ ∗
        ptsTo32 (b + 8#64) (.own 1) (BitVec.ofNat 32 curGen) ∗
        ownAuthNat γ.genG curGen ∗
        bigSepFin N (fun j => ownAuthNat (γ.threadG j.val) (st j)) ∗
        bigSepFin N (fun j => ownAuthNat (γ.arrG j.val) (if st j = 2 * curGen + 1 then 1 else 0)) ∗
        (if curGen > 0 then
           bigSepMask N (fun j => decide (st j = 2 * curGen - 1)) (Q (curGen - 1))
         else iprop(emp)))

/-- Persistent reusable `N`-thread generation barrier predicate parameterized by an abstract
    mutex predicate `MutexPred`. -/
public def Barrier {Extra : Nat → Iris.GFunctor}
    (MutexPred : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra)
    (N_mu N_gen : AtomSep.MtIris.Namespace) (b : BitVec 64) (γ : BarrierHandle) (N : Nat)
    (P Q : Nat → Fin N → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜N_mu.mask ## N_gen.mask ∧
         b.toNat % 4 = 0 ∧
         (b + 8#64).toNat + 4 ≤ USER_VA_LIMIT ∧
         0 < N ∧ N < 2 ^ 31 ∧
         (∀ r : Nat, bigSepFin N (P r) ⊢ iprop(|={((⊤ \ N_mu.mask) \ N_gen.mask)}=> bigSepFin N (Q r)))⌝ ∗
        MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
        inv N_gen.mask (barrierGenInv b γ N Q))

public instance instPersistentBarrier {Extra : Nat → Iris.GFunctor}
    {MutexPred : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra}
    [hPersMu : ∀ N m R, Persistent (MutexPred N m R)]
    (N_mu N_gen : AtomSep.MtIris.Namespace) (b : BitVec 64) (γ : BarrierHandle) (N : Nat)
    (P Q : Nat → Fin N → MtIPropFor Extra) :
    Persistent (Barrier MutexPred N_mu N_gen b γ N P Q) := by
  unfold Barrier; infer_instance

/-- Allocate a reusable `N`-thread generation barrier from `BarrierInit b N`, returning the
    persistent `Barrier` predicate and all `N` initial round-0 thread tokens. -/
public theorem barrier_alloc {Extra : Nat → Iris.GFunctor}
    {MutexPred : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra}
    (h_mu_alloc : ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {m : BitVec 64} (R : MtIPropFor Extra),
      m.toNat % 4 = 0 → iprop(ptsTo32 (Extra := Extra) m (.own 1) 0#32 ∗ R) ⊢ iprop(|={E}=> MutexPred N m R))
    (N_mu N_gen : AtomSep.MtIris.Namespace) (E : CoPset) {b : BitVec 64} (N : Nat)
    (P Q : Nat → Fin N → MtIPropFor Extra)
    (hdisj : N_mu.mask ## N_gen.mask)
    (hb_align : b.toNat % 4 = 0)
    (hb_va : (b + 8#64).toNat + 4 ≤ USER_VA_LIMIT)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ 31)
    (hshift : ∀ r : Nat, bigSepFin N (P r) ⊢ iprop(|={((⊤ \ N_mu.mask) \ N_gen.mask)}=> bigSepFin N (Q r))) :
    BarrierInit (Extra := Extra) b N ⊢
      iprop(|={E}=> ∃ γ : BarrierHandle,
            Barrier MutexPred N_mu N_gen b γ N P Q ∗ bigSepFin N (BarrierTok γ 0)) := by
  have hmu_align : (b + 12#64).toNat % 4 = 0 := mod4_add_const hb_align (by decide)
  unfold BarrierInit
  mt_start as ⟨hCnt, ⟨hArr, ⟨hGen, hMu⟩⟩⟩
  mt_apply (entails_cut ((ownAuthNat_alloc (Extra := Extra) 0).trans (bupd_fupd_bi (E := E))))
  mt_splitl []; · mt_frame
  · mt_intro hM1; mt_mod hM1 as hR1; mt_cases hR1 as ⟨%gGen, ⟨hGenA, hGenF⟩⟩
    mt_apply (entails_cut ((allocAuthNatVec (Extra := Extra) N 0).trans (bupd_fupd_bi (E := E))))
    mt_splitl []; · mt_frame
    · mt_intro hM2; mt_mod hM2 as hR2; mt_cases hR2 as ⟨%fThr, ⟨hThrA, hThrF⟩⟩
      mt_apply (entails_cut ((allocAuthNatVec (Extra := Extra) N 0).trans (bupd_fupd_bi (E := E))))
      mt_splitl []; · mt_frame
      · mt_intro hM3; mt_mod hM3 as hR3; mt_cases hR3 as ⟨%fArr, ⟨hArrA, hArrF⟩⟩
        let γ : BarrierHandle := ⟨gGen, fThr, fArr⟩
        have hmu_res : iprop(ptsTo32 (Extra := Extra) b (.own 1) (BitVec.ofNat 32 N) ∗
            ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
            ownFragNat γ.genG 0 ∗
            bigSepFin N (fun j => ownFragNat (γ.arrG j.val) 0)) ⊢ barrierMuRes b γ N P := by
          unfold barrierMuRes
          mt_start as ⟨hC, ⟨hAr, ⟨hGF, hAF⟩⟩⟩
          mt_splitl [hC]; · mt_exact hC
          · mt_exists 0, (fun _ => false)
            rw [cardBool_false]
            mt_splitl []; · mt_pure; exact hN_pos
            · mt_splitl [hAr]; · mt_exact hAr
              · mt_splitl [hGF]; · mt_exact hGF
                · mt_splitl [hAF]
                  · simpa only [Bool.false_eq_true, ↓reduceIte] using (by mt_exact hAF)
                  · mt_apply (bigSepMask_false N (P 0)).mpr; mt_frame
        have hgen_body : iprop(ptsTo32 (Extra := Extra) (b + 8#64) (.own 1) 0#32 ∗
            ownAuthNat γ.genG 0 ∗
            bigSepFin N (fun j => ownAuthNat (γ.threadG j.val) 0) ∗
            bigSepFin N (fun j => ownAuthNat (γ.arrG j.val) 0)) ⊢
            BIBase.later (barrierGenInv b γ N Q) := by
          mt_start as ⟨hG, ⟨hGA, ⟨hTA, hAA⟩⟩⟩
          mt_modintro
          unfold barrierGenInv
          mt_exists 0, (fun _ => 0)
          mt_splitl []; · mt_pure; intro j; exact Or.inl rfl
          · mt_splitl [hG]; · mt_exact hG
            · mt_splitl [hGA]; · mt_exact hGA
              · mt_splitl [hTA]; · mt_exact hTA
                · mt_splitl [hAA]
                  · simpa only [Nat.mul_zero, Nat.zero_add, Nat.zero_ne_one, ↓reduceIte] using
                      (by mt_exact hAA)
                  · simp only [Nat.lt_irrefl, ↓reduceIte]; mt_frame
        mt_apply (entails_cut (h_mu_alloc N_mu E (barrierMuRes b γ N P) hmu_align))
        mt_splitl [hMu, hCnt, hArr, hGenF, hArrF]
        · mt_splitl [hMu]; · mt_exact hMu
          · mt_apply hmu_res; mt_frame
        · mt_intro hMMu; mt_mod hMMu as hMuInv
          have hinv_alloc : BIBase.later (barrierGenInv (Extra := Extra) b γ N Q) ⊢
              iprop(|={E}=> inv N_gen.mask (barrierGenInv b γ N Q)) :=
            inv_alloc_ns N_gen E (barrierGenInv b γ N Q)
          mt_apply (entails_cut hinv_alloc)
          mt_splitl [hGen, hGenA, hThrA, hArrA]
          · mt_apply hgen_body; mt_frame
          · mt_intro hMGen; mt_mod hMGen as hGenInv
            mt_modintro
            mt_exists γ
            mt_splitl [hMuInv, hGenInv]
            · unfold Barrier
              mt_splitl []
              · mt_pure; exact ⟨hdisj, hb_align, hb_va, hN_pos, hN_lt, hshift⟩
              · mt_frame
            · unfold BarrierTok
              simpa only [Nat.mul_zero] using (by mt_exact hThrF)

/-! ## 2. Compiled Machine Words & `MtAtoms` Consistency Checks -/

/-- Exact 4 machine words of `mt_barrier_init`. -/
@[expose] public def mtBarrierInitWords : List (BitVec 32) :=
  [0xb9000001#32, 0xf800401f#32, 0xb9000c1f#32, 0xd65f03c0#32]

/-- Parameterized 37 machine words of `mt_barrier_wait` with `.call26` words `(bLock, bUnl1, bUnl2)`. -/
@[expose] public def mtBarrierWaitWordsWith (bLock bUnl1 bUnl2 : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32,
    bLock,
    0x910022b3#32, 0x88dffe74#32,
    0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32,
    0x11000688#32, 0x910032a0#32, 0xb90006bf#32, 0x889ffe68#32,
    bUnl1,
    0xaa1303e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32, 0xd4000001#32,
    0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32,
    0x910032a0#32, 0xb90006a8#32,
    bUnl2,
    0x88dffe68#32, 0x6b14011f#32, 0x54ffff01#32,
    0xaa1303e0#32, 0x52801001#32, 0xaa1403e2#32, 0xaa1f03e3#32, 0x52800c48#32,
    0xd4000001#32, 0x17fffff7#32 ]

/-- Exact linked machine words of `mt_barrier_wait` at `waitPc` calling `lockPc` and `unlockPc`. -/
@[expose] public def mtBarrierWaitWords (waitPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  mtBarrierWaitWordsWith
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x10#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x3c#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x68#64) unlockPc)

section AtomConsistency
open CaseStudies.MiniThreadRT.Mt

private theorem mt_barrier_initAtom_match :
    mt_barrier_initAtom.bytes = wordsToBytes mtBarrierInitWords ∧
    mt_barrier_initAtom.relocs = [] := by
  decide

private theorem mt_barrier_waitAtom_match :
    mt_barrier_waitAtom.bytes =
      wordsToBytes (mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32) ∧
    mt_barrier_waitAtom.relocs =
      [ { offset := 0x10, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 }
      , { offset := 0x3c, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 }
      , { offset := 0x68, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ] := by
  decide

end AtomConsistency

/-! ## 3. Shared `SeqLift` Code Helpers & `mt_barrier_init` Specification -/

private theorem mtCodeBytes_of_codeWords {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (ws : List (BitVec 32)) (hlen : 4 * ws.length ≤ 2 ^ 64) :
    codeWords (Extra := Extra) pc ws ⊢ mtCodeBytes pc (wordsToBytes ws) := by
  induction ws generalizing pc with
  | nil =>
    simp only [codeWords_nil, wordsToBytes, List.flatMap_nil, mtCodeBytes]
    have h1 : atTid mainTid (AtomSep.fragCodeAt pc []) = {} := by
      apply MtMachineFrag.ext
      · funext t
        change (if t == mainTid then AtomSep.MtIris.toThreadCpu (AtomSep.fragCodeAt pc []) else {}) = {}
        split <;> rfl
      · apply AtomSep.LinuxMemFrag.ext
        · funext a; rfl
        · funext a; simp [AtomSep.MtIris.atTid, AtomSep.fragCodeAt]; rfl
        · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    rw [h1, ownMtFrag_unit]
  | cons w ws ih =>
    simp only [codeWords_cons, wordsToBytes, List.flatMap_cons, mtCodeBytes]
    have hlen_ws : 4 * ws.length ≤ 2 ^ 64 := by simp at hlen; omega
    have hlen_tot : (leBytes32 w).length + (ws.flatMap leBytes32).length ≤ 2 ^ 64 := by
      have : (ws.flatMap leBytes32).length = 4 * ws.length := wordsToBytes_length ws
      rw [leBytes32_length, this]; simp at hlen; omega
    rw [AtomSep.fragCodeAt_append hlen_tot, leBytes32_length, atTid_op, ownMtFrag_op, ← codeWord_eq]
    exact sep_mono .rfl (ih (pc + 4#64) hlen_ws)

private def mkFixedPl (pc : BitVec 64) : LinkPlacement :=
  { atomAddr := fun _ => pc, symAddr := fun _ => 0#64, gotSlot := fun _ => 0#64 }

private theorem codeAtomRealizesWords_self_noReloc (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hrel : atom.relocs = []) :
    ∀ (n off : Nat) (bs : List (BitVec 8)),
      codeAtomRealizesWords atom pl base n off bs bs = true
  | 0, _, _ => rfl
  | 1, _, _ => by simp [codeAtomRealizesWords, relocSiteAt, hrel]
  | k' + 2, off, bs => by
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt,
      relaxableTlsIePairAt, relocSiteAt, hrel, List.find?_nil, beq_self_eq_true, Bool.true_and]
    exact codeAtomRealizesWords_self_noReloc atom pl base hrel (k' + 1) (off + 4) (bs.drop 4)

private theorem codeAtomRealizesSlice_self_noReloc (atom : CodeAtom) (pc : BitVec 64)
    (hrel : atom.relocs = []) (halign_atom : atom.align = 4)
    (hlen4 : atom.bytes.length % 4 = 0)
    (hpc_align : pc.toNat % 4 = 0)
    (hpc_bound : pc.toNat + atom.bytes.length ≤ 2 ^ 48) :
    codeAtomRealizesSlice atom (mkFixedPl pc) atom.bytes = true := by
  unfold codeAtomRealizesSlice
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    mkFixedPl, halign_atom, Nat.max_self, hrel, List.not_mem_nil, false_implies, implies_true]
  exact ⟨hlen4, trivial, hpc_align, decide_eq_true hpc_bound,
    ⟨trivial, codeAtomRealizesWords_self_noReloc atom (mkFixedPl pc) pc hrel (atom.bytes.length / 4) 0 atom.bytes⟩⟩

private def barrierInitSubAtom : CodeAtom :=
  { id := ⟨"mt_barrier_init_sub", 0⟩
    bytes := wordsToBytes mtBarrierInitWords
    align := 4, relocs := [] }

/-- Specification for `mt_barrier_init(b, n)` initializing the 16-byte `mt_barrier_t` struct. -/
public theorem mt_barrier_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc b : BitVec 64} {n : Nat}
    {bs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hx0 : rb.x0 = b)
    (hx1 : rb.x1.truncate 32 = BitVec.ofNat 32 n)
    (hbs : bs.length = 16) :
    iprop(codeWords (Extra := Extra) pc mtBarrierInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes b (.own 1) bs ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ BarrierInit b n -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice barrierInitSubAtom pl barrierInitSubAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc barrierInitSubAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq barrierInitSubAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom barrierInitSubAtom pl barrierInitSubAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes b bs (by omega)
  let expBytes : List (BitVec 8) :=
    leBytes32 (BitVec.ofNat 32 n) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32))
  let K : MtIPropFor Extra := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ BarrierInit b n -∗
    wpStop Program.pureMem stop tid E rb.x30)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr barrierInitSubAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded barrierInitSubAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo b .full bs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = rb.x30 ∧ rb' = rb))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo b .full expBytes))) := by
    have hsplit : AtomSep.Entails (AtomSep.ptsTo b .full bs)
        (AtomSep.sepConj (AtomSep.ptsTo b .full (bs.take 4))
          (AtomSep.sepConj (AtomSep.ptsTo (b + 4#64) .full ((bs.drop 4).take 8))
            (AtomSep.ptsTo (b + 12#64) .full (bs.drop 12)))) := by
      have hcat : bs = bs.take 4 ++ ((bs.drop 4).take 8 ++ bs.drop 12) := by
        have h2 : (bs.drop 4).take 8 ++ bs.drop 12 = bs.drop 4 := by
          rw [show bs.drop 12 = (bs.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop]
        rw [h2, List.take_append_drop]
      conv => lhs; rw [hcat]
      have hl1 : (bs.take 4).length = 4 := by simp [hbs]
      have hl2 : ((bs.drop 4).take 8).length = 8 := by simp [hbs]
      have hl3 : (bs.drop 12).length = 4 := by simp [hbs]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2, hl3]), hl1,
          AtomSep.ptsTo_append (by simp [hl2, hl3]), hl2,
          bv64_add_add b 4#64 8#64 12#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have h0_64 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo b .full (leBytes32 (BitVec.ofNat 32 n)))
          (AtomSep.sepConj (AtomSep.ptsTo (b + 4#64) .full (leBytes64 0#64))
            (AtomSep.ptsTo (b + 12#64) .full (leBytes32 0#32))))
        (AtomSep.ptsTo b .full expBytes) := by
      have hcat2 : expBytes = leBytes32 (BitVec.ofNat 32 n) ++ (leBytes64 0#64 ++ leBytes32 0#32) := by
        dsimp only [expBytes]; rw [h0_64, List.append_assoc]
      have hj1 := AtomSep.ptsTo_append (addr := b) (dq := .full)
        (bs1 := leBytes32 (BitVec.ofNat 32 n)) (bs2 := leBytes64 0#64 ++ leBytes32 0#32)
        (by simp [leBytes32, leBytes64])
      have hj2 := AtomSep.ptsTo_append (addr := b + 4#64) (dq := .full)
        (bs1 := leBytes64 0#64) (bs2 := leBytes32 0#32) (by simp [leBytes32, leBytes64])
      have hl4 : (leBytes32 (BitVec.ofNat 32 n)).length = 4 := by simp [leBytes32]
      have hl8 : (leBytes64 0#64).length = 8 := by simp [leBytes64]
      rw [hl4] at hj1
      rw [hl8, bv64_add_add b 4#64 8#64 12#64 rfl] at hj2
      conv => rhs; rw [hcat2, hj1, hj2]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hx1]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hexp_eq : ptsToBytes (Extra := Extra) b (.own 1) expBytes = BarrierInit b n := by
    dsimp only [expBytes]
    unfold BarrierInit
    rw [ptsToBytes_append b (.own 1) (leBytes32 (BitVec.ofNat 32 n)) _ (by simp [leBytes32]),
        leBytes32_length, ptsToBytes_leBytes32_eq,
        ptsToBytes_append (b + 4#64) (.own 1) (leBytes32 0#32) _ (by simp [leBytes32]),
        leBytes32_length, ptsToBytes_leBytes32_eq, bv64_add_add b 4#64 4#64 8#64 rfl,
        ptsToBytes_append (b + 8#64) (.own 1) (leBytes32 0#32) (leBytes32 0#32) (by simp [leBytes32]),
        leBytes32_length, ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq,
        bv64_add_add b 8#64 4#64 12#64 rfl]
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded barrierInitSubAtom pl)
    (P_pre := AtomSep.ptsTo b .full bs)
    (P_reg := fun pc' rb' => pc' = rb.x30 ∧ rb' = rb)
    (R_post := fun _ _ => AtomSep.ptsTo b .full expBytes) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_exp : expBytes.length = 16 := by simp [expBytes, leBytes32]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo b .full expBytes) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_exp] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hbs, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, hexp_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hMem; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, barrierInitSubAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc mtBarrierInitWords (by decide))
  mt_exact hCode

/-! ## 4. `mt_barrier_wait` Sub-block Helpers & Specification -/

/-- Non-reducible wrapper around the 37-word `mt_barrier_wait` code slice to prevent `mt_frame`
    from unfolding the 37-element word list during `isDefEq` searches. -/
private def barrierWaitCode {Extra : Nat → Iris.GFunctor}
    (waitPc lockPc unlockPc : BitVec 64) : MtIPropFor Extra :=
  codeWords waitPc (mtBarrierWaitWords waitPc lockPc unlockPc)

private instance instPersistentBarrierWaitCode {Extra : Nat → Iris.GFunctor}
    (waitPc lockPc unlockPc : BitVec 64) :
    Persistent (barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc) := by
  unfold barrierWaitCode; infer_instance

private theorem mtBarrierWaitWords_length (w l u : BitVec 64) :
    (mtBarrierWaitWords w l u).length = 37 := rfl

private theorem barrierWaitCode_lookup {Extra : Nat → Iris.GFunctor}
    {waitPc lockPc unlockPc addr : BitVec 64} (i : Nat) {w : BitVec 32}
    (hi : (mtBarrierWaitWords waitPc lockPc unlockPc)[i]? = some w)
    (haddr : addr = waitPc + BitVec.ofNat 64 (4 * i)) :
    barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord addr w :=
  codeWords_lookup (pc := waitPc) (addr := addr) (ws := mtBarrierWaitWords waitPc lockPc unlockPc) i hi haddr

private theorem codeWords_subslice {Extra : Nat → Iris.GFunctor}
    {pc : BitVec 64} {ws : List (BitVec 32)} (startIdx len : Nat)
    (hfit : startIdx + len ≤ ws.length) :
    codeWords (Extra := Extra) pc ws ⊢
      codeWords (pc + BitVec.ofNat 64 (4 * startIdx)) ((ws.drop startIdx).take len) := by
  have hsplit : ws = ws.take startIdx ++ (ws.drop startIdx).take len ++ ws.drop (startIdx + len) := by
    rw [List.append_assoc]
    have hmid : (ws.drop startIdx).take len ++ ws.drop (startIdx + len) = ws.drop startIdx := by
      rw [show ws.drop (startIdx + len) = (ws.drop startIdx).drop len by
        rw [List.drop_drop, Nat.add_comm], List.take_append_drop]
    rw [hmid, List.take_append_drop]
  have hl1 : (ws.take startIdx).length = startIdx := by simp [List.length_take]; omega
  conv => lhs; rw [hsplit]
  rw [codeWords_append, codeWords_append, hl1]
  mt_start as ⟨⟨_, hMid⟩, _⟩
  mt_exact hMid

private theorem wpStop_bl_branchWord {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc dest : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc dest) :
    iprop(codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E pc := by
  have hdec : Arm64.decode (Arm64.Obj.branchWord 0x94000000#32 pc dest) =
      some (.bl (dest - pc)) :=
    AtomSep.decode_branchWord_bl (w := 0x94000000#32) (by decide) hrange
  have heval : evalPureWord? pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) rb =
      some (dest, { rb with x30 := pc + 4#64 }) := by
    have hpc : pc + (dest - pc) = dest := by bv_omega
    dsimp only [evalPureWord?]
    rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
      wpStop prog stop tid E dest))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR
  mt_exact hK

private theorem word32_pair_lo (a b : BitVec 32) :
    Arm64.word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a :=
  AtomSep.word32OfBytesLE_append_leBytes32_zero a (leBytes32 b)

private theorem word32_pair_hi (a b : BitVec 32) :
    Arm64.word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by
  have h1 : Arm64.word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 =
      Arm64.word32OfBytesLE (leBytes32 b) 0 := by
    simp [leBytes32, Arm64.word32OfBytesLE]
  rw [h1]
  simp

private def barrierWaitProlAtom : CodeAtom :=
  { id := ⟨"mt_barrier_wait_prol", 0⟩
    bytes := wordsToBytes [0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32]
    align := 4, relocs := [] }

private def barrierWaitCheckAtom : CodeAtom :=
  { id := ⟨"mt_barrier_wait_check", 0⟩
    bytes := wordsToBytes [0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32]
    align := 4, relocs := [] }

private def barrierWaitEpilAtom : CodeAtom :=
  { id := ⟨"mt_barrier_wait_epil", 0⟩
    bytes := wordsToBytes [0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32]
    align := 4, relocs := [] }

private abbrev barrierSavedStk (x30_0 x21_0 x20_0 x19_0 : BitVec 64) : List (BitVec 8) :=
  leBytes64 x30_0 ++ leBytes64 x21_0 ++ leBytes64 x20_0 ++ leBytes64 x19_0

private abbrev barrierCheckRegs (rb : MachineRegs) (N arrCnt : Nat) (ps : PState) : MachineRegs :=
  { rb with x9 := BitVec.ofNat 64 N, x8 := BitVec.ofNat 64 (arrCnt + 1), pstate := ps }

private theorem wpStop_barrierWait_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {stkBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 32) :
    iprop(codeWords (Extra := Extra) pc [0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          (regsOwnAt tid { rb with sp := rb.sp - 32#64, x21 := rb.x0, x0 := rb.x0 + 12#64 } -∗
            exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) (barrierSavedStk rb.x30 rb.x21 rb.x20 rb.x19) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := barrierSavedStk rb.x30 rb.x21 rb.x20 rb.x19
  let rbOut : MachineRegs := { rb with sp := rb.sp - 32#64, x21 := rb.x0, x0 := rb.x0 + 12#64 }
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice barrierWaitProlAtom pl barrierWaitProlAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc barrierWaitProlAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq barrierWaitProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom barrierWaitProlAtom pl barrierWaitProlAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes (rb.sp - 32#64) stkBs (by omega)
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 16#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr barrierWaitProlAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded barrierWaitProlAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 16#64 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk))) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (stkBs.take 16))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (stkBs.drop 16))) := by
      have hcat : stkBs = stkBs.take 16 ++ stkBs.drop 16 := (List.take_append_drop 16 stkBs).symm
      conv => lhs; rw [hcat]
      have hl1 : (stkBs.take 16).length = 16 := by simp [hstk]
      have hl2 : (stkBs.drop 16).length = 16 := by simp [hstk]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2]), hl1]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x30 ++ leBytes64 rb.x21))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
        (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) := by
      have hcat2 : savedStk = (leBytes64 rb.x30 ++ leBytes64 rb.x21) ++
          (leBytes64 rb.x20 ++ leBytes64 rb.x19) := by
        dsimp only [savedStk]; simp [List.append_assoc]
      have hj := AtomSep.ptsTo_append (addr := rb.sp - 32#64) (dq := .full)
        (bs1 := leBytes64 rb.x30 ++ leBytes64 rb.x21)
        (bs2 := leBytes64 rb.x20 ++ leBytes64 rb.x19) (by simp [leBytes64])
      have hl16 : (leBytes64 rb.x30 ++ leBytes64 rb.x21).length = 16 := by simp [leBytes64]
      rw [hl16] at hj
      conv => rhs; rw [hcat2, hj]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded barrierWaitProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
    (P_reg := fun pc' rb' => pc' = pc + 16#64 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_sv : savedStk.length = 32 := by simp [savedStk, leBytes64]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_sv] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hstk, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hMem; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, barrierWaitProlAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc [0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32] (by decide))
  mt_exact hCode

private theorem wpStop_barrierWait_check {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc b : BitVec 64} {N arrCnt : Nat}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hx21 : rb.x21 = b) (hN : N < 2 ^ 31) (harr : arrCnt < N) :
    iprop(codeWords (Extra := Extra) pc [0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
          ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 arrCnt) ∗
          (∀ ps : PState,
            regsOwnAt tid (barrierCheckRegs rb N arrCnt ps) -∗
            exclMonAt tid none -∗
            ptsTo32 b (.own 1) (BitVec.ofNat 32 N) -∗
            ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 arrCnt) -∗
            wpStop Program.pureMem stop tid E (if arrCnt + 1 = N then pc + 16#64 else pc + 68#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pcTarget := if arrCnt + 1 = N then pc + 16#64 else pc + 68#64
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice barrierWaitCheckAtom pl barrierWaitCheckAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc barrierWaitCheckAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq barrierWaitCheckAtom = true := by decide
  let buf8 := leBytes32 (BitVec.ofNat 32 N) ++ leBytes32 (BitVec.ofNat 32 arrCnt)
  let roCode : MtRoFrame := MtRoFrame.codeAtom barrierWaitCheckAtom pl barrierWaitCheckAtom.bytes hreal hpure
  let roMem : MtRoFrame := MtRoFrame.ptsToBytes b (.own 1) buf8 (by simp [buf8, leBytes32])
  let ro : MtRoFrame := roCode.sep roMem
  let K : MtIPropFor Extra := iprop(
    ∀ ps : PState,
      regsOwnAt tid (barrierCheckRegs rb N arrCnt ps) -∗
      exclMonAt tid none -∗
      ptsTo32 b (.own 1) (BitVec.ofNat 32 N) -∗
      ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 arrCnt) -∗
      wpStop Program.pureMem stop tid E pcTarget)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr barrierWaitCheckAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded barrierWaitCheckAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo b .discarded buf8)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pcTarget ∧ ∃ ps : PState,
          rb' = barrierCheckRegs rb N arrCnt ps))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hlo := word32_pair_lo (BitVec.ofNat 32 N) (BitVec.ofNat 32 arrCnt)
    have hhi := word32_pair_hi (BitVec.ofNat 32 N) (BitVec.ofNat 32 arrCnt)
    have hzN : (BitVec.ofNat 32 N).zeroExtend 64 = BitVec.ofNat 64 N := by bv_omega
    have hzA : (BitVec.ofNat 32 arrCnt + 1#32).zeroExtend 64 = BitVec.ofNat 64 (arrCnt + 1) := by
      have h1 : BitVec.ofNat 32 arrCnt + 1#32 = BitVec.ofNat 32 (arrCnt + 1) := by bv_omega
      rw [h1]; bv_omega
    have hadd_eq : BitVec.ofNat 32 arrCnt + 1#32 = BitVec.ofNat 32 (arrCnt + 1) := by bv_omega
    have hread : AtomSep.Pure.readSlice buf8 0 8 = buf8 := by
      have hlen8 : buf8.length = 8 := by simp [buf8, leBytes32]
      simpa [hlen8] using AtomSep.Pure.readSlice_full buf8
    sym_steps
    sym_branch
    · -- Branch taken (b.ne -> pc + 12 + 56 = pc + 68): arrCnt + 1 ≠ N
      rw [hread, hlo, hhi] at hbr ⊢
      have hne : arrCnt + 1 ≠ N := by
        intro heq
        have h1 : BitVec.ofNat 32 arrCnt + BitVec.truncate 32 1#64 = BitVec.ofNat 32 N := by
          rw [show BitVec.truncate 32 1#64 = 1#32 by rfl, hadd_eq, heq]
        rw [h1] at hbr
        simp at hbr
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _
        (barrierCheckRegs rb N arrCnt (AtomSep.subPState (BitVec.ofNat 32 (arrCnt + 1)) (BitVec.ofNat 32 N))))
      refine AtomSep.pure_sepConj_intro_left
        ⟨(by simp [pcTarget, hne, pl, mkFixedPl]), ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [show BitVec.truncate 32 1#64 = 1#32 by rfl, hzN, hzA, hadd_eq]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
    · -- Fallthrough (pc + 16): arrCnt + 1 = N
      rw [hread, hlo, hhi] at hbr ⊢
      have heq : arrCnt + 1 = N := by
        by_cases hne : arrCnt + 1 = N
        · exact hne
        · exfalso
          have hlt : arrCnt + 1 < N := by omega
          have hbv := bv32_arr_ne_of_lt hN hlt
          rw [show BitVec.truncate 32 1#64 = 1#32 by rfl, hadd_eq] at hbr
          exact hbv (bne_eq_false_iff_eq.mp hbr)
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _
        (barrierCheckRegs rb N arrCnt (AtomSep.subPState (BitVec.ofNat 32 (arrCnt + 1)) (BitVec.ofNat 32 N))))
      refine AtomSep.pure_sepConj_intro_left
        ⟨(by simp [pcTarget, heq, pl, mkFixedPl]), ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [show BitVec.truncate 32 1#64 = 1#32 by rfl, hzN, hzA, hadd_eq]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hjoin8 : ptsToBytes (Extra := Extra) b (.own 1) buf8 =
      iprop(ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
            ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 arrCnt)) := by
    dsimp only [buf8]
    rw [ptsToBytes_append (Extra := Extra) b (.own 1)
          (leBytes32 (BitVec.ofNat 32 N)) (leBytes32 (BitVec.ofNat 32 arrCnt)) (by simp [leBytes32]),
        leBytes32_length, ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq]
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded barrierWaitCheckAtom pl)
    (P_pre := AtomSep.ptsTo b .discarded buf8)
    (P_reg := fun pc' rb' => pc' = pcTarget ∧ ∃ ps : PState, rb' = barrierCheckRegs rb N arrCnt ps)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roMem, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', ps, hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roMem, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, hjoin8]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, ⟨hNpt, hApt⟩⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with %ps hR hEx hNpt hApt; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hNpt, ⟨hApt, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roMem, K, pl, mkFixedPl, barrierWaitCheckAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq, hjoin8]
  mt_frame
  mt_splitl [hNpt, hApt]
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32] (by decide))
    mt_exact hCode

private theorem wpStop_barrierWait_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc sp0 x30_0 x21_0 x20_0 x19_0 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hsp0 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 32#64) :
    iprop(codeWords (Extra := Extra) pc [0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (sp0 - 32#64) (.own 1) (barrierSavedStk x30_0 x21_0 x20_0 x19_0) ∗
          (regsOwnAt tid { rb with x20 := x20_0, x19 := x19_0, x30 := x30_0, x21 := x21_0, sp := sp0 } -∗
            exclMonAt tid none -∗
            ptsToBytes (sp0 - 32#64) (.own 1) (barrierSavedStk x30_0 x21_0 x20_0 x19_0) -∗
            wpStop Program.pureMem stop tid E x30_0)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := barrierSavedStk x30_0 x21_0 x20_0 x19_0
  let rbOut : MachineRegs := { rb with x20 := x20_0, x19 := x19_0, x30 := x30_0, x21 := x21_0, sp := sp0 }
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice barrierWaitEpilAtom pl barrierWaitEpilAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc barrierWaitEpilAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq barrierWaitEpilAtom = true := by decide
  let roCode : MtRoFrame := MtRoFrame.codeAtom barrierWaitEpilAtom pl barrierWaitEpilAtom.bytes hreal hpure
  let roStk : MtRoFrame := MtRoFrame.ptsToBytes (sp0 - 32#64) (.own 1) savedStk (by simp [savedStk, leBytes64])
  let ro : MtRoFrame := roCode.sep roStk
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (sp0 - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E x30_0)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr barrierWaitEpilAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded barrierWaitEpilAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = x30_0 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsp_sub16 : (sp0 - 32#64).toNat % 16 = 0 := by bv_omega
    have hsp_rb16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; exact hsp_sub16
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
        (AtomSep.sepConj (AtomSep.ptsTo rb.sp .discarded (leBytes64 x30_0))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 8#64) .discarded (leBytes64 x21_0))
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 16#64) .discarded (leBytes64 x20_0))
              (AtomSep.ptsTo (rb.sp + 24#64) .discarded (leBytes64 x19_0))))) := by
      rw [← hsp]
      have hcat : savedStk = leBytes64 x30_0 ++ (leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0)) := by
        dsimp only [savedStk]; simp [List.append_assoc]
      have hs1 := AtomSep.ptsTo_append (addr := rb.sp) (dq := .discarded)
        (bs1 := leBytes64 x30_0) (bs2 := leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0))
        (by simp [leBytes64])
      have hs2 := AtomSep.ptsTo_append (addr := rb.sp + 8#64) (dq := .discarded)
        (bs1 := leBytes64 x21_0) (bs2 := leBytes64 x20_0 ++ leBytes64 x19_0) (by simp [leBytes64])
      have hs3 := AtomSep.ptsTo_append (addr := rb.sp + 16#64) (dq := .discarded)
        (bs1 := leBytes64 x20_0) (bs2 := leBytes64 x19_0) (by simp [leBytes64])
      have hl8a : (leBytes64 x30_0).length = 8 := by simp [leBytes64]
      have hl8b : (leBytes64 x21_0).length = 8 := by simp [leBytes64]
      have hl8c : (leBytes64 x20_0).length = 8 := by simp [leBytes64]
      rw [hl8a] at hs1
      rw [hl8b, bv64_add_add rb.sp 8#64 8#64 16#64 rfl] at hs2
      rw [hl8c, bv64_add_add rb.sp 16#64 8#64 24#64 rfl] at hs3
      conv => lhs; rw [hcat, hs1, hs2, hs3]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    have hsp_back : rb.sp + 32#64 = sp0 := by rw [hsp]; bv_omega
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hsp_back]
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded barrierWaitEpilAtom pl)
    (P_pre := AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
    (P_reg := fun pc' rb' => pc' = x30_0 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roStk, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roStk, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, hStk⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roStk, K, pl, mkFixedPl, barrierWaitEpilAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_splitl []; · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] (by decide))
    mt_exact hCode

private theorem barrierGenInv_open_ptsTo32 {Extra : Nat → Iris.GFunctor}
    (b : BitVec 64) (γ : BarrierHandle) (N : Nat) (Q : Nat → Fin N → MtIPropFor Extra) :
    barrierGenInv (Extra := Extra) b γ N Q ⊢
      iprop(∃ v : BitVec 32, ptsTo32 (b + 8#64) (.own 1) v ∗
            (ptsTo32 (b + 8#64) (.own 1) v -∗ barrierGenInv b γ N Q)) := by
  unfold barrierGenInv
  mt_start as ⟨%curGen, ⟨%st, ⟨%hwf, ⟨hPt, ⟨hGA, ⟨hTA, ⟨hAA, hQ⟩⟩⟩⟩⟩⟩⟩
  mt_exists (BitVec.ofNat 32 curGen)
  mt_splitl [hPt]; · mt_exact hPt
  · mt_intro hPt
    mt_exists curGen, st
    mt_splitl []; · mt_pure; exact hwf
    · mt_frame

private theorem bv32_trunc_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v :=
  BitVec.setWidth_setWidth_of_le v (by decide)

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x20 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x20 (v.zeroExtend 64) = { rb with x20 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private abbrev futexWaitSetupRegs (rb : MachineRegs) (uaddr val : BitVec 64) : MachineRegs :=
  { rb with x0 := uaddr, x1 := 0x80#64, x2 := val, x3 := 0#64, x8 := SYS_FUTEX }

private abbrev futexWakeSetupRegs (rb : MachineRegs) (uaddr : BitVec 64) : MachineRegs :=
  { rb with x0 := uaddr, x1 := 0x81#64, x2 := 0x7fffffff#64, x8 := SYS_FUTEX }

private theorem wpStop_futex_wait_setup {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc uaddr val : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hx19 : rb.x19 = uaddr) (hx20 : rb.x20 = val) :
    iprop(codeWord (Extra := Extra) pc 0xaa1303e0#32 ∗
          codeWord (pc + 4#64) 0x52801001#32 ∗
          codeWord (pc + 8#64) 0xaa1403e2#32 ∗
          codeWord (pc + 12#64) 0xaa1f03e3#32 ∗
          codeWord (pc + 16#64) 0x52800c48#32 ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have hm1 : evalPureWord? pc 0xaa1303e0#32 rb = some (pc + 4#64, { rb with x0 := uaddr }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19]
  have hm2 : evalPureWord? (pc + 4#64) 0x52801001#32 { rb with x0 := uaddr } =
      some (pc + 8#64, { rb with x0 := uaddr, x1 := 0x80#64 }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52801001#32 = some (.moveWide .W32 .MOVZ .x1 0x80#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 4#64 4#64 8#64 rfl]
  have hm3 : evalPureWord? (pc + 8#64) 0xaa1403e2#32 { rb with x0 := uaddr, x1 := 0x80#64 } =
      some (pc + 12#64, { rb with x0 := uaddr, x1 := 0x80#64, x2 := val }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1403e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x20 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      hx20, bv64_add_add pc 8#64 4#64 12#64 rfl]
  have hm4 : evalPureWord? (pc + 12#64) 0xaa1f03e3#32 { rb with x0 := uaddr, x1 := 0x80#64, x2 := val } =
      some (pc + 16#64, { rb with x0 := uaddr, x1 := 0x80#64, x2 := val, x3 := 0#64 }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1f03e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .xzr .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 12#64 4#64 16#64 rfl]
  have hm5 : evalPureWord? (pc + 16#64) 0x52800c48#32
      { rb with x0 := uaddr, x1 := 0x80#64, x2 := val, x3 := 0#64 } =
      some (pc + 20#64, futexWaitSetupRegs rb uaddr val) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
    simp [futexWaitSetupRegs, SYS_FUTEX, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 16#64 4#64 20#64 rfl]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign hm1)
    (R := iprop(codeWord (pc + 4#64) 0x52801001#32 ∗ codeWord (pc + 8#64) 0xaa1403e2#32 ∗
          codeWord (pc + 12#64) 0xaa1f03e3#32 ∗ codeWord (pc + 16#64) 0x52800c48#32 ∗
          erasedTrace ∗ (regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))))
    (by mt_start as ⟨#c0, ⟨#c1, ⟨#c2, ⟨#c3, ⟨#c4, ⟨#hE, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha4 hm2)
    (R := iprop(codeWord (pc + 8#64) 0xaa1403e2#32 ∗ codeWord (pc + 12#64) 0xaa1f03e3#32 ∗
          codeWord (pc + 16#64) 0x52800c48#32 ∗ erasedTrace ∗
          (regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))))
    (by mt_start as ⟨_, ⟨hR, ⟨#c1, ⟨#c2, ⟨#c3, ⟨#c4, ⟨#hE, hK⟩⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha8 hm3)
    (R := iprop(codeWord (pc + 12#64) 0xaa1f03e3#32 ∗ codeWord (pc + 16#64) 0x52800c48#32 ∗
          erasedTrace ∗ (regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))))
    (by mt_start as ⟨_, ⟨hR, ⟨#c2, ⟨#c3, ⟨#c4, ⟨#hE, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha12 hm4)
    (R := iprop(codeWord (pc + 16#64) 0x52800c48#32 ∗ erasedTrace ∗
          (regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))))
    (by mt_start as ⟨_, ⟨hR, ⟨#c3, ⟨#c4, ⟨#hE, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha16 hm5)
    (R := iprop(regsOwnAt tid (futexWaitSetupRegs rb uaddr val) -∗
          wpStop Program.pureMem stop tid E (pc + 20#64)))
    (by mt_start as ⟨_, ⟨hR, ⟨#c4, ⟨#hE, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩
  mt_specialize hK with hR; mt_exact hK

private theorem wpStop_futex_wake_setup {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc uaddr : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hx19 : rb.x19 = uaddr) :
    iprop(codeWord (Extra := Extra) pc 0xaa1303e0#32 ∗
          codeWord (pc + 4#64) 0x52801021#32 ∗
          codeWord (pc + 8#64) 0x12b00002#32 ∗
          codeWord (pc + 12#64) 0x52800c48#32 ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (futexWakeSetupRegs rb uaddr) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have hw1 : evalPureWord? pc 0xaa1303e0#32 rb = some (pc + 4#64, { rb with x0 := uaddr }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19]
  have hw2 : evalPureWord? (pc + 4#64) 0x52801021#32 { rb with x0 := uaddr } =
      some (pc + 8#64, { rb with x0 := uaddr, x1 := 0x81#64 }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52801021#32 = some (.moveWide .W32 .MOVZ .x1 0x81#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 4#64 4#64 8#64 rfl]
  have hw3 : evalPureWord? (pc + 8#64) 0x12b00002#32 { rb with x0 := uaddr, x1 := 0x81#64 } =
      some (pc + 12#64, { rb with x0 := uaddr, x1 := 0x81#64, x2 := 0x7fffffff#64 }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x12b00002#32 = some (.moveWide .W32 .MOVN .x2 0x8000#16 16) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 8#64 4#64 12#64 rfl]
  have hw4 : evalPureWord? (pc + 12#64) 0x52800c48#32
      { rb with x0 := uaddr, x1 := 0x81#64, x2 := 0x7fffffff#64 } =
      some (pc + 16#64, futexWakeSetupRegs rb uaddr) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
    simp [futexWakeSetupRegs, SYS_FUTEX, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      bv64_add_add pc 12#64 4#64 16#64 rfl]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign hw1)
    (R := iprop(codeWord (pc + 4#64) 0x52801021#32 ∗ codeWord (pc + 8#64) 0x12b00002#32 ∗
          codeWord (pc + 12#64) 0x52800c48#32 ∗ erasedTrace ∗
          (regsOwnAt tid (futexWakeSetupRegs rb uaddr) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))))
    (by mt_start as ⟨#c0, ⟨#c1, ⟨#c2, ⟨#c3, ⟨#hE, ⟨hR, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha4 hw2)
    (R := iprop(codeWord (pc + 8#64) 0x12b00002#32 ∗ codeWord (pc + 12#64) 0x52800c48#32 ∗
          erasedTrace ∗ (regsOwnAt tid (futexWakeSetupRegs rb uaddr) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))))
    (by mt_start as ⟨_, ⟨hR, ⟨#c1, ⟨#c2, ⟨#c3, ⟨#hE, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha8 hw3)
    (R := iprop(codeWord (pc + 12#64) 0x52800c48#32 ∗ erasedTrace ∗
          (regsOwnAt tid (futexWakeSetupRegs rb uaddr) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))))
    (by mt_start as ⟨_, ⟨hR, ⟨#c2, ⟨#c3, ⟨#hE, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha12 hw4)
    (R := iprop(regsOwnAt tid (futexWakeSetupRegs rb uaddr) -∗
          wpStop Program.pureMem stop tid E (pc + 16#64)))
    (by mt_start as ⟨_, ⟨hR, ⟨#c3, ⟨#hE, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩
  mt_specialize hK with hR; mt_exact hK

private abbrev barrierLoopRegOk (b sp0 : BitVec 64) (r : Nat) (rb0 rbL : MachineRegs) : Prop :=
  rbL.x19 = b + 8#64 ∧
  rbL.x20 = (BitVec.ofNat 32 r).zeroExtend 64 ∧
  rbL.sp = sp0 - 32#64 ∧
  rbL.x22 = rb0.x22 ∧ rbL.x23 = rb0.x23 ∧ rbL.x24 = rb0.x24 ∧ rbL.x25 = rb0.x25 ∧
  rbL.x26 = rb0.x26 ∧ rbL.x27 = rb0.x27 ∧ rbL.x28 = rb0.x28 ∧ rbL.x29 = rb0.x29

/-- Wait loop (`+0x6c..+0x90`): polls `ldar w8, [x19]` and sleeps via `FUTEX_WAIT_PRIVATE` until
    `generation ≠ r`, then exchanges `barrierWaitTok γ r i` for `BarrierTok γ (r + 1) i ∗ Q r i`
    and jumps to the epilogue at `waitPc + 0x54#64`. -/
private theorem wpStop_barrierWait_loop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_gen : AtomSep.MtIris.Namespace} {waitPc lockPc unlockPc b : BitVec 64}
    {γ : BarrierHandle} {N r : Nat} {i : Fin N} {Q : Nat → Fin N → MtIPropFor Extra}
    {rb0 rbL : MachineRegs} {K : MtIPropFor Extra}
    (halign : waitPc.toNat % 4 = 0)
    (hb_align : b.toNat % 4 = 0)
    (hb_va : (b + 8#64).toNat + 4 ≤ USER_VA_LIMIT)
    (hreg : barrierLoopRegOk b rb0.sp r rb0 rbL) :
    iprop(barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ∗
          inv N_gen.mask (barrierGenInv b γ N Q) ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid rbL ∗ barrierWaitTok γ r i ∗ K ∗
          (∀ rbE : MachineRegs, ∀ _ : barrierLoopRegOk b rb0.sp r rb0 rbE,
            regsOwnAt tid rbE -∗ BarrierTok γ (r + 1) i -∗ Q r i -∗ K -∗
            wpStop Program.pureMem stop tid ⊤ (waitPc + 0x54#64))) ⊢
      wpStop Program.pureMem stop tid ⊤ (waitPc + 0x6c#64) := by
  have hgen_align : (b + 8#64).toNat % 4 = 0 := mod4_add_const hb_align (by decide)
  have ha6c : (waitPc + 0x6c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha70 : (waitPc + 0x70#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha74 : (waitPc + 0x74#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha78 : (waitPc + 0x78#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha7c : (waitPc + 0x7c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha80 : (waitPc + 0x80#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha84 : (waitPc + 0x84#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha88 : (waitPc + 0x88#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha8c : (waitPc + 0x8c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha90 : (waitPc + 0x90#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  let Post : MtIPropFor Extra := iprop(
    ∀ rbE : MachineRegs, ∀ _ : barrierLoopRegOk b rb0.sp r rb0 rbE,
      regsOwnAt tid rbE -∗ BarrierTok γ (r + 1) i -∗ Q r i -∗ K -∗
      wpStop Program.pureMem stop tid ⊤ (waitPc + 0x54#64))
  let LoopBody : MtIPropFor Extra := iprop(
    ∀ rbCur : MachineRegs, ∀ _ : barrierLoopRegOk b rb0.sp r rb0 rbCur,
      (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbCur -∗
      barrierWaitTok γ r i -∗ K -∗ Post -∗
      wpStop Program.pureMem stop tid ⊤ (waitPc + 0x6c#64))
  suffices hgen :
      iprop(barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ∗
            inv N_gen.mask (barrierGenInv b γ N Q) ∗
            erasedTrace) ⊢ LoopBody by
    mt_start as ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hLc, ⟨hR, ⟨hTok, ⟨hK0, hPost⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut hgen)
    mt_splitl []; · mt_frame
    · mt_intro hAll
      dsimp only [LoopBody]
      mt_specialize hAll with %rbL %hreg hLc hR hTok hK0 hPost
      mt_exact hAll
  mt_start as ⟨#hCode, ⟨#hInv, #hEr⟩⟩
  mt_loeb as IH
  dsimp only [LoopBody]
  mt_intro %rbCur %hregC hLc hR hTok hK0 hPost
  have hx19 : rbCur.readReg64 .x19 = b + 8#64 := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hregC.1
  have hcw27 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x6c#64) 0x88dffe68#32 :=
    barrierWaitCode_lookup 27 rfl (by bv_omega)
  have hcw28 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x70#64) 0x6b14011f#32 :=
    barrierWaitCode_lookup 28 rfl (by bv_omega)
  have hcw29 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x74#64) 0x54ffff01#32 :=
    barrierWaitCode_lookup 29 rfl (by bv_omega)
  have hcw30 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x78#64) 0xaa1303e0#32 :=
    barrierWaitCode_lookup 30 rfl (by bv_omega)
  have hcw31 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x7c#64) 0x52801001#32 :=
    barrierWaitCode_lookup 31 rfl (by bv_omega)
  have hcw32 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x80#64) 0xaa1403e2#32 :=
    barrierWaitCode_lookup 32 rfl (by bv_omega)
  have hcw33 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x84#64) 0xaa1f03e3#32 :=
    barrierWaitCode_lookup 33 rfl (by bv_omega)
  have hcw34 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x88#64) 0x52800c48#32 :=
    barrierWaitCode_lookup 34 rfl (by bv_omega)
  have hcw35 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x8c#64) svc0WordU :=
    barrierWaitCode_lookup 35 rfl (by bv_omega)
  have hcw36 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x90#64) 0x17fffff7#32 :=
    barrierWaitCode_lookup 36 rfl (by bv_omega)
  -- Step +0x6c: ldar w8, [x19] opening `barrierGenInv`
  mt_apply (wpStop_step_inv_lc (I := barrierGenInv b γ N Q)
    (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ inv N_gen.mask (barrierGenInv b γ N Q) ∗
          erasedTrace ∗ regsOwnAt tid rbCur ∗ barrierWaitTok γ r i ∗ K ∗ Post ∗ BIBase.later LoopBody))
    (coPset_sub_top N_gen.mask) .rfl ?_)
  · mt_frame
  · unfold barrierGenInv
    refine exists_elim_sep_l fun curGen => exists_elim_sep_l fun st => ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldar32 (Extra := Extra) (v := BitVec.ofNat 32 curGen) (dq := .own 1) ha6c
        (by decide : Arm64.decode 0x88dffe68#32 = some (.ldarStlr .W32 true .x19 .x8))
        (by decide) hx19 hgen_align)
      (R := iprop(⌜barrierPhaseWf N curGen st⌝ ∗
            ownAuthNat γ.genG curGen ∗
            bigSepFin N (fun j => ownAuthNat (γ.threadG j.val) (st j)) ∗
            bigSepFin N (fun j => ownAuthNat (γ.arrG j.val) (if st j = 2 * curGen + 1 then 1 else 0)) ∗
            (if curGen > 0 then
              bigSepMask N (fun j => decide (st j = 2 * curGen - 1)) (Q (curGen - 1))
             else iprop(emp)) ∗
            barrierWaitCode waitPc lockPc unlockPc ∗ inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
            barrierWaitTok γ r i ∗ K ∗ Post ∗ BIBase.later LoopBody))
      ?_ ?_
    · mt_start as ⟨⟨%hwf, ⟨hPt, ⟨hGA, ⟨hTA, ⟨hAA, hQ⟩⟩⟩⟩⟩, ⟨#hC, ⟨#hI, ⟨#hE, ⟨hR, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩⟩
      mt_splitl [hR, hPt]
      · mt_frame; mt_apply hcw27; mt_exact hC
      · mt_splitl []; · mt_pure; exact hwf
        · mt_frame
    · rw [threadContOf_runnable, bv64_add_add waitPc 0x6c#64 4#64 0x70#64 rfl]
      mt_start as ⟨hLc1, ⟨⟨hR1, hPt1⟩, ⟨%hwf, ⟨hGA, ⟨hTA, ⟨hAA, ⟨hQ, ⟨#hC, ⟨#hI, ⟨#hE, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (authNatVec_focus_agree γ.threadG st i (2 * r + 1)))
      mt_splitl [hTA, hTok]
      · unfold barrierWaitTok; mt_frame
      · mt_intro hAg; mt_cases hAg as ⟨%hsti, ⟨hTA, hTok⟩⟩
        have hcase : curGen = r ∨ curGen = r + 1 := by
          rcases hwf i with h1 | h2 | ⟨hpos, h3⟩ <;> omega
        rcases hcase with hcg | hcg
        · -- Subcase 1: curGen = r (still in round r -> futex_wait & loop)
          subst hcg
          mt_modintro
          mt_splitl [hPt1, hGA, hTA, hAA, hQ]
          · mt_exists curGen, st; mt_splitl []; · mt_pure; exact hwf
            · mt_frame
          · rw [writeReg_w32_x8]
            let rb1 : MachineRegs := { rbCur with x8 := (BitVec.ofNat 32 curGen).zeroExtend 64 }
            let psEq : PState := AtomSep.subPState (BitVec.ofNat 32 curGen) (BitVec.ofNat 32 curGen)
            let rb2 : MachineRegs := { rb1 with pstate := psEq }
            have hcmp : evalPureWord? (waitPc + 0x70#64) 0x6b14011f#32 rb1 =
                some (waitPc + 0x74#64, rb2) := by
              have h8 : (rb1.readReg64 .x8).truncate 32 = BitVec.ofNat 32 curGen := by
                simp only [rb1, MachineRegs.readReg64, MachineRegs.readGpr]
                exact bv32_trunc_zeroExtend _
              have h20 : (rb1.readReg64 .x20).truncate 32 = BitVec.ofNat 32 curGen := by
                simp only [rb1, MachineRegs.readReg64, MachineRegs.readGpr, hregC.2.1]
                exact bv32_trunc_zeroExtend _
              have hpc74 : waitPc + 0x70#64 + 4#64 = waitPc + 0x74#64 := bv64_add_add _ _ _ _ rfl
              dsimp only [evalPureWord?]
              rw [show Arm64.decode 0x6b14011f#32 = some (.addSubShift .W32 .SUBS .xzr .x8 .x20 .LSL 0) by decide]
              simp [rb2, psEq, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
                AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, Arm64.shiftVal,
                MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.writeReg, MachineRegs.writeReg64,
                MachineRegs.setPState, h8, h20, hpc74]
            have hbne : evalPureWord? (waitPc + 0x74#64) 0x54ffff01#32 rb2 =
                some (waitPc + 0x78#64, rb2) := by
              have hpc78 : waitPc + 0x74#64 + 4#64 = waitPc + 0x78#64 := bv64_add_add _ _ _ _ rfl
              have hcond : Arm64.ConditionHolds .NE rb2.pstate = false := by
                simp [rb2, psEq, AtomSep.conditionHolds_NE_subPState]
              dsimp only [evalPureWord?]
              rw [show Arm64.decode 0x54ffff01#32 = some (.bCond .NE (-32#64)) by decide]
              simp [isPureRegInstr, AtomSep.evalPureInstr?, hcond, hpc78]
            have hrb2_x19 : rb2.x19 = b + 8#64 := hregC.1
            have hrb2_x20 : rb2.x20 = (BitVec.ofNat 32 curGen).zeroExtend 64 := hregC.2.1
            let rb7 : MachineRegs := futexWaitSetupRegs rb2 (b + 8#64) ((BitVec.ofNat 32 curGen).zeroExtend 64)
            have hrun_wait :
                iprop(regsOwnAt tid rb1 ∗ barrierWaitCode waitPc lockPc unlockPc ∗
                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                      (£ 1 : MtIPropFor Extra) ∗ ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗
                      K ∗ Post ∗ BIBase.later LoopBody) ⊢
                  wpStop Program.pureMem stop tid ⊤ (waitPc + 0x70#64) := by
              refine wpStop_step_run_lc (wpOneStep_evalPureWord ha70 hcmp)
                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ inv N_gen.mask (barrierGenInv b γ N Q) ∗
                      erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗
                      K ∗ Post ∗ BIBase.later LoopBody))
                (by mt_start as ⟨hR, ⟨#hC, ⟨#hI, ⟨#hE, ⟨hLc, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩⟩
                    mt_frame; mt_apply hcw28; mt_exact hC) ?_
              refine wpStop_step_run_lc (wpOneStep_evalPureWord ha74 hbne)
                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ inv N_gen.mask (barrierGenInv b γ N Q) ∗
                      erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗
                      K ∗ Post ∗ BIBase.later LoopBody))
                (by mt_start as ⟨_, ⟨hR, ⟨#hC, ⟨#hI, ⟨#hE, ⟨hLc, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩⟩⟩
                    mt_frame; mt_apply hcw29; mt_exact hC) ?_
              mt_start as ⟨_, ⟨hR2, ⟨#hC, ⟨#hI, ⟨#hE, ⟨hLc, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩⟩⟩
              mt_apply (wpStop_futex_wait_setup (pc := waitPc + 0x78#64) ha78 hrb2_x19 hrb2_x20)
              mt_splitl []; · mt_apply hcw30; mt_exact hC
              · mt_splitl []; · rw [bv64_add_add waitPc 0x78#64 4#64 0x7c#64 rfl]; mt_apply hcw31; mt_exact hC
                · mt_splitl []; · rw [bv64_add_add waitPc 0x78#64 8#64 0x80#64 rfl]; mt_apply hcw32; mt_exact hC
                  · mt_splitl []; · rw [bv64_add_add waitPc 0x78#64 12#64 0x84#64 rfl]; mt_apply hcw33; mt_exact hC
                    · mt_splitl []; · rw [bv64_add_add waitPc 0x78#64 16#64 0x88#64 rfl]; mt_apply hcw34; mt_exact hC
                      · mt_splitl []; · mt_exact hE
                        · mt_splitl [hR2]; · mt_exact hR2
                          · rw [bv64_add_add waitPc 0x78#64 20#64 0x8c#64 rfl]
                            mt_intro hR7
                            have hfw_op : (rb7.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT := by
                              simp [rb7, FUTEX_WAIT]
                            mt_apply (wpStop_futex_wait_inv_lc
                              (I := barrierGenInv b γ N Q) (uaddr := b + 8#64) (dq := .own 1) (rb := rb7)
                              (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗
                                    erasedTrace ∗ ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗
                                    K ∗ Post ∗ BIBase.later LoopBody))
                              rfl ha8c rfl hfw_op rfl rfl hgen_align hb_va
                              (coPset_sub_top N_gen.mask) .rfl (barrierGenInv_open_ptsTo32 b γ N Q) ?_)
                            · mt_frame; mt_apply hcw35; mt_exact hC
                            · intro ret _
                              rw [bv64_add_add waitPc 0x8c#64 4#64 0x90#64 rfl]
                              let rb8 : MachineRegs := { rb7 with x0 := ret }
                              have hbr_back : evalPureWord? (waitPc + 0x90#64) 0x17fffff7#32 rb8 =
                                  some (waitPc + 0x6c#64, rb8) := by
                                have hpc : waitPc + 0x90#64 + (-36#64) = waitPc + 0x6c#64 :=
                                  bv64_add_add waitPc 0x90#64 (-36#64) 0x6c#64 rfl
                                dsimp only [evalPureWord?]
                                rw [show Arm64.decode 0x17fffff7#32 = some (.b (-36#64)) by decide]
                                simp [isPureRegInstr, AtomSep.evalPureInstr?]
                              have hreg8 : barrierLoopRegOk b rb0.sp curGen rb0 rb8 := hregC
                              refine wpStop_step_run_later (wpOneStep_evalPureWord ha90 hbr_back)
                                (L := LoopBody)
                                (R := iprop(ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗ K ∗ Post)) ?_ ?_
                              · mt_start as ⟨_, ⟨hR8, ⟨#hC, ⟨#hE, ⟨hTok, ⟨hK0, ⟨hPost, hIH⟩⟩⟩⟩⟩⟩⟩
                                mt_frame; mt_apply hcw36; mt_exact hC
                              · mt_start as ⟨hLc3, ⟨hR9, ⟨hIH', ⟨hTok, ⟨hK0, hPost⟩⟩⟩⟩⟩
                                dsimp only [LoopBody, barrierWaitTok]
                                mt_specialize hIH' with %rb8 %hreg8 hLc3 hR9 hTok hK0 hPost
                                mt_exact hIH'
            mt_apply hrun_wait; mt_frame
        · -- Subcase 2: curGen = r + 1 (round r finished -> claim Q r i & BarrierTok γ (r + 1) i!)
          subst hcg
          have hpos : r + 1 > 0 := Nat.succ_pos r
          have huncl_i : decide (st i = 2 * (r + 1) - 1) = true := by
            rw [hsti]; simp; omega
          have hrem_if :
              (if r + 1 > 0 then
                bigSepMask (Extra := Extra) N (fun j => decide (st j = 2 * (r + 1) - 1)) (Q (r + 1 - 1))
               else iprop(emp)) ⊢
              iprop(Q r i ∗ bigSepMask N (fun j => if j = i then false else decide (st j = 2 * (r + 1) - 1)) (Q r)) := by
            simp only [hpos, ↓reduceIte, Nat.add_sub_cancel]
            exact (bigSepMask_remove (Extra := Extra)
              (S := fun j : Fin N => decide (st j = 2 * (r + 1) - 1)) (Q r) i huncl_i).mp
          mt_apply (entails_cut hrem_if)
          mt_splitl [hQ]; · mt_exact hQ
          · mt_intro hQsp; mt_cases hQsp as ⟨hQi, hQrest⟩
            mt_apply (entails_cut ((authNatVec_update_one γ.threadG st i (2 * r + 1) (2 * (r + 1))).trans
              (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
            mt_splitl [hTA, hTok]; · mt_frame
            · mt_intro hM; mt_mod hM as hU; mt_cases hU as ⟨_, ⟨hTA', hTok'⟩⟩
              let st' : Fin N → Nat := fun j => if j = i then 2 * (r + 1) else st j
              have hwf' : barrierPhaseWf N (r + 1) st' := by
                intro j
                by_cases hji : j = i
                · subst hji; exact Or.inl (by simp [st'])
                · simp only [st', hji, ↓reduceIte]; exact hwf j
              have harr_congr :
                  bigSepFin (Extra := Extra) N (fun j => ownAuthNat (γ.arrG j.val)
                    (if st j = 2 * (r + 1) + 1 then 1 else 0)) =
                  bigSepFin N (fun j => ownAuthNat (γ.arrG j.val)
                    (if st' j = 2 * (r + 1) + 1 then 1 else 0)) := by
                congr 1; funext j
                by_cases hji : j = i
                · rw [hji]
                  have h1 : st i ≠ 2 * (r + 1) + 1 := by omega
                  have h2 : st' i ≠ 2 * (r + 1) + 1 := by simp [st']
                  simp [h1, h2]
                · simp [st', hji]
              have hq_congr :
                  bigSepMask (Extra := Extra) N
                    (fun j => if j = i then false else decide (st j = 2 * (r + 1) - 1)) (Q r) =
                  bigSepMask N (fun j => decide (st' j = 2 * (r + 1) - 1)) (Q r) :=
                bigSepMask_congr_mask (Q r) fun j => by
                  by_cases hji : j = i
                  · rw [hji]
                    have hne : st' i ≠ 2 * (r + 1) - 1 := by simp [st']; omega
                    simp [hne]
                  · simp [st', hji]
              mt_modintro
              mt_splitl [hPt1, hGA, hTA', hAA, hQrest]
              · mt_exists (r + 1), st'
                mt_splitl []; · mt_pure; exact hwf'
                · mt_splitl [hPt1]; · mt_exact hPt1
                  · mt_splitl [hGA]; · mt_exact hGA
                    · mt_splitl [hTA']; · mt_exact hTA'
                      · mt_splitl [hAA]
                        · rw [← harr_congr]; mt_exact hAA
                        · simp only [hpos, ↓reduceIte, Nat.add_sub_cancel]
                          rw [← hq_congr]; mt_exact hQrest
              · rw [writeReg_w32_x8]
                let rb1 : MachineRegs := { rbCur with x8 := (BitVec.ofNat 32 (r + 1)).zeroExtend 64 }
                let psNe : PState := AtomSep.subPState (BitVec.ofNat 32 (r + 1)) (BitVec.ofNat 32 r)
                let rb2 : MachineRegs := { rb1 with pstate := psNe }
                have hcmp : evalPureWord? (waitPc + 0x70#64) 0x6b14011f#32 rb1 =
                    some (waitPc + 0x74#64, rb2) := by
                  have h8 : (rb1.readReg64 .x8).truncate 32 = BitVec.ofNat 32 (r + 1) := by
                    simp only [rb1, MachineRegs.readReg64, MachineRegs.readGpr]
                    exact bv32_trunc_zeroExtend _
                  have h20 : (rb1.readReg64 .x20).truncate 32 = BitVec.ofNat 32 r := by
                    simp only [rb1, MachineRegs.readReg64, MachineRegs.readGpr, hregC.2.1]
                    exact bv32_trunc_zeroExtend _
                  have hpc74 : waitPc + 0x70#64 + 4#64 = waitPc + 0x74#64 := bv64_add_add _ _ _ _ rfl
                  dsimp only [evalPureWord?]
                  rw [show Arm64.decode 0x6b14011f#32 = some (.addSubShift .W32 .SUBS .xzr .x8 .x20 .LSL 0) by decide]
                  simp [rb2, psNe, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
                    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, Arm64.shiftVal,
                    MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.writeReg, MachineRegs.writeReg64,
                    MachineRegs.setPState, h8, h20, hpc74]
                have hbne : evalPureWord? (waitPc + 0x74#64) 0x54ffff01#32 rb2 =
                    some (waitPc + 0x54#64, rb2) := by
                  have hpc54 : waitPc + 0x74#64 + (-32#64) = waitPc + 0x54#64 :=
                    bv64_add_add waitPc 0x74#64 (-32#64) 0x54#64 rfl
                  have hcond : Arm64.ConditionHolds .NE rb2.pstate = true := by
                    have hne := bv32_ofNat_succ_ne r
                    simp [rb2, psNe, AtomSep.conditionHolds_NE_subPState, hne]
                  dsimp only [evalPureWord?]
                  rw [show Arm64.decode 0x54ffff01#32 = some (.bCond .NE (-32#64)) by decide]
                  simp [isPureRegInstr, AtomSep.evalPureInstr?, hcond]
                have hreg2 : barrierLoopRegOk b rb0.sp r rb0 rb2 := hregC
                have hrun_exit : iprop(barrierWaitCode waitPc lockPc unlockPc ∗ erasedTrace ∗
                    regsOwnAt tid rb1 ∗ ownFragNat (γ.threadG i.val) (2 * (r + 1)) ∗ Q r i ∗ K ∗ Post) ⊢
                    wpStop Program.pureMem stop tid ⊤ (waitPc + 0x70#64) := by
                  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha70 hcmp)
                    (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ erasedTrace ∗
                          ownFragNat (γ.threadG i.val) (2 * (r + 1)) ∗ Q r i ∗ K ∗ Post))
                    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hT, ⟨hQi, ⟨hK0, hPost⟩⟩⟩⟩⟩⟩
                        mt_frame; mt_apply hcw28; mt_exact hC) ?_
                  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha74 hbne)
                    (R := iprop(ownFragNat (γ.threadG i.val) (2 * (r + 1)) ∗ Q r i ∗ K ∗ Post))
                    (by mt_start as ⟨_, ⟨hR, ⟨#hC, ⟨#hE, ⟨hT, ⟨hQi, ⟨hK0, hPost⟩⟩⟩⟩⟩⟩⟩
                        mt_frame; mt_apply hcw29; mt_exact hC) ?_
                  mt_start as ⟨_, ⟨hR3, ⟨hTok', ⟨hQi, ⟨hK0, hPost⟩⟩⟩⟩⟩
                  dsimp only [Post, BarrierTok]
                  mt_specialize hPost with %rb2 %hreg2 hR3 hTok' hQi hK0
                  mt_exact hPost
                mt_apply hrun_exit; mt_frame

/-- Specification for `mt_barrier_wait(b)` parameterized over an abstract persistent mutex
    predicate and `mt_mutex_lock`/`mt_mutex_unlock` specs. Works for all `0 < N < 2^31`, arbitrary
    (possibly non-timeless) `P Q : Nat → Fin N → MtIPropFor Extra`, and all rounds `r : Nat`. -/
public theorem mt_barrier_wait_spec {Extra : Nat → Iris.GFunctor}
    {MutexPred : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra}
    [hPersMu : ∀ N m R, Persistent (MutexPred N m R)]
    {MutexCode : MtIPropFor Extra} [Persistent MutexCode]
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu N_gen : AtomSep.MtIris.Namespace}
    {waitPc lockPc unlockPc b : BitVec 64}
    {γ : BarrierHandle} {N r : Nat} {i : Fin N}
    {P Q : Nat → Fin N → MtIPropFor Extra}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {ex : ExclRes}
    (h_lock : ∀ {R : MtIPropFor Extra} {rbL : MachineRegs} {exL : ExclRes},
      rbL.x0 = b + 12#64 →
      iprop(MutexCode ∗ MutexPred N_mu (b + 12#64) R ∗ erasedTrace ∗
            regsOwnAt tid rbL ∗ exclMonAt tid exL ∗
            (∀ rbL' : MachineRegs, ⌜PreservesCalleeRegs rbL rbL'⌝ -∗
              regsOwnAt tid rbL' -∗ exclMonAt tid none -∗ R -∗
              wpStop Program.pureMem stop tid ⊤ rbL.x30)) ⊢
        wpStop Program.pureMem stop tid ⊤ lockPc)
    (h_unlock : ∀ {R : MtIPropFor Extra} {rbU : MachineRegs} {exU : ExclRes},
      rbU.x0 = b + 12#64 →
      iprop(MutexCode ∗ MutexPred N_mu (b + 12#64) R ∗ erasedTrace ∗
            regsOwnAt tid rbU ∗ exclMonAt tid exU ∗ R ∗
            (regsOwnAt tid rbU -∗ exclMonAt tid none -∗
              wpStop Program.pureMem stop tid ⊤ rbU.x30)) ⊢
        wpStop Program.pureMem stop tid ⊤ unlockPc)
    (halign : waitPc.toNat % 4 = 0)
    (hbound : waitPc.toNat + 148 ≤ 2 ^ 48)
    (hbrLock : Arm64.Obj.BranchInRange (waitPc + 0x10#64) lockPc)
    (hbrUnl1 : Arm64.Obj.BranchInRange (waitPc + 0x3c#64) unlockPc)
    (hbrUnl2 : Arm64.Obj.BranchInRange (waitPc + 0x68#64) unlockPc)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = b)
    (hstk : stkBs.length = 32) :
    iprop(codeWords (Extra := Extra) waitPc (mtBarrierWaitWords waitPc lockPc unlockPc) ∗
          MutexCode ∗ Barrier MutexPred N_mu N_gen b γ N P Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid ex ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          BarrierTok γ r i ∗ P r i ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
            BarrierTok γ (r + 1) i -∗ Q r i -∗
            wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ waitPc := by
  change iprop(barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ∗
          MutexCode ∗ Barrier MutexPred N_mu N_gen b γ N P Q ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid ex ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          BarrierTok γ r i ∗ P r i ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
            BarrierTok γ (r + 1) i -∗ Q r i -∗
            wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ waitPc
  let savedStk := barrierSavedStk rb.x30 rb.x21 rb.x20 rb.x19
  have hsavedLen : savedStk.length = 32 := by simp [savedStk, leBytes64]
  let Post : MtIPropFor Extra := iprop(
    ∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
      BarrierTok γ (r + 1) i -∗ Q r i -∗
      wpStop Program.pureMem stop tid ⊤ rb.x30)
  have ha10 : (waitPc + 0x10#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha14 : (waitPc + 0x14#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha18 : (waitPc + 0x18#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha1c : (waitPc + 0x1c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha2c : (waitPc + 0x2c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha30 : (waitPc + 0x30#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha34 : (waitPc + 0x34#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha38 : (waitPc + 0x38#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha3c : (waitPc + 0x3c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha40 : (waitPc + 0x40#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha44 : (waitPc + 0x44#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha48 : (waitPc + 0x48#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha4c : (waitPc + 0x4c#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha50 : (waitPc + 0x50#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha54 : (waitPc + 0x54#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha60 : (waitPc + 0x60#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha64 : (waitPc + 0x64#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have ha68 : (waitPc + 0x68#64).toNat % 4 = 0 := mod4_add_const halign (by decide)
  have hbound_prol : waitPc.toNat + 16 ≤ 2 ^ 48 := by omega
  have hbound_chk : (waitPc + 0x1c#64).toNat + 16 ≤ 2 ^ 48 := by
    have h1 : (waitPc + 0x1c#64).toNat = (waitPc.toNat + 28) % 2 ^ 64 := BitVec.toNat_add waitPc 0x1c#64
    omega
  have hbound_epil : (waitPc + 0x54#64).toNat + 12 ≤ 2 ^ 48 := by
    have h1 : (waitPc + 0x54#64).toNat = (waitPc.toNat + 84) % 2 ^ 64 := BitVec.toNat_add waitPc 0x54#64
    omega
  have hprol_cw : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWords waitPc [0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32] := by
    have hs := codeWords_subslice (Extra := Extra) (pc := waitPc)
      (ws := mtBarrierWaitWords waitPc lockPc unlockPc) 0 4 (by rw [mtBarrierWaitWords_length]; decide)
    have heq1 : waitPc + BitVec.ofNat 64 (4 * 0) = waitPc := BitVec.add_zero waitPc
    have heq2 : ((mtBarrierWaitWords waitPc lockPc unlockPc).drop 0).take 4 =
        [0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32] := rfl
    rw [heq1, heq2] at hs
    exact hs
  have hchk_cw : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWords (waitPc + 0x1c#64) [0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32] := by
    have hs := codeWords_subslice (Extra := Extra) (pc := waitPc)
      (ws := mtBarrierWaitWords waitPc lockPc unlockPc) 7 4 (by rw [mtBarrierWaitWords_length]; decide)
    have heq1 : waitPc + BitVec.ofNat 64 (4 * 7) = waitPc + 0x1c#64 := rfl
    have heq2 : ((mtBarrierWaitWords waitPc lockPc unlockPc).drop 7).take 4 =
        [0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32] := rfl
    rw [heq1, heq2] at hs
    exact hs
  have hepil_cw : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWords (waitPc + 0x54#64) [0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] := by
    have hs := codeWords_subslice (Extra := Extra) (pc := waitPc)
      (ws := mtBarrierWaitWords waitPc lockPc unlockPc) 21 3 (by rw [mtBarrierWaitWords_length]; decide)
    have heq1 : waitPc + BitVec.ofNat 64 (4 * 21) = waitPc + 0x54#64 := rfl
    have heq2 : ((mtBarrierWaitWords waitPc lockPc unlockPc).drop 21).take 3 =
        [0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] := rfl
    rw [heq1, heq2] at hs
    exact hs
  have hcw4 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWord (waitPc + 0x10#64) (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x10#64) lockPc) :=
    barrierWaitCode_lookup 4 rfl (by bv_omega)
  have hcw5 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x14#64) 0x910022b3#32 :=
    barrierWaitCode_lookup 5 rfl (by bv_omega)
  have hcw6 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x18#64) 0x88dffe74#32 :=
    barrierWaitCode_lookup 6 rfl (by bv_omega)
  have hcw11 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x2c#64) 0x11000688#32 :=
    barrierWaitCode_lookup 11 rfl (by bv_omega)
  have hcw12 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x30#64) 0x910032a0#32 :=
    barrierWaitCode_lookup 12 rfl (by bv_omega)
  have hcw13 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x34#64) 0xb90006bf#32 :=
    barrierWaitCode_lookup 13 rfl (by bv_omega)
  have hcw14 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x38#64) 0x889ffe68#32 :=
    barrierWaitCode_lookup 14 rfl (by bv_omega)
  have hcw15 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWord (waitPc + 0x3c#64) (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x3c#64) unlockPc) :=
    barrierWaitCode_lookup 15 rfl (by bv_omega)
  have hcw16 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x40#64) 0xaa1303e0#32 :=
    barrierWaitCode_lookup 16 rfl (by bv_omega)
  have hcw17 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x44#64) 0x52801021#32 :=
    barrierWaitCode_lookup 17 rfl (by bv_omega)
  have hcw18 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x48#64) 0x12b00002#32 :=
    barrierWaitCode_lookup 18 rfl (by bv_omega)
  have hcw19 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x4c#64) 0x52800c48#32 :=
    barrierWaitCode_lookup 19 rfl (by bv_omega)
  have hcw20 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x50#64) svc0WordU :=
    barrierWaitCode_lookup 20 rfl (by bv_omega)
  have hcw24 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x60#64) 0x910032a0#32 :=
    barrierWaitCode_lookup 24 rfl (by bv_omega)
  have hcw25 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢ codeWord (waitPc + 0x64#64) 0xb90006a8#32 :=
    barrierWaitCode_lookup 25 rfl (by bv_omega)
  have hcw26 : barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ⊢
      codeWord (waitPc + 0x68#64) (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x68#64) unlockPc) :=
    barrierWaitCode_lookup 26 rfl (by bv_omega)
  -- Helper: finish from epilogue at +0x54
  have hEpil : ∀ (rbE : MachineRegs),
      rbE.sp = rb.sp - 32#64 →
      rbE.x22 = rb.x22 → rbE.x23 = rb.x23 → rbE.x24 = rb.x24 → rbE.x25 = rb.x25 →
      rbE.x26 = rb.x26 → rbE.x27 = rb.x27 → rbE.x28 = rb.x28 → rbE.x29 = rb.x29 →
      iprop(barrierWaitCode (Extra := Extra) waitPc lockPc unlockPc ∗ erasedTrace ∗
            regsOwnAt tid rbE ∗ exclMonAt tid none ∗
            ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
            BarrierTok γ (r + 1) i ∗ Q r i ∗ Post) ⊢
        wpStop Program.pureMem stop tid ⊤ (waitPc + 0x54#64) := by
    intro rbE hspE h22 h23 h24 h25 h26 h27 h28 h29
    mt_start as ⟨#hC, ⟨#hE, ⟨hRE, ⟨hExE, ⟨hStkE, ⟨hTokE, ⟨hQE, hPostE⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_barrierWait_epilogue (sp0 := rb.sp) (x30_0 := rb.x30) (x21_0 := rb.x21)
      (x20_0 := rb.x20) (x19_0 := rb.x19) (r := none) ha54 hbound_epil hsp16 hspE)
    mt_splitl []; · mt_apply hepil_cw; mt_exact hC
    · mt_splitl []; · mt_exact hE
      · mt_splitl [hRE]; · mt_exact hRE
        · mt_splitl [hExE]; · mt_exact hExE
          · mt_splitl [hStkE]; · mt_exact hStkE
            · mt_intro hRF hExF hStkF
              let rbFinal : MachineRegs :=
                { rbE with x20 := rb.x20, x19 := rb.x19, x30 := rb.x30, x21 := rb.x21, sp := rb.sp }
              have hpres : PreservesCalleeRegs rb rbFinal :=
                ⟨rfl, rfl, rfl, h22, h23, h24, h25,
                 h26, h27, h28, h29, rfl, rfl⟩
              dsimp only [Post]
              mt_specialize hPostE with %rbFinal
              have hPost1_ent :
                  iprop(⌜PreservesCalleeRegs rb rbFinal⌝ -∗
                    ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗
                      regsOwnAt tid rbFinal -∗ exclMonAt tid none -∗
                      ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
                      BarrierTok γ (r + 1) i -∗ Q r i -∗
                      wpStop Program.pureMem stop tid ⊤ rb.x30) ⊢
                  iprop(∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗
                    regsOwnAt tid rbFinal -∗ exclMonAt tid none -∗
                    ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
                    BarrierTok γ (r + 1) i -∗ Q r i -∗
                    wpStop Program.pureMem stop tid ⊤ rb.x30) := wand_pure_elim hpres
              mt_apply (entails_cut hPost1_ent)
              mt_splitl [hPostE]; · mt_exact hPostE
              · mt_intro hPost1
                mt_specialize hPost1 with %savedStk
                have hPost2_ent :
                    iprop(⌜savedStk.length = 32⌝ -∗
                      regsOwnAt tid rbFinal -∗ exclMonAt tid none -∗
                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
                      BarrierTok γ (r + 1) i -∗ Q r i -∗
                      wpStop Program.pureMem stop tid ⊤ rb.x30) ⊢
                    iprop(regsOwnAt tid rbFinal -∗ exclMonAt tid none -∗
                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
                      BarrierTok γ (r + 1) i -∗ Q r i -∗
                      wpStop Program.pureMem stop tid ⊤ rb.x30) := wand_pure_elim hsavedLen
                mt_apply (entails_cut hPost2_ent)
                mt_splitl [hPost1]; · mt_exact hPost1
                · mt_intro hPost2
                  mt_specialize hPost2 with hRF hExF hStkF hTokE hQE
                  mt_exact hPost2
  -- Unpack Barrier
  mt_start as ⟨#hCode, ⟨#hMuCode, ⟨#hBar, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hTok, ⟨hPi, hPost⟩⟩⟩⟩⟩⟩⟩⟩⟩
  dsimp only [Barrier]
  mt_cases hBar as ⟨%hBarPure, ⟨hMuPred, hGenInv⟩⟩
  rcases hBarPure with ⟨_hdisj, hb_align, hb_va, hN_pos, hN_lt, hshift⟩
  have hgen_align : (b + 8#64).toNat % 4 = 0 := mod4_add_const hb_align (by decide)
  -- 1. Prologue (+0x00..+0x10)
  mt_apply (wpStop_barrierWait_prologue (r := ex) halign hbound_prol hsp16 hstk)
  mt_splitl []; · mt_apply hprol_cw; mt_exact hCode
  · mt_splitl []; · mt_exact hEr
    · mt_splitl [hR]; · mt_exact hR
      · mt_splitl [hEx]; · mt_exact hEx
        · mt_splitl [hStk]; · mt_exact hStk
          · mt_intro hR1 hEx1 hStk1
            -- 2. +0x10: bl mt_mutex_lock
            let rb1 : MachineRegs := { rb with sp := rb.sp - 32#64, x21 := rb.x0, x0 := rb.x0 + 12#64 }
            mt_apply (wpStop_bl_branchWord (dest := lockPc) (rb := rb1) ha10 hbrLock)
            mt_splitl []; · mt_apply hcw4; mt_exact hCode
            · mt_splitl []; · mt_exact hEr
              · mt_splitl [hR1]; · mt_exact hR1
                · mt_intro hLcLock hR2
                  let rb2 : MachineRegs := { rb1 with x30 := waitPc + 0x10#64 + 4#64 }
                  have hrb2_x0 : rb2.x0 = b + 12#64 := by simp [rb2, rb1, hx0]
                  mt_apply (h_lock (R := barrierMuRes b γ N P) (rbL := rb2) (exL := none) hrb2_x0)
                  mt_splitl []; · mt_exact hMuCode
                  · mt_splitl []; · mt_exact hMuPred
                    · mt_splitl []; · mt_exact hEr
                      · mt_splitl [hR2]; · mt_exact hR2
                        · mt_splitl [hEx1]; · mt_exact hEx1
                          · rw [show rb2.x30 = waitPc + 0x14#64 from bv64_add_add waitPc 0x10#64 4#64 0x14#64 rfl]
                            mt_intro %rb3 %hpres3 hR3 hEx3 hMuRes
                            -- Extract preserved callee regs from `hpres3`
                            rcases hpres3 with ⟨_, _, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp3⟩
                            have hrb3_x21 : rb3.x21 = b := by simpa [rb2, rb1, hx0] using h21
                            have hrb3_sp : rb3.sp = rb.sp - 32#64 := by simpa [rb2, rb1] using hsp3
                            have hrb3_22 : rb3.x22 = rb.x22 := by simpa [rb2, rb1] using h22
                            have hrb3_23 : rb3.x23 = rb.x23 := by simpa [rb2, rb1] using h23
                            have hrb3_24 : rb3.x24 = rb.x24 := by simpa [rb2, rb1] using h24
                            have hrb3_25 : rb3.x25 = rb.x25 := by simpa [rb2, rb1] using h25
                            have hrb3_26 : rb3.x26 = rb.x26 := by simpa [rb2, rb1] using h26
                            have hrb3_27 : rb3.x27 = rb.x27 := by simpa [rb2, rb1] using h27
                            have hrb3_28 : rb3.x28 = rb.x28 := by simpa [rb2, rb1] using h28
                            have hrb3_29 : rb3.x29 = rb.x29 := by simpa [rb2, rb1] using h29
                            -- 3. +0x14: add x19, x21, #0x8 (mints fresh £ 1!)
                            let rb4 : MachineRegs := { rb3 with x19 := b + 8#64 }
                            have hadd19 : evalPureWord? (waitPc + 0x14#64) 0x910022b3#32 rb3 =
                                some (waitPc + 0x18#64, rb4) := by
                              have hpc18 : waitPc + 0x14#64 + 4#64 = waitPc + 0x18#64 := bv64_add_add _ _ _ _ rfl
                              dsimp only [evalPureWord?]
                              rw [show Arm64.decode 0x910022b3#32 = some (.addSubImm .W64 .ADD .x19 .x21 8#12 false) by decide]
                              simp [rb4, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
                                AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
                                MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hrb3_x21,
                                MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc18]
                            have hrun_after_lock :
                                iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                      regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
                                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                      BarrierTok γ r i ∗ P r i ∗ barrierMuRes b γ N P ∗ Post) ⊢
                                  wpStop Program.pureMem stop tid ⊤ (waitPc + 0x14#64) := by
                              refine wpStop_step_run_lc (wpOneStep_evalPureWord ha14 hadd19)
                                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                      exclMonAt tid none ∗
                                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                      BarrierTok γ r i ∗ P r i ∗ barrierMuRes b γ N P ∗ Post))
                                (by mt_start as ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hR, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                    mt_frame; mt_apply hcw5; mt_exact hC) ?_
                              -- 4. +0x18: ldar w20, [x19] opening `barrierGenInv`
                              mt_start as ⟨hLc, ⟨hR4, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                              dsimp only [barrierMuRes]
                              mt_cases hM as ⟨hCntPt, ⟨%g, ⟨%arr, ⟨%hcard_lt, ⟨hArrPt, ⟨hGenF, ⟨hArrF, hPMask⟩⟩⟩⟩⟩⟩⟩
                              have hx19_4 : rb4.readReg64 .x19 = b + 8#64 := by
                                simp [rb4, MachineRegs.readReg64, MachineRegs.readGpr]
                              mt_apply (wpStop_step_inv_lc (I := barrierGenInv b γ N Q)
                                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                      regsOwnAt tid rb4 ∗ exclMonAt tid none ∗
                                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                      BarrierTok γ r i ∗ P r i ∗
                                      ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                      ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                      ownFragNat γ.genG g ∗
                                      bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                      bigSepMask N arr (P g) ∗ Post))
                                (coPset_sub_top N_gen.mask) .rfl ?_)
                              · mt_frame
                              · unfold barrierGenInv
                                refine exists_elim_sep_l fun curGen => exists_elim_sep_l fun st => ?_
                                refine wpOneStepModeStop_div_run_of_tot
                                  (wpOneStep_ldar32 (Extra := Extra) (v := BitVec.ofNat 32 curGen) (dq := .own 1) ha18
                                    (by decide : Arm64.decode 0x88dffe74#32 = some (.ldarStlr .W32 true .x19 .x20))
                                    (by decide) hx19_4 hgen_align)
                                  (R := iprop(⌜barrierPhaseWf N curGen st⌝ ∗
                                        ownAuthNat γ.genG curGen ∗
                                        bigSepFin N (fun j => ownAuthNat (γ.threadG j.val) (st j)) ∗
                                        bigSepFin N (fun j => ownAuthNat (γ.arrG j.val) (if st j = 2 * curGen + 1 then 1 else 0)) ∗
                                        (if curGen > 0 then
                                          bigSepMask N (fun j => decide (st j = 2 * curGen - 1)) (Q (curGen - 1))
                                         else iprop(emp)) ∗
                                        barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                        MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                        inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                        exclMonAt tid none ∗
                                        ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                        BarrierTok γ r i ∗ P r i ∗
                                        ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                        ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                        ownFragNat γ.genG g ∗
                                        bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                        bigSepMask N arr (P g) ∗ Post))
                                  ?_ ?_
                                · mt_start as ⟨⟨%hwf, ⟨hGPt, ⟨hGA, ⟨hTA, ⟨hAA, hQ⟩⟩⟩⟩⟩,
                                    ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hR4, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCntPt, ⟨hArrPt, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                  mt_splitl [hR4, hGPt]
                                  · mt_frame; mt_apply hcw6; mt_exact hC
                                  · mt_splitl []; · mt_pure; exact hwf
                                    · mt_frame
                                · rw [threadContOf_runnable, bv64_add_add waitPc 0x18#64 4#64 0x1c#64 rfl]
                                  mt_start as ⟨hLc1, ⟨⟨hR5, hGPt⟩, ⟨%hwf, ⟨hGA, ⟨hTA, ⟨hAA, ⟨hQ,
                                    ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCntPt, ⟨hArrPt, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                  -- Agree curGen = g, st i = 2 * r (=> curGen = r), and arr j = decide (st j = 2*r+1)
                                  mt_apply (pure_observe (ownAuthNat_frag_agree γ.genG curGen g))
                                  mt_splitl [hGA, hGF]; · mt_frame
                                  · mt_intro %hcg_g hGP; mt_cases hGP as ⟨hGA, hGF⟩
                                    mt_apply (entails_cut (authNatVec_focus_agree γ.threadG st i (2 * r)))
                                    mt_splitl [hTA, hT]; · unfold BarrierTok; mt_frame
                                    · mt_intro hTA_ag; mt_cases hTA_ag as ⟨%hsti, ⟨hTA, hT⟩⟩
                                      have hr_eq : curGen = r := by
                                        rcases hwf i with h1 | h2 | ⟨_, h3⟩ <;> omega
                                      subst hr_eq; subst hcg_g
                                      mt_apply (entails_cut (authNatVec_agree γ.arrG
                                        (fun j => if st j = 2 * curGen + 1 then 1 else 0)
                                        (fun j => if arr j then 1 else 0)))
                                      mt_splitl [hAA, hAF]; · mt_frame
                                      · mt_intro hAA_ag; mt_cases hAA_ag as ⟨%harr_eq, ⟨hAA, hAF⟩⟩
                                        have harri : arr i = false := by
                                          have hi := harr_eq i
                                          have hne : st i ≠ 2 * curGen + 1 := by omega
                                          simp only [hne, ↓reduceIte] at hi
                                          cases h : arr i
                                          · rfl
                                          · simp [h] at hi
                                        let rb5 : MachineRegs := rb4.writeReg .W32 .x20 ((BitVec.ofNat 32 curGen).zeroExtend 64)
                                        have hrb5_eq : rb5 = { rb4 with x20 := (BitVec.ofNat 32 curGen).zeroExtend 64 } := by
                                          simp [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
                                            ]
                                        have hrb5_x21 : rb5.x21 = b := by
                                          simpa [hrb5_eq, rb4] using hrb3_x21
                                        have hrb5_x19 : rb5.x19 = b + 8#64 := by
                                          simp [hrb5_eq, rb4]
                                        have hrb5_x20 : rb5.x20 = (BitVec.ofNat 32 curGen).zeroExtend 64 := by
                                          simp [hrb5_eq]
                                        -- Split on LAST ARRIVER vs NON-LAST ARRIVER
                                        by_cases hlast : cardBool N arr + 1 = N
                                        · -- ========== CASE A: LAST ARRIVER (cardBool N arr + 1 = N) ==========
                                          -- Close barrierGenInv unchanged for now (we update it at +0x38 stlr!)
                                          mt_modintro
                                          mt_splitl [hGPt, hGA, hTA, hAA, hQ]
                                          · mt_exists curGen, st; mt_splitl []; · mt_pure; exact hwf
                                            · mt_frame
                                          · -- 5A. +0x1c..+0x28: ldp / add / cmp / b.ne -> falls through to +0x2c!
                                            mt_apply (wpStop_barrierWait_check (N := N) (arrCnt := cardBool N arr)
                                              (r := none) ha1c hbound_chk hrb5_x21 hN_lt hcard_lt)
                                            mt_splitl []; · mt_apply hchk_cw; mt_exact hC
                                            · mt_splitl []; · mt_exact hE
                                              · mt_splitl [hR5]; · mt_exact hR5
                                                · mt_splitl [hEx]; · mt_exact hEx
                                                  · mt_splitl [hCntPt]; · mt_exact hCntPt
                                                    · mt_splitl [hArrPt]; · mt_exact hArrPt
                                                      · simp only [hlast, ↓reduceIte, bv64_add_add waitPc 0x1c#64 16#64 0x2c#64 rfl]
                                                        mt_intro %ps hR6 hEx6 hCntPt hArrPt
                                                        let rb6 := barrierCheckRegs rb5 N (cardBool N arr) ps
                                                        let rb7 : MachineRegs := rb6.writeReg .W32 .x8 ((BitVec.ofNat 32 (curGen + 1)).zeroExtend 64)
                                                        have hrb7_eq : rb7 = { rb6 with x8 := (BitVec.ofNat 32 (curGen + 1)).zeroExtend 64 } := by
                                                          simp [rb7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
                                                            ]
                                                        let rb8 : MachineRegs := { rb7 with x0 := b + 12#64 }
                                                        have hadd_g : evalPureWord? (waitPc + 0x2c#64) 0x11000688#32 rb6 =
                                                            some (waitPc + 0x30#64, rb7) := by
                                                          have hpc30 : waitPc + 0x2c#64 + 4#64 = waitPc + 0x30#64 := bv64_add_add _ _ _ _ rfl
                                                          have hx20_6 : (rb6.readReg64 .x20).truncate 32 = BitVec.ofNat 32 curGen := by
                                                            simp only [rb6, MachineRegs.readReg64,
                                                              MachineRegs.readGpr, hrb5_x20]; exact bv32_trunc_zeroExtend _
                                                          have hsucc32 : BitVec.ofNat 32 curGen + 1#32 = BitVec.ofNat 32 (curGen + 1) := by bv_omega
                                                          dsimp only [evalPureWord?]
                                                          rw [show Arm64.decode 0x11000688#32 = some (.addSubImm .W32 .ADD .x8 .x20 1#12 false) by decide]
                                                          simp [rb7, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
                                                            AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
                                                            MachineRegs.readReg, MachineRegs.readReg32,
                                                            hx20_6, hsucc32, hpc30]
                                                        have hadd_mu : evalPureWord? (waitPc + 0x30#64) 0x910032a0#32 rb7 =
                                                            some (waitPc + 0x34#64, rb8) := by
                                                          have hpc34 : waitPc + 0x30#64 + 4#64 = waitPc + 0x34#64 := bv64_add_add _ _ _ _ rfl
                                                          have hx21_7 : rb7.readReg64 .x21 = b := by
                                                            simpa [hrb7_eq, rb6, barrierCheckRegs,
                                                              MachineRegs.readReg64, MachineRegs.readGpr] using hrb5_x21
                                                          dsimp only [evalPureWord?]
                                                          rw [show Arm64.decode 0x910032a0#32 = some (.addSubImm .W64 .ADD .x0 .x21 12#12 false) by decide]
                                                          simp [rb8, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
                                                            AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
                                                            MachineRegs.readReg, hx21_7, hpc34,
                                                            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
                                                        have hea_arr : rb8.readReg64 .x21 + 4#64 = b + 4#64 := by
                                                          have hx21_8 : rb8.readReg64 .x21 = b := by
                                                            simpa [rb8, hrb7_eq, rb6, barrierCheckRegs,
                                                              MachineRegs.readReg64, MachineRegs.readGpr] using hrb5_x21
                                                          rw [hx21_8]
                                                        have hx19_8 : rb8.readReg64 .x19 = b + 8#64 := by
                                                          simpa [rb8, hrb7_eq, rb6, barrierCheckRegs,
                                                            MachineRegs.readReg64, MachineRegs.readGpr] using hrb5_x19
                                                        have hw8_8 : (rb8.readReg64 .x8).truncate 32 = BitVec.ofNat 32 (curGen + 1) := by
                                                          simp [rb8, hrb7_eq, MachineRegs.readReg64, MachineRegs.readGpr,
                                                            ]
                                                        have hall_other : ∀ j : Fin N, j ≠ i → arr j = true :=
                                                          (cardBool_insert_eq_iff harri).mp hlast
                                                        -- Assemble all N pre-resources `bigSepFin N (P curGen)` and apply `hshift curGen`!
                                                        have hPfull : iprop(P curGen i ∗ bigSepMask N arr (P curGen)) ⊢
                                                            bigSepFin N (P curGen) := by
                                                          refine (bigSepMask_insert (P curGen) i harri).mp.trans ?_
                                                          have htr : ∀ j : Fin N, (if j = i then true else arr j) = true := by
                                                            intro j; by_cases hji : j = i
                                                            · simp [hji]
                                                            · simp [hji, hall_other j hji]
                                                          rw [bigSepMask_congr_mask (P curGen) htr]
                                                          exact (bigSepMask_true N (P curGen)).mp
                                                        have hshift_top : iprop(P curGen i ∗ bigSepMask N arr (P curGen)) ⊢
                                                            iprop(|={⊤}=> Q curGen i ∗ bigSepMask N (fun j => decide (j ≠ i)) (Q curGen)) := by
                                                          refine hPfull.trans ((hshift curGen).trans ?_)
                                                          refine (fupd_mask_mono_bi (coPset_sub_top _)).trans ?_
                                                          exact Iris.fupd_mono (bigSepFin_extract_mask (Q curGen) i).mp
                                                        -- Run +0x2c (add w8), +0x30 (add x0), +0x34 (str wzr), fupd `hshift_top`, +0x38 (stlr w8)!
                                                        have hfast :
                                                            iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                  regsOwnAt tid rb6 ∗ exclMonAt tid none ∗
                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗
                                                                  P curGen i ∗ ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  bigSepMask N arr (P curGen) ∗ Post) ⊢
                                                              wpStop Program.pureMem stop tid ⊤ (waitPc + 0x2c#64) := by
                                                          refine wpStop_step_run_lc (wpOneStep_evalPureWord ha2c hadd_g)
                                                            (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                  exclMonAt tid none ∗ ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗ P curGen i ∗
                                                                  ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  bigSepMask N arr (P curGen) ∗ Post))
                                                            (by mt_start as ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hR, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hArr, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                mt_frame; mt_apply hcw11; mt_exact hC) ?_
                                                          refine wpStop_step_run_lc (wpOneStep_evalPureWord ha30 hadd_mu)
                                                            (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                  exclMonAt tid none ∗ ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗ P curGen i ∗
                                                                  ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  bigSepMask N arr (P curGen) ∗ Post))
                                                            (by mt_start as ⟨_, ⟨hR, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hArr, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                mt_frame; mt_apply hcw12; mt_exact hC) ?_
                                                          refine wpStop_step_run_lc
                                                            (wpOneStep_str32 (Extra := Extra) (old := BitVec.ofNat 32 (cardBool N arr))
                                                              (r := none) ha34
                                                              (by decide : Arm64.decode 0xb90006bf#32 = some (.str .W32 .xzr (.Offset .x21 4#64)))
                                                              (by decide) hea_arr)
                                                            (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗ P curGen i ∗
                                                                  ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  bigSepMask N arr (P curGen) ∗ Post))
                                                            (by mt_start as ⟨_, ⟨hR, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hArr, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                mt_frame; mt_apply hcw13; mt_exact hC) ?_
                                                          rw [bv64_add_add waitPc 0x34#64 4#64 0x38#64 rfl]
                                                          have hxzr32' : (rb8.readReg64 .xzr).truncate 32 = 0#32 := rfl
                                                          rw [hxzr32']
                                                          -- Run view shift `hshift_top` at mask ⊤!
                                                          refine wpStop_fupd_step hshift_top
                                                            (R := iprop((£ 1 : MtIPropFor Extra) ∗
                                                                  regsOwnAt tid rb8 ∗ ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
                                                                  exclMonAt tid none ∗
                                                                  barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗
                                                                  ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  Post))
                                                            (by mt_start as ⟨hLc2, ⟨⟨hR, ⟨hArr, hEx⟩⟩, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                mt_frame) ?_
                                                          -- +0x38: stlr w8, [x19] opening `barrierGenInv`, advancing curGen -> curGen + 1!
                                                          mt_start as ⟨⟨hQi, hQothers⟩, ⟨hLc2, ⟨hR8, ⟨hArr0, ⟨hEx8,
                                                            ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hS, ⟨hT, ⟨hCnt, ⟨hGF, ⟨hAF, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                          mt_apply (wpStop_step_inv_lc (I := barrierGenInv b γ N Q)
                                                            (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                  MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                  erasedTrace ∗ regsOwnAt tid rb8 ∗ exclMonAt tid none ∗
                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                  ownFragNat (γ.threadG i.val) (2 * curGen) ∗
                                                                  ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                  ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
                                                                  ownFragNat γ.genG curGen ∗
                                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                  Q curGen i ∗
                                                                  bigSepMask N (fun j => decide (j ≠ i)) (Q curGen) ∗ Post))
                                                            (coPset_sub_top N_gen.mask) .rfl ?_)
                                                          · mt_frame
                                                          · unfold barrierGenInv
                                                            refine exists_elim_sep_l fun curGen2 => exists_elim_sep_l fun st2 => ?_
                                                            refine wpOneStepModeStop_div_run_of_tot
                                                              (wpOneStep_stlr32 (Extra := Extra) (old := BitVec.ofNat 32 curGen2)
                                                                (r := none) ha38
                                                                (by decide : Arm64.decode 0x889ffe68#32 = some (.ldarStlr .W32 false .x19 .x8))
                                                                (by decide) hx19_8 hgen_align)
                                                              (R := iprop(⌜barrierPhaseWf N curGen2 st2⌝ ∗
                                                                    ownAuthNat γ.genG curGen2 ∗
                                                                    bigSepFin N (fun j => ownAuthNat (γ.threadG j.val) (st2 j)) ∗
                                                                    bigSepFin N (fun j => ownAuthNat (γ.arrG j.val) (if st2 j = 2 * curGen2 + 1 then 1 else 0)) ∗
                                                                    (if curGen2 > 0 then
                                                                      bigSepMask N (fun j => decide (st2 j = 2 * curGen2 - 1)) (Q (curGen2 - 1))
                                                                     else iprop(emp)) ∗
                                                                    barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                    MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                    erasedTrace ∗ ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                    ownFragNat (γ.threadG i.val) (2 * curGen) ∗
                                                                    ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                    ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
                                                                    ownFragNat γ.genG curGen ∗
                                                                    bigSepFin N (fun j => ownFragNat (γ.arrG j.val) (if arr j then 1 else 0)) ∗
                                                                    Q curGen i ∗
                                                                    bigSepMask N (fun j => decide (j ≠ i)) (Q curGen) ∗ Post))
                                                              ?_ ?_
                                                            · mt_start as ⟨⟨%hwf2, ⟨hGPt2, ⟨hGA2, ⟨hTA2, ⟨hAA2, hQ2⟩⟩⟩⟩⟩,
                                                                ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hE, ⟨hR8, ⟨hEx8, ⟨hS, ⟨hT, ⟨hCnt, ⟨hArr0, ⟨hGF, ⟨hAF, ⟨hQi, ⟨hQoth, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                              mt_splitl [hR8, hGPt2, hEx8]
                                                              · mt_frame; mt_apply hcw14; mt_exact hC
                                                              · mt_splitl []; · mt_pure; exact hwf2
                                                                · mt_frame
                                                            · rw [threadContOf_runnable, bv64_add_add waitPc 0x38#64 4#64 0x3c#64 rfl, hw8_8]
                                                              mt_start as ⟨_, ⟨⟨hR8, ⟨hGPt2, hEx8⟩⟩, ⟨%hwf2, ⟨hGA2, ⟨hTA2, ⟨hAA2, ⟨_hQ2,
                                                                ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hE, ⟨hS, ⟨hT, ⟨hCnt, ⟨hArr0, ⟨hGF, ⟨hAF, ⟨hQi, ⟨hQoth, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                              -- Agree curGen2 = curGen, ∀ j ≠ i, st2 j = 2 * curGen + 1
                                                              mt_apply (pure_observe (ownAuthNat_frag_agree γ.genG curGen2 curGen))
                                                              mt_splitl [hGA2, hGF]; · mt_frame
                                                              · mt_intro %hcg2 hGP2; mt_cases hGP2 as ⟨hGA2, hGF⟩
                                                                subst hcg2
                                                                mt_apply (entails_cut (authNatVec_agree γ.arrG
                                                                  (fun j => if st2 j = 2 * curGen2 + 1 then 1 else 0)
                                                                  (fun j => if arr j then 1 else 0)))
                                                                mt_splitl [hAA2, hAF]; · mt_frame
                                                                · mt_intro hAA2_ag; mt_cases hAA2_ag as ⟨%harr2_eq, ⟨hAA2, hAF⟩⟩
                                                                  -- Update γ.genG: curGen2 -> curGen2 + 1
                                                                  mt_apply (entails_cut ((ownAuthNat_frag_update γ.genG curGen2 curGen2 (curGen2 + 1)).trans
                                                                    (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
                                                                  mt_splitl [hGA2, hGF]; · mt_frame
                                                                  · mt_intro hMG; mt_mod hMG as hGP'; mt_cases hGP' as ⟨hGA', hGF'⟩
                                                                    -- Update γ.threadG i: 2 * curGen2 -> 2 * (curGen2 + 1)
                                                                    mt_apply (entails_cut ((authNatVec_update_one γ.threadG st2 i (2 * curGen2) (2 * (curGen2 + 1))).trans
                                                                      (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
                                                                    mt_splitl [hTA2, hT]; · mt_frame
                                                                    · mt_intro hMT; mt_mod hMT as hTP'; mt_cases hTP' as ⟨_, ⟨hTA', hT'⟩⟩
                                                                      -- Reset all γ.arrG j -> 0
                                                                      mt_apply (entails_cut ((authNatVec_update_all γ.arrG
                                                                        (fun j => if st2 j = 2 * curGen2 + 1 then 1 else 0)
                                                                        (fun j => if arr j then 1 else 0)
                                                                        (fun _ => 0)).trans (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
                                                                      mt_splitl [hAA2, hAF]; · mt_frame
                                                                      · mt_intro hMA; mt_mod hMA as hAP'; mt_cases hAP' as ⟨hAA', hAF'⟩
                                                                        let st' : Fin N → Nat := fun j => if j = i then 2 * (curGen2 + 1) else st2 j
                                                                        have hst2_other : ∀ j : Fin N, j ≠ i → st2 j = 2 * curGen2 + 1 := by
                                                                          intro j hne
                                                                          have hj := harr2_eq j
                                                                          rw [hall_other j hne] at hj
                                                                          simp only [↓reduceIte] at hj
                                                                          by_cases hst : st2 j = 2 * curGen2 + 1
                                                                          · exact hst
                                                                          · simp [hst] at hj
                                                                        have hwf' : barrierPhaseWf N (curGen2 + 1) st' := by
                                                                          intro j
                                                                          by_cases hji : j = i
                                                                          · subst hji; exact Or.inl (by simp [st'])
                                                                          · right; right
                                                                            exact ⟨Nat.succ_pos curGen2, by simp [st', hji, hst2_other j hji]; omega⟩
                                                                        have harr_zero :
                                                                            bigSepFin (Extra := Extra) N (fun j => ownAuthNat (γ.arrG j.val) 0) =
                                                                            bigSepFin N (fun j => ownAuthNat (γ.arrG j.val)
                                                                              (if st' j = 2 * (curGen2 + 1) + 1 then 1 else 0)) := by
                                                                          congr 1; funext j
                                                                          by_cases hji : j = i
                                                                          · subst hji; simp [st']
                                                                          · have hne : st' j ≠ 2 * (curGen2 + 1) + 1 := by
                                                                              simp [st', hji, hst2_other j hji]; omega
                                                                            simp [hne]
                                                                        have hq_eq :
                                                                            bigSepMask (Extra := Extra) N (fun j => decide (j ≠ i)) (Q curGen2) =
                                                                            bigSepMask N (fun j => decide (st' j = 2 * (curGen2 + 1) - 1)) (Q curGen2) :=
                                                                          bigSepMask_congr_mask (Q curGen2) fun j => by
                                                                            by_cases hji : j = i
                                                                            · rw [hji]
                                                                              have hne : st' i ≠ 2 * (curGen2 + 1) - 1 := by simp [st']; omega
                                                                              simp [hne]
                                                                            · have heq : st' j = 2 * (curGen2 + 1) - 1 := by
                                                                                simp [st', hji, hst2_other j hji]; omega
                                                                              simp [hji, heq]
                                                                        mt_modintro
                                                                        mt_splitl [hGPt2, hGA', hTA', hAA', hQoth]
                                                                        · mt_exists (curGen2 + 1), st'
                                                                          mt_splitl []; · mt_pure; exact hwf'
                                                                          · mt_splitl [hGPt2]; · mt_exact hGPt2
                                                                            · mt_splitl [hGA']; · mt_exact hGA'
                                                                              · mt_splitl [hTA']; · mt_exact hTA'
                                                                                · mt_splitl [hAA']
                                                                                  · rw [← harr_zero]; mt_exact hAA'
                                                                                  · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
                                                                                    rw [← hq_eq]; mt_exact hQoth
                                                                        · -- Repack `barrierMuRes` for `(curGen2 + 1, fun _ => false)`, unlock mutex, futex_wake, epilogue!
                                                                          have hmu_repack :
                                                                              iprop(ptsTo32 (Extra := Extra) b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                                    ptsTo32 (b + 4#64) (.own 1) 0#32 ∗
                                                                                    ownFragNat γ.genG (curGen2 + 1) ∗
                                                                                    bigSepFin N (fun j => ownFragNat (γ.arrG j.val) 0)) ⊢
                                                                                barrierMuRes b γ N P := by
                                                                            unfold barrierMuRes
                                                                            mt_start as ⟨hC0, ⟨hA0, ⟨hG0, hAF0⟩⟩⟩
                                                                            mt_splitl [hC0]; · mt_exact hC0
                                                                            · mt_exists (curGen2 + 1), (fun _ => false)
                                                                              rw [cardBool_false]
                                                                              mt_splitl []; · mt_pure; exact hN_pos
                                                                              · mt_splitl [hA0]; · mt_exact hA0
                                                                                · mt_splitl [hG0]; · mt_exact hG0
                                                                                  · mt_splitl [hAF0]
                                                                                    · simp only [Bool.false_eq_true, ↓reduceIte]; mt_exact hAF0
                                                                                    · mt_apply (bigSepMask_false N (P (curGen2 + 1))).mpr; mt_frame
                                                                          -- +0x3c: bl mt_mutex_unlock
                                                                          mt_apply (wpStop_bl_branchWord (dest := unlockPc) (rb := rb8) ha3c hbrUnl1)
                                                                          mt_splitl []; · mt_apply hcw15; mt_exact hC
                                                                          · mt_splitl []; · mt_exact hE
                                                                            · mt_splitl [hR8]; · mt_exact hR8
                                                                              · mt_intro hLcUnl1 hR9
                                                                                let rb9 : MachineRegs := { rb8 with x30 := waitPc + 0x3c#64 + 4#64 }
                                                                                have hrb9_x0 : rb9.x0 = b + 12#64 := rfl
                                                                                mt_apply (h_unlock (R := barrierMuRes b γ N P) (rbU := rb9) (exU := none) hrb9_x0)
                                                                                mt_splitl []; · mt_exact hMC
                                                                                · mt_splitl []; · mt_exact hMP
                                                                                  · mt_splitl []; · mt_exact hE
                                                                                    · mt_splitl [hR9]; · mt_exact hR9
                                                                                      · mt_splitl [hEx8]; · mt_exact hEx8
                                                                                        · mt_splitl [hCnt, hArr0, hGF', hAF']
                                                                                          · mt_apply hmu_repack; mt_frame
                                                                                          · rw [show rb9.x30 = waitPc + 0x40#64 from bv64_add_add waitPc 0x3c#64 4#64 0x40#64 rfl]
                                                                                            mt_intro hR10 hEx10
                                                                                            -- +0x40..+0x50: mov×4 + svc #0 (FUTEX_WAKE_PRIVATE)
                                                                                            have hrb9_x19 : rb9.x19 = b + 8#64 := by
                                                                                              simpa [rb9, rb8, hrb7_eq, rb6, barrierCheckRegs] using hrb5_x19
                                                                                            let rb13 : MachineRegs := futexWakeSetupRegs rb9 (b + 8#64)
                                                                                            mt_apply (wpStop_futex_wake_setup (pc := waitPc + 0x40#64) ha40 hrb9_x19)
                                                                                            mt_splitl []; · mt_apply hcw16; mt_exact hC
                                                                                            · mt_splitl []; · rw [bv64_add_add waitPc 0x40#64 4#64 0x44#64 rfl]; mt_apply hcw17; mt_exact hC
                                                                                              · mt_splitl []; · rw [bv64_add_add waitPc 0x40#64 8#64 0x48#64 rfl]; mt_apply hcw18; mt_exact hC
                                                                                                · mt_splitl []; · rw [bv64_add_add waitPc 0x40#64 12#64 0x4c#64 rfl]; mt_apply hcw19; mt_exact hC
                                                                                                  · mt_splitl []; · mt_exact hE
                                                                                                    · mt_splitl [hR10]; · mt_exact hR10
                                                                                                      · rw [bv64_add_add waitPc 0x40#64 16#64 0x50#64 rfl]
                                                                                                        mt_intro hR13
                                                                                                        have hrun_wake :
                                                                                                            iprop(barrierWaitCode waitPc lockPc unlockPc ∗ erasedTrace ∗
                                                                                                                  regsOwnAt tid rb13 ∗ exclMonAt tid none ∗
                                                                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                                                                  ownFragNat (γ.threadG i.val) (2 * (curGen2 + 1)) ∗
                                                                                                                  Q curGen2 i ∗ Post) ⊢
                                                                                                              wpStop Program.pureMem stop tid ⊤ (waitPc + 0x50#64) := by
                                                                                                          refine wpStop_step_run_lc
                                                                                                            (wpOneStep_futex_wake_private (Extra := Extra) (uaddr := b + 8#64) (rb := rb13)
                                                                                                              rfl ha50 rfl (by simp [rb13, FUTEX_WAKE_PRIVATE]) rfl hgen_align hb_va)
                                                                                                            (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ erasedTrace ∗
                                                                                                                  exclMonAt tid none ∗ ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                                                                  ownFragNat (γ.threadG i.val) (2 * (curGen2 + 1)) ∗
                                                                                                                  Q curGen2 i ∗ Post))
                                                                                                            (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hS, ⟨hT, ⟨hQ, hPo⟩⟩⟩⟩⟩⟩⟩
                                                                                                                mt_frame; mt_apply hcw20; mt_exact hC) ?_
                                                                                                          rw [bv64_add_add waitPc 0x50#64 4#64 0x54#64 rfl]
                                                                                                          mt_start as ⟨_, ⟨⟨%nw, ⟨_, hRw⟩⟩, ⟨#hC, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hQ, hPo⟩⟩⟩⟩⟩⟩⟩⟩
                                                                                                          mt_apply (hEpil { rb13 with x0 := BitVec.ofNat 64 nw }
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_sp)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_22)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_23)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_24)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_25)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_26)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_27)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_28)
                                                                                                            (by simpa [rb13, futexWakeSetupRegs, rb9, rb8, hrb7_eq, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_29))
                                                                                                          mt_frame
                                                                                                        mt_apply hrun_wake; mt_frame
                                                        mt_apply hfast; mt_frame
                                        · -- ========== CASE B: NON-LAST ARRIVER (cardBool N arr + 1 < N) ==========
                                          -- Transition thread i from `2 * curGen` to `2 * curGen + 1` and `arrG i` from 0 to 1!
                                          mt_apply (entails_cut ((authNatVec_update_one γ.threadG st i (2 * curGen) (2 * curGen + 1)).trans
                                            (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
                                          mt_splitl [hTA, hT]; · mt_frame
                                          · mt_intro hMT; mt_mod hMT as hTP'; mt_cases hTP' as ⟨_, ⟨hTA', hT'⟩⟩
                                            mt_apply (entails_cut ((authNatVec_update_pair γ.arrG
                                              (fun j => if st j = 2 * curGen + 1 then 1 else 0)
                                              (fun j => if arr j then 1 else 0) i 1).trans
                                              (bupd_fupd_bi (E := ⊤ \ N_gen.mask))))
                                            mt_splitl [hAA, hAF]; · mt_frame
                                            · mt_intro hMA; mt_mod hMA as hAP'; mt_cases hAP' as ⟨hAA', hAF'⟩
                                              let st' : Fin N → Nat := fun j => if j = i then 2 * curGen + 1 else st j
                                              let arr' : Fin N → Bool := fun j => if j = i then true else arr j
                                              have hwf' : barrierPhaseWf N curGen st' := by
                                                intro j
                                                by_cases hji : j = i
                                                · subst hji; exact Or.inr (Or.inl (by simp [st']))
                                                · simp only [st', hji, ↓reduceIte]; exact hwf j
                                              have hAA_eq :
                                                  bigSepFin (Extra := Extra) N (fun j => ownAuthNat (γ.arrG j.val)
                                                    (if j = i then 1 else if st j = 2 * curGen + 1 then 1 else 0)) =
                                                  bigSepFin N (fun j => ownAuthNat (γ.arrG j.val)
                                                    (if st' j = 2 * curGen + 1 then 1 else 0)) := by
                                                congr 1; funext j
                                                by_cases hji : j = i
                                                · subst hji; simp [st']
                                                · simp [st', hji]
                                              have hAF_eq :
                                                  bigSepFin (Extra := Extra) N (fun j => ownFragNat (γ.arrG j.val)
                                                    (if j = i then 1 else if arr j then 1 else 0)) =
                                                  bigSepFin N (fun j => ownFragNat (γ.arrG j.val)
                                                    (if arr' j then 1 else 0)) := by
                                                congr 1; funext j
                                                by_cases hji : j = i
                                                · subst hji; simp [arr']
                                                · simp [arr', hji]
                                              have hQ_eq :
                                                  (if curGen > 0 then
                                                    bigSepMask (Extra := Extra) N (fun j => decide (st j = 2 * curGen - 1)) (Q (curGen - 1))
                                                   else iprop(emp)) =
                                                  (if curGen > 0 then
                                                    bigSepMask N (fun j => decide (st' j = 2 * curGen - 1)) (Q (curGen - 1))
                                                   else iprop(emp)) := by
                                                split
                                                · exact bigSepMask_congr_mask (Q (curGen - 1)) fun j => by
                                                    by_cases hji : j = i
                                                    · rw [hji]
                                                      have h1 : st i ≠ 2 * curGen - 1 := by omega
                                                      have h2 : st' i ≠ 2 * curGen - 1 := by simp [st']; omega
                                                      simp [h1, h2]
                                                    · simp [st', hji]
                                                · rfl
                                              mt_modintro
                                              mt_splitl [hGPt, hGA, hTA', hAA', hQ]
                                              · mt_exists curGen, st'
                                                mt_splitl []; · mt_pure; exact hwf'
                                                · mt_splitl [hGPt]; · mt_exact hGPt
                                                  · mt_splitl [hGA]; · mt_exact hGA
                                                    · mt_splitl [hTA']; · mt_exact hTA'
                                                      · mt_splitl [hAA']
                                                        · rw [← hAA_eq]; mt_exact hAA'
                                                        · rw [← hQ_eq]; mt_exact hQ
                                              · -- 5B. +0x1c..+0x28: ldp / add / cmp / b.ne -> branches to +0x60!
                                                mt_apply (wpStop_barrierWait_check (N := N) (arrCnt := cardBool N arr)
                                                  (r := none) ha1c hbound_chk hrb5_x21 hN_lt hcard_lt)
                                                mt_splitl []; · mt_apply hchk_cw; mt_exact hC
                                                · mt_splitl []; · mt_exact hE
                                                  · mt_splitl [hR5]; · mt_exact hR5
                                                    · mt_splitl [hEx]; · mt_exact hEx
                                                      · mt_splitl [hCntPt]; · mt_exact hCntPt
                                                        · mt_splitl [hArrPt]; · mt_exact hArrPt
                                                          · simp only [hlast, ↓reduceIte, bv64_add_add waitPc 0x1c#64 68#64 0x60#64 rfl]
                                                            mt_intro %ps hR6 hEx6 hCntPt hArrPt
                                                            let rb6 := barrierCheckRegs rb5 N (cardBool N arr) ps
                                                            let rb7 : MachineRegs := { rb6 with x0 := b + 12#64 }
                                                            have hadd_mu : evalPureWord? (waitPc + 0x60#64) 0x910032a0#32 rb6 =
                                                                some (waitPc + 0x64#64, rb7) := by
                                                              have hpc64 : waitPc + 0x60#64 + 4#64 = waitPc + 0x64#64 := bv64_add_add _ _ _ _ rfl
                                                              have hx21_6 : rb6.readReg64 .x21 = b := by
                                                                simpa [rb6, barrierCheckRegs, MachineRegs.readReg64, MachineRegs.readGpr] using hrb5_x21
                                                              dsimp only [evalPureWord?]
                                                              rw [show Arm64.decode 0x910032a0#32 = some (.addSubImm .W64 .ADD .x0 .x21 12#12 false) by decide]
                                                              simp [rb7, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
                                                                AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
                                                                MachineRegs.readReg, hx21_6, hpc64,
                                                                MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
                                                            have hea_arr : rb7.readReg64 .x21 + 4#64 = b + 4#64 := by
                                                              have hx21_7 : rb7.readReg64 .x21 = b := by
                                                                simpa [rb7, rb6, barrierCheckRegs, MachineRegs.readReg64, MachineRegs.readGpr] using hrb5_x21
                                                              rw [hx21_7]
                                                            have hw8_7 : (rb7.readReg64 .x8).truncate 32 = BitVec.ofNat 32 (cardBool N arr') := by
                                                              have hcard' : cardBool N arr' = cardBool N arr + 1 := cardBool_set_true N arr i harri
                                                              rw [hcard']
                                                              simp [rb7, rb6, MachineRegs.readReg64, MachineRegs.readGpr]
                                                            have hcard'_lt : cardBool N arr' < N := by
                                                              have hcard' : cardBool N arr' = cardBool N arr + 1 := cardBool_set_true N arr i harri
                                                              omega
                                                            have hslow :
                                                                iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                      regsOwnAt tid rb6 ∗ exclMonAt tid none ∗
                                                                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                      ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗
                                                                      P curGen i ∗ ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                      ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                                                      ownFragNat γ.genG curGen ∗
                                                                      bigSepFin N (fun j => ownFragNat (γ.arrG j.val)
                                                                        (if j = i then 1 else if arr j then 1 else 0)) ∗
                                                                      bigSepMask N arr (P curGen) ∗ Post) ⊢
                                                                  wpStop Program.pureMem stop tid ⊤ (waitPc + 0x60#64) := by
                                                              -- +0x60: add x0, x21, #0xc
                                                              refine wpStop_step_run_lc (wpOneStep_evalPureWord ha60 hadd_mu)
                                                                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                      exclMonAt tid none ∗ ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                      ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗ P curGen i ∗
                                                                      ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                      ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr)) ∗
                                                                      ownFragNat γ.genG curGen ∗
                                                                      bigSepFin N (fun j => ownFragNat (γ.arrG j.val)
                                                                        (if j = i then 1 else if arr j then 1 else 0)) ∗
                                                                      bigSepMask N arr (P curGen) ∗ Post))
                                                                (by mt_start as ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hR, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hArr, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                    mt_frame; mt_apply hcw24; mt_exact hC) ?_
                                                              -- +0x64: str w8, [x21, #0x4]
                                                              refine wpStop_step_run_lc
                                                                (wpOneStep_str32 (Extra := Extra) (old := BitVec.ofNat 32 (cardBool N arr))
                                                                  (r := none) ha64
                                                                  (by decide : Arm64.decode 0xb90006a8#32 = some (.str .W32 .x8 (.Offset .x21 4#64)))
                                                                  (by decide) hea_arr)
                                                                (R := iprop(barrierWaitCode waitPc lockPc unlockPc ∗ MutexCode ∗
                                                                      MutexPred N_mu (b + 12#64) (barrierMuRes b γ N P) ∗
                                                                      inv N_gen.mask (barrierGenInv b γ N Q) ∗ erasedTrace ∗
                                                                      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
                                                                      ownFragNat (γ.threadG i.val) (2 * curGen + 1) ∗ P curGen i ∗
                                                                      ptsTo32 b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                      ownFragNat γ.genG curGen ∗
                                                                      bigSepFin N (fun j => ownFragNat (γ.arrG j.val)
                                                                        (if j = i then 1 else if arr j then 1 else 0)) ∗
                                                                      bigSepMask N arr (P curGen) ∗ Post))
                                                                (by mt_start as ⟨_, ⟨hR, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hEx, ⟨hS, ⟨hT, ⟨hP, ⟨hCnt, ⟨hArr, ⟨hGF, ⟨hAF, ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                                    mt_frame; mt_apply hcw25; mt_exact hC) ?_
                                                              rw [bv64_add_add waitPc 0x64#64 4#64 0x68#64 rfl, hw8_7]
                                                              mt_start as ⟨_, ⟨⟨hR7, ⟨hArrPt', hEx7⟩⟩, ⟨#hC, ⟨#hMC, ⟨#hMP, ⟨#hGI, ⟨#hE, ⟨hS, ⟨hT', ⟨hP, ⟨hCnt, ⟨hGF, ⟨hAF', ⟨hPM, hPo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
                                                              -- Repack `barrierMuRes` with `(curGen, arr')`
                                                              have hmu_repack :
                                                                  iprop(ptsTo32 (Extra := Extra) b (.own 1) (BitVec.ofNat 32 N) ∗
                                                                        ptsTo32 (b + 4#64) (.own 1) (BitVec.ofNat 32 (cardBool N arr')) ∗
                                                                        ownFragNat γ.genG curGen ∗
                                                                        bigSepFin N (fun j => ownFragNat (γ.arrG j.val)
                                                                          (if j = i then 1 else if arr j then 1 else 0)) ∗
                                                                        P curGen i ∗ bigSepMask N arr (P curGen)) ⊢
                                                                    barrierMuRes b γ N P := by
                                                                unfold barrierMuRes
                                                                mt_start as ⟨hC0, ⟨hA0, ⟨hG0, ⟨hAF0, ⟨hP0, hPM0⟩⟩⟩⟩⟩
                                                                mt_splitl [hC0]; · mt_exact hC0
                                                                · mt_exists curGen, arr'
                                                                  mt_splitl []; · mt_pure; exact hcard'_lt
                                                                  · mt_splitl [hA0]; · mt_exact hA0
                                                                    · mt_splitl [hG0]; · mt_exact hG0
                                                                      · mt_splitl [hAF0]
                                                                        · rw [← hAF_eq]; mt_exact hAF0
                                                                        · mt_apply (bigSepMask_insert (P curGen) i harri).mp
                                                                          mt_frame
                                                              -- +0x68: bl mt_mutex_unlock (mints £ 1 for the wait loop!)
                                                              mt_apply (wpStop_bl_branchWord (dest := unlockPc) (rb := rb7) ha68 hbrUnl2)
                                                              mt_splitl []; · mt_apply hcw26; mt_exact hC
                                                              · mt_splitl []; · mt_exact hE
                                                                · mt_splitl [hR7]; · mt_exact hR7
                                                                  · mt_intro hLcLoop hR8
                                                                    let rb8 : MachineRegs := { rb7 with x30 := waitPc + 0x68#64 + 4#64 }
                                                                    have hrb8_x0 : rb8.x0 = b + 12#64 := rfl
                                                                    mt_apply (h_unlock (R := barrierMuRes b γ N P) (rbU := rb8) (exU := none) hrb8_x0)
                                                                    mt_splitl []; · mt_exact hMC
                                                                    · mt_splitl []; · mt_exact hMP
                                                                      · mt_splitl []; · mt_exact hE
                                                                        · mt_splitl [hR8]; · mt_exact hR8
                                                                          · mt_splitl [hEx7]; · mt_exact hEx7
                                                                            · mt_splitl [hCnt, hArrPt', hGF, hAF', hP, hPM]
                                                                              · mt_apply hmu_repack; mt_frame
                                                                              · rw [show rb8.x30 = waitPc + 0x6c#64 from bv64_add_add waitPc 0x68#64 4#64 0x6c#64 rfl]
                                                                                mt_intro hR9 hEx9
                                                                                -- Enter the wait loop at +0x6c!
                                                                                have hreg_loop : barrierLoopRegOk b rb.sp curGen rb rb8 := by
                                                                                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs] using hrb5_x19
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs] using hrb5_x20
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_sp
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_22
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_23
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_24
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_25
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_26
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_27
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_28
                                                                                  · simpa [rb8, rb7, rb6, barrierCheckRegs, hrb5_eq, rb4] using hrb3_29
                                                                                let Kloop : MtIPropFor Extra := iprop(
                                                                                  exclMonAt tid none ∗
                                                                                  ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗ Post)
                                                                                mt_apply (wpStop_barrierWait_loop (N_gen := N_gen) (lockPc := lockPc) (unlockPc := unlockPc)
                                                                                  (γ := γ) (i := i) (Q := Q) (K := Kloop) (rb0 := rb) (rbL := rb8)
                                                                                  halign hb_align hb_va hreg_loop)
                                                                                mt_splitl []; · mt_exact hC
                                                                                · mt_splitl []; · mt_exact hGI
                                                                                  · mt_splitl []; · mt_exact hE
                                                                                    · mt_splitl [hLcLoop]; · mt_exact hLcLoop
                                                                                      · mt_splitl [hR9]; · mt_exact hR9
                                                                                        · mt_splitl [hT']; · unfold barrierWaitTok; mt_exact hT'
                                                                                          · mt_splitl [hEx9, hS, hPo]; · dsimp only [Kloop]; mt_frame
                                                                                            · mt_intro %rbE %hregE hRE hTokE hQE hKL
                                                                                              dsimp only [Kloop]
                                                                                              mt_cases hKL as ⟨hExE, ⟨hSE, hPoE⟩⟩
                                                                                              mt_apply (hEpil rbE hregE.2.2.1 hregE.2.2.2.1
                                                                                                hregE.2.2.2.2.1 hregE.2.2.2.2.2.1 hregE.2.2.2.2.2.2.1
                                                                                                hregE.2.2.2.2.2.2.2.1 hregE.2.2.2.2.2.2.2.2.1
                                                                                                hregE.2.2.2.2.2.2.2.2.2.1 hregE.2.2.2.2.2.2.2.2.2.2)
                                                                                              mt_frame
                                                            mt_apply hslow; mt_frame
                            mt_apply hrun_after_lock; mt_frame

/-! ## 5. Placement-Generic `CodeAtom` Bridges -/

private theorem bytesToWords32_getElem (bs : List (BitVec 8)) (i : Nat)
    (hi : i < (bytesToWords32 bs).length) :
    (bytesToWords32 bs)[i]'hi = Arm64.word32OfBytesLE bs (4 * i) := by
  match bs with
  | [] => simp [bytesToWords32] at hi
  | [_] => simp [bytesToWords32] at hi
  | [_, _] => simp [bytesToWords32] at hi
  | [_, _, _] => simp [bytesToWords32] at hi
  | b0 :: b1 :: b2 :: b3 :: tail =>
    cases i with
    | zero => simp [bytesToWords32, Arm64.word32OfBytesLE]
    | succ j =>
      simp only [bytesToWords32, List.getElem_cons_succ]
      have hj : j < (bytesToWords32 tail).length := by
        simp only [bytesToWords32, List.length_cons] at hi; omega
      rw [bytesToWords32_getElem tail j hj]
      simp [Arm64.word32OfBytesLE, show 4 * (j + 1) = 4 * j + 4 by omega, Nat.add_assoc]

private theorem word32OfBytesLE_wordsToBytes (ws : List (BitVec 32)) :
    ∀ (i : Nat) (hi : i < ws.length),
      Arm64.word32OfBytesLE (wordsToBytes ws) (4 * i) = ws[i]'hi := by
  induction ws with
  | nil => intro _ hi; cases hi
  | cons w rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [wordsToBytes, List.flatMap_cons, Nat.mul_zero, List.getElem_cons_zero]
      exact AtomSep.word32OfBytesLE_append_leBytes32_zero w (wordsToBytes rest)
    | succ j =>
      simp only [wordsToBytes, List.flatMap_cons, List.getElem_cons_succ]
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hstep : Arm64.word32OfBytesLE (leBytes32 w ++ wordsToBytes rest) (4 * (j + 1)) =
          Arm64.word32OfBytesLE (wordsToBytes rest) (4 * j) := by
        simp [leBytes32, Arm64.word32OfBytesLE, show 4 * (j + 1) = 4 * j + 4 by omega, Nat.add_assoc]
      change Arm64.word32OfBytesLE (leBytes32 w ++ wordsToBytes rest) (4 * (j + 1)) = rest[j]'hj
      rw [hstep]
      exact ih j hj

private theorem align4_of_max_mod {n a : Nat} (ha : a % 4 = 0) (hm : n % Nat.max a 4 = 0) :
    n % 4 = 0 := by
  have h4 : 4 ∣ Nat.max a 4 := by
    simp only [Nat.max_def]
    split
    · exact Nat.dvd_refl 4
    · exact Nat.dvd_iff_mod_eq_zero.mpr ha
  exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h4 (Nat.dvd_iff_mod_eq_zero.mpr hm))

private theorem list_getElem_of_eq {α : Type} {xs ys : List α} (h : xs = ys) (i : Nat)
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by
  subst h; rfl

private theorem not_inRelaxablePair_of_all_call26 {atom : CodeAtom} {off : Nat}
    (hall : ∀ r ∈ atom.relocs, r.kind = .call26) :
    isInRelaxablePair atom off = false := by
  have hadrp : ∀ o, relaxableAdrpAddAt atom o = none := fun o => by
    unfold relaxableAdrpAddAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  have hgot : ∀ o, relaxableGotPairAt atom o = none := fun o => by
    unfold relaxableGotPairAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  have htls : ∀ o, relaxableTlsIePairAt atom o = none := fun o => by
    unfold relaxableTlsIePairAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  unfold isInRelaxablePair isRelaxableSecondWord
  simp [hadrp, hgot, htls]

private theorem call26_reloc_extract {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnot_pair : isInRelaxablePair atom off = false)
    (hnoven : pl.veneerAt atom.id off = none) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    Arm64.Obj.BranchInRange pc (pl.symAddr sym) ∧
    Arm64.word32OfBytesLE slice off =
      Arm64.Obj.branchWord (Arm64.word32OfBytesLE atom.bytes off) pc (pl.symAddr sym) := by
  obtain ⟨_, _, hsr, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnot_pair
  unfold singleRelocRealizesWord at hsr
  have hz0 : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [LinkPlacement.isUndefWeakTarget, Bool.false_eq_true, ↓reduceIte, hnoven, Option.getD_none,
    LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz0, BitVec.add_zero,
    Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  exact hsr

/-- Placement-generic `CodeAtom` bridge for `mt_barrier_init`. -/
public theorem mtBarrierInit_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes mtBarrierInitWords)
    (hrelocs : atom.relocs = [])
    (halign_atom : atom.align % 4 = 0)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    (pl.atomAddr atom.id).toNat % 4 = 0 ∧
    (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48 ∧
    bytesToWords32 slice = mtBarrierInitWords := by
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 16 := by rw [hbytes]; decide
  refine ⟨align4_of_max_mod halign_atom hal, by omega, ?_⟩
  have hlen : (bytesToWords32 slice).length = mtBarrierInitWords.length := by
    rw [bytesToWords32_length, hlen_eq, hblen]; decide
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hi4 : i < 4 := by simpa [mtBarrierInitWords] using hi2
  have hnone : relocSiteAt atom.relocs (4 * i) = none := by rw [hrelocs]; rfl
  have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega) (by omega) hnone
  rw [hno, hbytes, word32OfBytesLE_wordsToBytes mtBarrierInitWords i hi2]

/-- Placement-generic `CodeAtom` bridge for `mt_barrier_wait`. -/
public theorem mtBarrierWait_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes =
      wordsToBytes (mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelocs : atom.relocs =
      [ { offset := 16, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 60, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 104, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halign_atom : atom.align % 4 = 0)
    (hven1 : pl.veneerAt atom.id 16 = none)
    (hven2 : pl.veneerAt atom.id 60 = none)
    (hven3 : pl.veneerAt atom.id 104 = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    let pc := pl.atomAddr atom.id
    let lockPc := pl.symAddr "mt_mutex_lock"
    let unlockPc := pl.symAddr "mt_mutex_unlock"
    pc.toNat % 4 = 0 ∧
    pc.toNat + 148 ≤ 2 ^ 48 ∧
    Arm64.Obj.BranchInRange (pc + 0x10#64) lockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x3c#64) unlockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x68#64) unlockPc ∧
    bytesToWords32 slice = mtBarrierWaitWords pc lockPc unlockPc := by
  dsimp only
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 148 := by rw [hbytes]; decide
  have hnot_pair : ∀ off, isInRelaxablePair atom off = false := fun _ =>
    not_inRelaxablePair_of_all_call26 fun r hr => by
      rw [hrelocs] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> rfl
  obtain ⟨hbr1, hw1⟩ := call26_reloc_extract (off := 16) (sym := "mt_mutex_lock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 16) hven1
  obtain ⟨hbr2, hw2⟩ := call26_reloc_extract (off := 60) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 60) hven2
  obtain ⟨hbr3, hw3⟩ := call26_reloc_extract (off := 104) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 104) hven3
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32)) 16 = 0x94000000#32 by decide] at hw1
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32)) 60 = 0x94000000#32 by decide] at hw2
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32)) 104 = 0x94000000#32 by decide] at hw3
  refine ⟨align4_of_max_mod halign_atom hal, by omega, hbr1, hbr2, hbr3, ?_⟩
  have hset : mtBarrierWaitWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock") =
      (((mtBarrierWaitWordsWith 0x94000000#32 0x94000000#32 0x94000000#32).set 4
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x10#64) (pl.symAddr "mt_mutex_lock"))).set 15
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x3c#64) (pl.symAddr "mt_mutex_unlock"))).set 26
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x68#64) (pl.symAddr "mt_mutex_unlock")) := rfl
  have hlen : (bytesToWords32 slice).length =
      (mtBarrierWaitWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock")).length := by
    rw [bytesToWords32_length, hlen_eq, hblen]
    simp only [mtBarrierWaitWords, mtBarrierWaitWordsWith, List.length_cons, List.length_nil]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hi37 : i < 37 := by
    simp only [mtBarrierWaitWords, mtBarrierWaitWordsWith, List.length_cons, List.length_nil] at hi2; omega
  by_cases h4 : i = 4
  · subst h4; simpa [mtBarrierWaitWords, mtBarrierWaitWordsWith] using hw1
  · by_cases h15 : i = 15
    · subst h15; simpa [mtBarrierWaitWords, mtBarrierWaitWordsWith] using hw2
    · by_cases h26 : i = 26
      · subst h26; simpa [mtBarrierWaitWords, mtBarrierWaitWordsWith] using hw3
      · have hnone : relocSiteAt atom.relocs (4 * i) = none := by
          rw [hrelocs]; simp [relocSiteAt]; omega
        have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega) (by omega) hnone
        rw [hno, hbytes, word32OfBytesLE_wordsToBytes _ i (by simp [mtBarrierWaitWordsWith]; exact hi37),
            list_getElem_of_eq hset i hi2 (by rw [← hset]; exact hi2)]
        simp only [List.getElem_set_ne (Ne.symm h26), List.getElem_set_ne (Ne.symm h15),
          List.getElem_set_ne (Ne.symm h4)]

end CaseStudies.MiniThreadRT.Proofs.Runtime.Barrier
