/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Core.Model
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.BV.Bitfield
import Iris.Algebra.View
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified AArch64 Concurrent Atomic Bitmaps (`ProofLib.Arm64.Concurrent.Lib.AtomicBitset`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Provides reusable 8-bit and 64-bit AArch64 atomic memory step rules
  (`ptsTo8`, `LDSETALB`/`LDCLRALB`, `LDSETAL`/`LDCLRAL`, `LDARB`, `LDAR`, and 64-bit
  LL/SC `LDAXR`/`STLXR` over native Slot-13 `ExclMonUR`), together with two verified
  concurrent bitmap abstractions over arbitrary (possibly non-timeless) per-bit Iris
  resources `P : Nat → MtIPropFor Extra`:
  1. **Part A — Monotonic Concurrent Bitset (`MonoBitset`)**: wait-free concurrent
     mark/scan bitmaps backed by a persistent monotone set camera (`MonoSetUR`),
     providing persistent `bitSet γ idx` witnesses and one-shot first-setter payload
     ownership transfer (`P idx`) across byte LSE (`LDSETALB`/`LDARB`), 64-bit word
     LSE (`LDSETAL`/`LDAR`), and 64-bit LL/SC (`LDAXR` + `ORR` + `STLXR`).
  2. **Part B — Exclusive-Token Clearable Bitset (`AllocBitset`)**: concurrent
     slot/chunk allocation bitmaps backed by `AuthSetUR Nat`, pairing each set bit
     with an exclusive `bitClearTok γ idx` token so `trySet` (`LDSETAL`/`LDSETALB`)
     transfers `bitClearTok γ idx ∗ P idx` on a `0 → 1` win and `clear`
     (`LDCLRAL`/`LDCLRALB`/`LDAXR` + `BIC` + `STLXR`) proves the bit was `1` and
     returns `P idx` to the invariant.
-/

open Iris Iris.BI Iris.Std
open AtomSep.MtIris
open Arm64 Arm64.Process AsmCore

namespace ProofLib.Arm64.Concurrent.Lib

local stepindex Nat

/-! ## Local AC Reordering & `bigSep` Helpers -/

section LocalHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem mtSep_assoc (P Q R : MtIPropFor Extra) :
    iprop((P ∗ Q) ∗ R) = iprop(P ∗ Q ∗ R) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_assoc (P := P) (Q := Q) (R := R))

private theorem mtSep_comm (P Q : MtIPropFor Extra) :
    iprop(P ∗ Q) = iprop(Q ∗ P) :=
  Iris.BI.equiv_iff.2 (Iris.BI.sep_comm (P := P) (Q := Q))

private instance : Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc := mtSep_assoc

private instance : Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm := mtSep_comm

private theorem mtEntails_of_eq {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := by
  subst h; exact .rfl

private def boolCount {n : Nat} (S : Fin n → Bool) : Nat := (List.finRange n).countP S

private theorem boolCount_remove {n : Nat} (S : Fin n → Bool) (i : Fin n) (ht : S i = true) :
    boolCount (fun j => if j = i then false else S j) + 1 = boolCount S := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      l.countP (fun j => if j = i then false else S j) + (if i ∈ l then 1 else 0) = l.countP S := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; rcases List.nodup_cons.1 hnd with ⟨hnot, hndt⟩; have ih' := ih hndt
      by_cases hai : a = i
      · subst hai; simp [hnot, ht] at ih' ⊢; omega
      · have hmem : (i ∈ a :: t) ↔ i ∈ t := by simp [Ne.symm hai]
        simp only [List.countP_cons, hai, ↓reduceIte, hmem]
        cases S a <;> simp at ih' ⊢ <;> omega
  simpa [boolCount, List.mem_finRange] using haux (List.finRange n) (List.nodup_finRange n)

private theorem bigSepSub_ind {n : Nat} (Φ : (Fin n → Bool) → Prop)
    (h0 : Φ (fun _ => false))
    (hstep : ∀ (S : Fin n → Bool) (i : Fin n), S i = true →
      Φ (fun j => if j = i then false else S j) → Φ S)
    (S : Fin n → Bool) : Φ S := by
  suffices ∀ (k : Nat) (S : Fin n → Bool), boolCount S = k → Φ S from this (boolCount S) S rfl
  intro k; induction k with
  | zero =>
    intro S hk
    have hall : ∀ i : Fin n, S i = false := by
      simpa [boolCount, List.countP_eq_zero, List.mem_finRange, Bool.not_eq_true] using hk
    have hEq : S = (fun _ => false) := funext hall
    rw [hEq]; exact h0
  | succ k ih =>
    intro S hk
    have hex : ∃ i : Fin n, S i = true := Classical.byContradiction fun hall => by
      have hf : ∀ i : Fin n, S i = false := fun i => by
        cases hSi : S i
        · rfl
        · exact False.elim (hall ⟨i, hSi⟩)
      have h0' : boolCount S = 0 := by
        simpa [boolCount, List.countP_eq_zero, List.mem_finRange] using hf
      omega
    obtain ⟨i, hi⟩ := hex
    exact hstep S i hi (ih _ (by have := boolCount_remove S i hi; omega))

private theorem bigSepSub_mono_on {n : Nat} {S : Fin n → Bool}
    {P Q : Fin n → MtIPropFor Extra} (h : ∀ k, S k = true → P k ⊢ Q k) :
    bigSepSub n S P ⊢ bigSepSub n S Q := by
  revert h
  refine bigSepSub_ind (fun S => (∀ k, S k = true → P k ⊢ Q k) → bigSepSub n S P ⊢ bigSepSub n S Q)
    (fun _ => (bigSepSub_false n P).1.trans (bigSepSub_false n Q).2)
    (fun S i hi ih hPQ => ?_) S
  refine (bigSepSub_remove P i hi).1.trans ?_
  refine (sep_mono (hPQ i hi) (ih fun j hj => ?_)).trans (bigSepSub_remove Q i hi).2
  by_cases hji : j = i
  · simp [hji] at hj
  · simp only [hji, ↓reduceIte] at hj; exact hPQ j hj

private theorem bigSepFin_timeless {n : Nat} (P : Fin n → MtIPropFor Extra)
    (h : ∀ i, Timeless (P i)) : Timeless (bigSepFin n P) := by
  induction n with
  | zero => rw [bigSepFin_zero]; infer_instance
  | succ n ih =>
    rw [bigSepFin_succ]; haveI := h 0; haveI := ih _ (fun i => h i.succ); infer_instance

private theorem later_bigSepSub {n : Nat} (S : Fin n → Bool) (P : Fin n → MtIPropFor Extra) :
    iprop(▷ bigSepSub n S P) ⊣⊢ bigSepSub n S (fun i => iprop(▷ P i)) := by
  have hemp : iprop(▷ (emp : MtIPropFor Extra)) ⊣⊢ iprop(emp) := ⟨later_emp.1, later_intro⟩
  refine bigSepSub_ind
    (fun S => iprop(▷ bigSepSub n S P) ⊣⊢ bigSepSub n S (fun i => iprop(▷ P i)))
    ((later_congr (bigSepSub_false n P)).trans (hemp.trans (bigSepSub_false n _).symm))
    (fun S i hi ih => (later_congr (bigSepSub_remove P i hi)).trans
      (later_sep.trans ((sep_congr .rfl ih).trans
        (bigSepSub_remove (fun j => iprop(▷ P j)) i hi).symm))) S

end LocalHelpers

/-! ## Section 1: 8-bit Points-To (`ptsTo8`) & 64-bit Byte-Focusing Helpers -/

section PtsTo8

variable {Extra : Nat → Iris.GFunctor}

/-- Thread-independent 8-bit points-to assertion (`fragPtsTo addr dq [b]`). -/
public def ptsTo8 (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) : MtIPropFor Extra :=
  ownMtFrag (atTid mainTid (AtomSep.fragPtsTo addr dq [b]))

public theorem ptsTo8_eq (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr dq b =
      ownMtFrag (atTid mainTid (AtomSep.fragPtsTo addr dq [b])) := by
  unfold ptsTo8; rfl

public theorem ptsTo8_eq_atTid (tid : Tid) (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr dq b =
      ownMtFrag (atTid tid (AtomSep.fragPtsTo addr dq [b])) := by
  rw [ptsTo8_eq, atTid_fragPtsTo_eq mainTid tid]

public instance instTimelessPtsTo8 (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    Timeless (ptsTo8 (Extra := Extra) addr dq b) := by
  rw [ptsTo8_eq]; exact instTimelessOwnMtFrag _

private theorem coreId_atTid_fragPtsTo_discard (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (atTid mainTid (AtomSep.fragPtsTo addr .discard bs)) := by
  have h1 : Iris.ORA.core (AtomSep.fragPtsTo addr .discard bs) = AtomSep.fragPtsTo addr .discard bs := by
    have hcore : Iris.ORA.core (AtomSep.machineFragWorld (AtomSep.fragPtsTo addr .discard bs)) =
        AtomSep.machineFragWorld (AtomSep.fragPtsTo addr .discard bs) := by
      simp [Iris.ORA.core, (AtomSep.coreId_fragPtsTo_discard addr bs).core_id]
    simpa [AtomSep.machineFragWorld, Iris.ORA.core, Iris.ORA.pcore, Prod.pcore] using
      congrArg (fun w => w.1.frag) hcore
  refine ⟨?_⟩
  rw [Iris.ORA.pcore_eq_core, ← atTid_core, h1]

public instance instPersistentPtsTo8Discard (addr : BitVec 64) (b : BitVec 8) :
    Persistent (ptsTo8 (Extra := Extra) addr .discard b) := by
  rw [ptsTo8_eq]
  haveI := coreId_atTid_fragPtsTo_discard addr [b]
  exact ⟨(ownMtFrag_coreId_pers _).trans affinely_elim⟩

public theorem ptsTo8_op (addr : BitVec 64) (dq1 dq2 : DFrac) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr (dq1 • dq2) b ⊣⊢
      iprop(ptsTo8 addr dq1 b ∗ ptsTo8 addr dq2 b) := by
  rw [ptsTo8_eq, ptsTo8_eq, ptsTo8_eq,
      AtomSep.fragPtsTo_op_dfrac addr dq1 dq2 [b], atTid_op, ownMtFrag_op]
  exact .rfl

public theorem ptsTo8_split (addr : BitVec 64) (dq1 dq2 : DFrac) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr (dq1 • dq2) b ⊢
      iprop(ptsTo8 addr dq1 b ∗ ptsTo8 addr dq2 b) :=
  (ptsTo8_op addr dq1 dq2 b).1

public theorem ptsTo8_combine (addr : BitVec 64) (dq1 dq2 : DFrac) (b : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr dq1 b ∗ ptsTo8 addr dq2 b) ⊢
      ptsTo8 addr (dq1 • dq2) b :=
  (ptsTo8_op addr dq1 dq2 b).2

private theorem ptsTo8_pair_valid (addr : BitVec 64) (dq1 dq2 : DFrac) (b1 b2 : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr dq1 b1 ∗ ptsTo8 addr dq2 b2) ⊢
      ⌜✓ (dq1 • dq2) ∧ ✓ (Iris.toAgree (AtomSep.DiscreteVal.mk b1) •
        Iris.toAgree (AtomSep.DiscreteVal.mk b2))⌝ := by
  rw [ptsTo8_eq, ptsTo8_eq, ← ownMtFrag_op, ownMtFrag_eq]
  refine (ownUCMRA_valid 2 MachineGName _).trans (pure_elim' fun hv => pure_intro ?_)
  have hvf : ✓ (atTid mainTid (AtomSep.fragPtsTo addr dq1 [b1]) •
      atTid mainTid (AtomSep.fragPtsTo addr dq2 [b2])) :=
    Iris.ORA.valid_iff_validN.2 fun n => by
      obtain ⟨w, hrn⟩ := (Iris.View.frag_valid_iff.1 hv) n
      exact Iris.IsViewRel.rel_validN n w _ hrn
  have hcell := hvf.2.1.1 addr
  have hlu : ∀ dq b, (atTid mainTid (AtomSep.fragPtsTo addr dq [b])).linux.dataMem addr =
      some (.inr (dq, Iris.toAgree (AtomSep.DiscreteVal.mk b))) := fun dq b => by
    simp only [atTid, toLinuxShared, AtomSep.toLinux, AtomSep.toLinuxCore, AtomSep.fragPtsTo,
      List.length_cons, List.length_nil, Nat.zero_add]
    have h1 : (1 : Nat) ≤ 2 ^ 64 := by decide
    have h3 : (18446744073709551616 - addr.toNat + addr.toNat) % 18446744073709551616 = 0 := by
      have := addr.isLt; omega
    simp [h1]
  change ✓ ((atTid mainTid (AtomSep.fragPtsTo addr dq1 [b1])).linux.dataMem addr •
      (atTid mainTid (AtomSep.fragPtsTo addr dq2 [b2])).linux.dataMem addr) at hcell
  rw [hlu, hlu] at hcell
  exact hcell

public theorem ptsTo8_agree (addr : BitVec 64) (dq1 dq2 : DFrac) (b1 b2 : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr dq1 b1 ∗ ptsTo8 addr dq2 b2) ⊢ ⌜b1 = b2⌝ :=
  (ptsTo8_pair_valid addr dq1 dq2 b1 b2).trans (pure_elim' fun ⟨_, hval⟩ => pure_intro <|
    congrArg AtomSep.DiscreteVal.val <| Iris.toAgree.inj <|
      Iris.Agree.op_invN (Iris.ORA.valid_iff_validN.1 hval 0))

public theorem ptsTo8_exclusive (addr : BitVec 64) (dq : DFrac) (b1 b2 : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr (.own 1) b1 ∗ ptsTo8 addr dq b2) ⊢ False :=
  (ptsTo8_pair_valid addr (.own 1) dq b1 b2).trans (pure_elim' fun ⟨hdq, _⟩ =>
    False.elim (dfrac_own_one_op_invalid dq hdq))

/-- Extract byte `j` (`0 ≤ j < 8`, little-endian) of a 64-bit word. -/
@[expose] public def wordByte (w : BitVec 64) (j : Nat) : BitVec 8 :=
  w.extractLsb' (8 * j) 8

/-- Replace byte `j` (`0 ≤ j < 8`, little-endian) of a 64-bit word with `b`. -/
@[expose] public def setWordByte (w : BitVec 64) (j : Nat) (b : BitVec 8) : BitVec 64 :=
  (w &&& ~~~(0xff#64 <<< (8 * j))) ||| (b.zeroExtend 64 <<< (8 * j))

private theorem getLsbD_0xff (n : Nat) : (0xff#64).getLsbD n = decide (n < 8) := by
  by_cases h : n < 8
  · match n, h with
    | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  · simp only [h, decide_false, BitVec.getLsbD, BitVec.toNat_ofNat]
    exact Nat.testBit_lt_two_pow (by
      have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega)

public theorem wordByte_setWordByte (w : BitVec 64) (j k : Fin 8) (b : BitVec 8) :
    wordByte (setWordByte w j.val b) k.val = if k = j then b else wordByte w k.val := by
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt64 : 8 * k.val + i < 64 := by omega
    have hnotlt : ¬ (8 * k.val + i < 8 * k.val) := by omega
    have hi64 : i < 64 := by omega
    simp only [wordByte, setWordByte, BitVec.getLsbD_extractLsb', hi, hlt64, hnotlt, hi64,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, Nat.add_sub_cancel_left, getLsbD_0xff]
    simp [hi]
  · simp only [hkj, ↓reduceIte]; have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt64 : 8 * k.val + i < 64 := by omega
    simp only [wordByte, setWordByte, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, getLsbD_0xff]
    by_cases hlt : 8 * k.val + i < 8 * j.val
    · simp [hi, hlt64, hlt]
    · have hnotlt8 : ¬ (8 * k.val + i - 8 * j.val < 8) := by omega
      have hb0 : b.getLsbD (8 * k.val + i - 8 * j.val) = false :=
        BitVec.getLsbD_of_ge b (8 * k.val + i - 8 * j.val) (by omega)
      simp [hi, hlt64, hlt, hnotlt8, hb0]

public theorem wordByte_getLsbD (w : BitVec 64) (j : Fin 8) {b : Nat} (hb : b < 8) :
    (wordByte w j.val).getLsbD b = w.getLsbD (8 * j.val + b) := by
  simp [wordByte, hb]

private theorem setWordByte_bit_aux (w : BitVec 64) (j : Fin 8)
    (b' : BitVec 8) (w' : BitVec 64)
    (hin : ∀ k < 8, b'.getLsbD k = w'.getLsbD (8 * j.val + k))
    (hout : ∀ i < 64, (i < 8 * j.val ∨ 8 * j.val + 8 ≤ i) → w'.getLsbD i = w.getLsbD i) :
    setWordByte w j.val b' = w' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setWordByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, getLsbD_0xff]
  by_cases hlo : i < 8 * j.val
  · have hw := hout i hi (Or.inl hlo)
    simp only [hi, hlo, decide_true, Bool.not_true, Bool.and_false, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.or_false]
    exact hw.symm
  · by_cases hhi : i < 8 * j.val + 8
    · have hsub : i - 8 * j.val < 8 := by omega
      have hsub64 : i - 8 * j.val < 64 := by omega
      have hadd : 8 * j.val + (i - 8 * j.val) = i := by omega
      have hbi := hin (i - 8 * j.val) hsub
      rw [hadd] at hbi
      simp only [hi, hlo, hsub, hsub64, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_or]
      exact hbi
    · have hnlt : ¬ (i - 8 * j.val < 8) := by omega
      have hb0 : b'.getLsbD (i - 8 * j.val) = false := BitVec.getLsbD_of_ge b' _ (by omega)
      have hw := hout i hi (Or.inr (by omega))
      simp only [hi, hlo, hnlt, hb0, decide_true, decide_false, Bool.not_false,
        Bool.and_false, Bool.and_true, Bool.or_false]
      exact hw.symm

public theorem setWordByte_or_bit (w : BitVec 64) (j : Fin 8) {b : Nat} (hb : b < 8) :
    setWordByte w j.val (wordByte w j.val ||| (1#8 <<< b)) =
      w ||| (1#64 <<< (8 * j.val + b)) := by
  refine setWordByte_bit_aux w j _ _ (fun k hk => ?_) (fun i hi h => ?_)
  · have hlt64 : 8 * j.val + k < 64 := by omega
    simp only [wordByte, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      hk, hlt64]
    by_cases hkb : k < b
    · have : 8 * j.val + k < 8 * j.val + b := by omega
      simp [hkb, this]
    · have h1 : ¬ (8 * j.val + k < 8 * j.val + b) := by omega
      have h2 : 8 * j.val + k - (8 * j.val + b) = k - b := by omega
      by_cases heq : k = b
      · subst heq; simp [hkb, h1, h2]
      · have hnz : k - b ≠ 0 := by omega
        simp [hkb, h1, h2, BitVec.getLsbD_one, hnz]
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi]
    rcases h with hlo | hhi
    · have : i < 8 * j.val + b := by omega
      simp [this]
    · have h1 : ¬ (i < 8 * j.val + b) := by omega
      have hnz : i - (8 * j.val + b) ≠ 0 := by omega
      simp [h1, BitVec.getLsbD_one, hnz]

public theorem setWordByte_and_not_bit (w : BitVec 64) (j : Fin 8) {b : Nat} (hb : b < 8) :
    setWordByte w j.val (wordByte w j.val &&& ~~~(1#8 <<< b)) =
      w &&& ~~~(1#64 <<< (8 * j.val + b)) := by
  refine setWordByte_bit_aux w j _ _ (fun k hk => ?_) (fun i hi h => ?_)
  · have hlt64 : 8 * j.val + k < 64 := by omega
    simp only [wordByte, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, hk, hlt64]
    by_cases hkb : k < b
    · have : 8 * j.val + k < 8 * j.val + b := by omega
      simp [hkb, this]
    · have h1 : ¬ (8 * j.val + k < 8 * j.val + b) := by omega
      have h2 : 8 * j.val + k - (8 * j.val + b) = k - b := by omega
      by_cases heq : k = b
      · subst heq; simp [hkb, h1, h2]
      · have hnz : k - b ≠ 0 := by omega
        simp [hkb, h1, h2, BitVec.getLsbD_one, hnz]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hi]
    rcases h with hlo | hhi
    · have : i < 8 * j.val + b := by omega
      simp [this]
    · have h1 : ¬ (i < 8 * j.val + b) := by omega
      have hnz : i - (8 * j.val + b) ≠ 0 := by omega
      simp [h1, BitVec.getLsbD_one, hnz]

/-- Split a 64-bit `ptsTo64` into its 8 little-endian `ptsTo8` bytes (and vice versa). -/
public theorem ptsTo64_split_bytes (addr : BitVec 64) (dq : DFrac) (w : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq w ⊣⊢
      bigSepFin 8 (fun j => ptsTo8 (addr + BitVec.ofNat 64 j.val) dq (wordByte w j.val)) := by
  rw [ptsTo64_eq_atTid mainTid]
  have hle : leBytes64 w =
      [wordByte w 0] ++ ([wordByte w 1] ++ ([wordByte w 2] ++ ([wordByte w 3] ++
      ([wordByte w 4] ++ ([wordByte w 5] ++ ([wordByte w 6] ++ [wordByte w 7])))))) := by
    simp [leBytes64, wordByte]
  rw [hle]
  have hstep : ∀ (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)), 1 + bs.length ≤ 2 ^ 64 →
      ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragPtsTo a dq ([b] ++ bs))) ⊣⊢
        iprop(ptsTo8 a dq b ∗ ownMtFrag (atTid mainTid (AtomSep.fragPtsTo (a + 1#64) dq bs))) :=
    fun a b bs hlen => by
      rw [AtomSep.fragPtsTo_append (bs1 := [b]) (bs2 := bs) (by simpa using hlen),
          atTid_op, ownMtFrag_op, ptsTo8_eq]; exact .rfl
  simp only [bigSepFin_succ, bigSepFin_zero, Fin.val_zero, Fin.val_succ]
  have h7 : ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragPtsTo (addr + 7#64) dq [wordByte w 7])) ⊣⊢
      iprop(ptsTo8 (addr + 7#64) dq (wordByte w 7) ∗ emp) := by
    rw [← ptsTo8_eq]; exact sep_emp.symm
  refine (hstep addr _ _ (by simp)).trans ?_
  rw [show addr + 0#64 = addr by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 1#64) _ _ (by simp)).trans ?_
  rw [show (addr + 1#64) + 1#64 = addr + 2#64 by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 2#64) _ _ (by simp)).trans ?_
  rw [show (addr + 2#64) + 1#64 = addr + 3#64 by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 3#64) _ _ (by simp)).trans ?_
  rw [show (addr + 3#64) + 1#64 = addr + 4#64 by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 4#64) _ _ (by simp)).trans ?_
  rw [show (addr + 4#64) + 1#64 = addr + 5#64 by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 5#64) _ _ (by simp)).trans ?_
  rw [show (addr + 5#64) + 1#64 = addr + 6#64 by bv_omega]
  refine sep_congr .rfl ?_
  refine (hstep (addr + 6#64) _ _ (by simp)).trans ?_
  rw [show (addr + 6#64) + 1#64 = addr + 7#64 by bv_omega]
  exact sep_congr .rfl h7

/-- Focus byte `j : Fin 8` inside a 64-bit word `ptsTo64 addr dq w` and restore with updated byte `b'`. -/
public theorem ptsTo64_focus_byte (addr : BitVec 64) (dq : DFrac) (w : BitVec 64) (j : Fin 8) :
    ptsTo64 (Extra := Extra) addr dq w ⊢
      iprop(ptsTo8 (addr + BitVec.ofNat 64 j.val) dq (wordByte w j.val) ∗
        (∀ b' : BitVec 8, ptsTo8 (addr + BitVec.ofNat 64 j.val) dq b' -∗
          ptsTo64 addr dq (setWordByte w j.val b'))) := by
  refine (ptsTo64_split_bytes addr dq w).1.trans ((bigSepFin_extract _ j).1.trans (sep_mono .rfl ?_))
  refine forall_intro fun b' => wand_intro (sep_comm.1.trans ?_)
  have hsub : bigSepSub (Extra := Extra) 8 (fun k => decide (k ≠ j))
      (fun k => ptsTo8 (addr + BitVec.ofNat 64 k.val) dq (wordByte w k.val)) ⊢
      bigSepSub 8 (fun k => decide (k ≠ j))
        (fun k => ptsTo8 (addr + BitVec.ofNat 64 k.val) dq (wordByte (setWordByte w j.val b') k.val)) :=
    bigSepSub_mono_on fun k hk => by
      have hne : k ≠ j := of_decide_eq_true hk
      simp only [wordByte_setWordByte, hne, ↓reduceIte]; exact .rfl
  have hjb : ptsTo8 (Extra := Extra) (addr + BitVec.ofNat 64 j.val) dq b' =
      ptsTo8 (addr + BitVec.ofNat 64 j.val) dq (wordByte (setWordByte w j.val b') j.val) := by
    simp only [wordByte_setWordByte, ↓reduceIte]
  refine (sep_mono (mtEntails_of_eq hjb) hsub).trans ?_
  refine (bigSepSub_insert (n := 8) (S := fun k => decide (k ≠ j))
    (fun k => ptsTo8 (addr + BitVec.ofNat 64 k.val) dq (wordByte (setWordByte w j.val b') k.val))
    j (by simp)).1.trans ?_
  have htrue : (fun k : Fin 8 => if k = j then true else decide (k ≠ j)) = (fun _ => true) := by
    funext k; by_cases h : k = j <;> simp [h]
  rw [htrue]
  exact (bigSepSub_true 8 _).1.trans (ptsTo64_split_bytes addr dq (setWordByte w j.val b')).2

end PtsTo8

/-! ## Section 2: Persistent Monotone Set Camera (`MonoSetUR`) -/

section MonoSetCamera

/-- Fragment of a persistent monotone set camera: a predicate `α → Prop` with union as `•`
    and total idempotent core (`CoreId`). -/
@[ext] public structure MonoSetFrag (α : Type) : Type where
  mem : α → Prop

public instance {α : Type} : Iris.COFE (MonoSetFrag α) := Iris.COFE.ofDiscrete (MonoSetFrag α)
public instance {α : Type} : Iris.OFE.Discrete (MonoSetFrag α) where discrete_0 h := h
public instance {α : Type} (x : MonoSetFrag α) : Iris.OFE.DiscreteE x where discrete h := h

public instance {α : Type} : Iris.CMRA (MonoSetFrag α) :=
  Iris.CMRA.ofDiscreteTotal
    (fun x => x)
    (fun x y => ⟨fun a => x.mem a ∨ y.mem a⟩)
    (fun _ => True)
    (fun _ _ _ => by
      ext a
      exact ⟨fun h => by rcases h with ha | hb | hc; exact Or.inl (Or.inl ha); exact Or.inl (Or.inr hb); exact Or.inr hc,
             fun h => by rcases h with (ha | hb) | hc; exact Or.inl ha; exact Or.inr (Or.inl hb); exact Or.inr (Or.inr hc)⟩)
    (fun _ _ => by ext a; exact Or.comm)
    (fun _ => by ext a; exact ⟨fun h => h.elim id id, Or.inl⟩)
    (fun _ => rfl)
    (fun _ _ _ => trivial)
    (fun x y => ⟨y, rfl⟩)

public instance {α : Type} : Iris.ORA.Discrete (MonoSetFrag α) where discrete_valid _ := trivial

public instance {α : Type} : Iris.UCMRA (MonoSetFrag α) := Iris.UORA.ofUCMRAData {
  unit := ⟨fun _ => False⟩
  unit_valid := trivial
  unit_left_id := fun {x} => by ext a; exact ⟨fun h => h.elim False.elim id, Or.inr⟩
  pcore_unit := rfl
}

public instance instCoreIdMonoSetFrag {α : Type} (f : MonoSetFrag α) : Iris.ORA.CoreId f where
  core_id := rfl

private theorem monoSetFrag_op_mem {α : Type} (x y : MonoSetFrag α) (a : α) :
    (x • y).mem a = (x.mem a ∨ y.mem a) := rfl

private theorem monoSetFrag_unit_mem {α : Type} (a : α) :
    (UORA.unit : MonoSetFrag α).mem a = False := rfl

/-- View relation for `MonoSetUR α`: every element witnessed by a persistent fragment `f`
    belongs to the authoritative monotone set `a`. -/
@[expose] public def MonoSetViewRel (α : Type) :
    Iris.ViewRel (AtomSep.DiscreteVal (α → Prop)) (MonoSetFrag α) :=
  fun _ a f => ∀ x, f.mem x → a.val x

public instance instIsViewRelMonoSet (α : Type) : Iris.IsViewRel (MonoSetViewRel α) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      exact fun x hx => hrel x (by rw [monoSetFrag_op_mem]; exact Or.inl hx))
    (rel_validN := fun _ _ _ _ => trivial)
    (rel_unit := fun _ => ⟨⟨fun _ => False⟩, fun _ h => by rw [monoSetFrag_unit_mem] at h; exact False.elim h⟩)

public instance instIsViewRelDiscreteMonoSet (α : Type) :
    Iris.IsViewRelDiscrete (MonoSetViewRel α) where
  discrete := fun _ _ _ h => h

/-- Persistent monotone set ghost camera: authoritative `monoSetAuth γ S` paired with
    persistent membership witnesses `monoSetElem γ k`. -/
public abbrev MonoSetUR (α : Type) : Type := Iris.View (MonoSetViewRel α)

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (MonoSetUR α)]

public def monoSetAuth (γ : Iris.GName) (S : α → Prop) : MtIPropFor Extra :=
  ownInG (A := MonoSetUR α) γ (●V (AtomSep.DiscreteVal.mk S))

public def monoSetElem (γ : Iris.GName) (k : α) : MtIPropFor Extra :=
  ownInG (A := MonoSetUR α) γ (◯V (MonoSetFrag.mk (fun x => x = k)))

public instance instTimelessMonoSetAuth (γ : Iris.GName) (S : α → Prop) :
    Timeless (monoSetAuth (Extra := Extra) γ S) := by unfold monoSetAuth; infer_instance

public instance instTimelessMonoSetElem (γ : Iris.GName) (k : α) :
    Timeless (monoSetElem (Extra := Extra) γ k) := by unfold monoSetElem; infer_instance

public instance instPersistentMonoSetElem (γ : Iris.GName) (k : α) :
    Persistent (monoSetElem (Extra := Extra) γ k) := by unfold monoSetElem; infer_instance

public theorem monoSetAuth_congr (γ : Iris.GName) {S1 S2 : α → Prop} (h : ∀ x, S1 x ↔ S2 x) :
    monoSetAuth (Extra := Extra) γ S1 ⊢ monoSetAuth γ S2 := by
  have heq : S1 = S2 := funext fun x => propext (h x); subst heq; exact .rfl

public theorem monoSet_alloc (S : α → Prop) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : Iris.GName, monoSetAuth γ S) := by
  unfold monoSetAuth
  exact ownInG_alloc (A := MonoSetUR α) (a := ●V (AtomSep.DiscreteVal.mk S))
    (Iris.View.auth_valid_iff.2 ⟨Iris.DFrac.valid_own_one, fun _ _ h => by
      rw [monoSetFrag_unit_mem] at h; exact False.elim h⟩)

public theorem monoSet_alloc_fupd (E : CoPset) (S : α → Prop) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |={E, E}=> iprop(∃ γ : Iris.GName, monoSetAuth γ S) :=
  (monoSet_alloc S).trans bupd_fupd

public theorem monoSet_elem_valid (γ : Iris.GName) (S : α → Prop) (k : α) :
    iprop(monoSetAuth (Extra := Extra) γ S ∗ monoSetElem γ k) ⊢ ⌜S k⌝ := by
  unfold monoSetAuth monoSetElem
  exact (ownInG_valid_2 γ _ _).trans (pure_elim' fun hv => pure_intro <|
    Iris.View.auth_one_op_frag_valid_iff.1 hv 0 k rfl)

private theorem monoSet_update_with_elem (γ : Iris.GName) {S S' : α → Prop} {k : α}
    (hsub : ∀ x, S x → S' x) (hk : S' k) :
    monoSetAuth (Extra := Extra) γ S ⊢ |==> iprop(monoSetAuth γ S' ∗ monoSetElem γ k) := by
  unfold monoSetAuth monoSetElem
  refine (ownInG_update (A := MonoSetUR α) γ
    (a := (●V (AtomSep.DiscreteVal.mk S) : MonoSetUR α))
    (b := (●V (AtomSep.DiscreteVal.mk S') : MonoSetUR α) •
      (◯V (MonoSetFrag.mk (fun x => x = k)) : MonoSetUR α)) ?_).trans
    (bupd_mono (ownInG_split γ _ _))
  have hupd := Iris.View.auth_one_op_frag_update (R := MonoSetViewRel α)
    (a := AtomSep.DiscreteVal.mk S) (b := UORA.unit)
    (a' := AtomSep.DiscreteVal.mk S') (b' := MonoSetFrag.mk (fun x => x = k))
    (fun _ f hrel x hx => by
      rw [monoSetFrag_op_mem] at hx
      rcases hx with rfl | hf
      · exact hk
      · exact hsub x (hrel x (by rw [monoSetFrag_op_mem]; exact Or.inr hf)))
  have hunit : ((●V (AtomSep.DiscreteVal.mk S) : MonoSetUR α) •
      (◯V (UORA.unit : MonoSetFrag α) : MonoSetUR α)) =
      (●V (AtomSep.DiscreteVal.mk S) : MonoSetUR α) := by
    change Iris.View.mk (some (.own 1, Iris.toAgree (AtomSep.DiscreteVal.mk S)))
        ((UORA.unit : MonoSetFrag α) • (UORA.unit : MonoSetFrag α)) = _
    rw [UORA.unit_left_id]
  rwa [hunit] at hupd

public theorem monoSet_elem_get (γ : Iris.GName) {S : α → Prop} {k : α} (hk : S k) :
    monoSetAuth (Extra := Extra) γ S ⊢ |==> iprop(monoSetAuth γ S ∗ monoSetElem γ k) :=
  monoSet_update_with_elem γ (fun _ h => h) hk

public theorem monoSet_insert (γ : Iris.GName) (S : α → Prop) (k : α) :
    monoSetAuth (Extra := Extra) γ S ⊢
      |==> iprop(monoSetAuth γ (fun x => x = k ∨ S x) ∗ monoSetElem γ k) :=
  monoSet_update_with_elem γ (fun _ h => Or.inr h) (Or.inl rfl)

end MonoSetCamera

/-! ## Section 3: 8-bit & 64-bit Atomic / Exclusive Step Rules -/

section AtomicSteps

variable {Extra : Nat → Iris.GFunctor}

public theorem isAligned_w64_of_mod8 {ea : BitVec 64} (h : ea.toNat % 8 = 0) :
    MemWidth.isAligned .W64 ea = true := by
  simp only [MemWidth.isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have hand : (ea &&& 0b111#64).toNat = ea.toNat % 8 := by
    simpa [BitVec.toNat_and] using Nat.and_two_pow_sub_one_eq_mod ea.toNat 3
  simpa [hand] using h

public theorem evalAtomicOp_set8 (old : BitVec 8) (rs : BitVec 64) :
    (evalAtomicOp .SET .W8 (old.zeroExtend 64) rs).truncate 8 = old ||| rs.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  have hmask : ((1#64 <<< 8) - 1#64).getLsbD i = true := by
    have : (1#64 <<< 8) - 1#64 = 0xff#64 := by decide
    rw [this, getLsbD_0xff]; simp [hi]
  have h64 : ¬ (8 ≥ 64) := by decide
  simp only [evalAtomicOp, MemWidth.bytes, Nat.one_mul, h64, ↓reduceIte,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_or, hi, hi64, hmask, decide_true, Bool.true_and, Bool.and_true]

public theorem evalAtomicOp_clr8 (old : BitVec 8) (rs : BitVec 64) :
    (evalAtomicOp .CLR .W8 (old.zeroExtend 64) rs).truncate 8 = old &&& ~~~(rs.truncate 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  have hmask : ((1#64 <<< 8) - 1#64).getLsbD i = true := by
    have : (1#64 <<< 8) - 1#64 = 0xff#64 := by decide
    rw [this, getLsbD_0xff]; simp [hi]
  have h64 : ¬ (8 ≥ 64) := by decide
  simp only [evalAtomicOp, MemWidth.bytes, Nat.one_mul, h64, ↓reduceIte,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hi, hi64, hmask, decide_true, Bool.true_and, Bool.and_true]

public theorem evalAtomicOp_set64 (old rs : BitVec 64) :
    evalAtomicOp .SET .W64 old rs = old ||| rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 : 8 * 8 ≥ 64 := by decide
  simp only [evalAtomicOp, MemWidth.bytes, h64, ↓reduceIte, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true]

public theorem evalAtomicOp_clr64 (old rs : BitVec 64) :
    evalAtomicOp .CLR .W64 old rs = old &&& ~~~rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 : 8 * 8 ≥ 64 := by decide
  simp only [evalAtomicOp, MemWidth.bytes, h64, ↓reduceIte, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true]

private theorem leBytes64_get (v : BitVec 64) (i : Nat) (hi : i < (leBytes64 v).length) :
    (leBytes64 v)[i]'hi = v.extractLsb' (8 * i) 8 := by
  have hi' : i < 8 := by simpa [leBytes64] using hi
  match i, hi' with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem read64_of_read8_leBytes64 {m : Memory} {addr v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hb : ∀ (k : Nat) (hk : k < 8), m.read8 (addr + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := fun k hk => by
    rw [h k hk]; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  simp only [Mem.read64, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub]
  split
  · simp [show i < 8 by omega]
  split
  · simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  split
  · simp [show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  split
  · simp [show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  split
  · simp [show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega]
  split
  · simp [show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega]
  split
  · simp [show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
  · simp [show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

private theorem leBytes64_inj {v1 v2 : BitVec 64} (h : leBytes64 v1 = leBytes64 v2) : v1 = v2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hAt : v1.extractLsb' (8 * (i / 8)) 8 = v2.extractLsb' (8 * (i / 8)) 8 := by
    have hq1 : i / 8 < (leBytes64 v1).length := by simp [leBytes64]; omega
    have hq2 : i / 8 < (leBytes64 v2).length := by simp [leBytes64]; omega
    rw [← leBytes64_get v1 (i / 8) hq1, ← leBytes64_get v2 (i / 8) hq2]
    exact List.getElem_of_eq h hq1
  have h1 := congrArg (fun x => x.getLsbD (i % 8)) hAt
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by omega : 0 < 8), Nat.div_add_mod] using h1

private theorem ownMtStateAuth_ptsToBytes_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)} (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo addr dq bs))) ⊢
      ⌜AtomSep.UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
        ms.shared.mem.canRead addr bs.length = true ∧
        ∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝ :=
  (ownMtStateAuth_frag_agree ms _).trans (pure_elim' fun hrel => pure_intro <| by
    have hsingle : AtomSep.MachineRelProp (ms.toThreadSingle ts) (AtomSep.fragPtsTo addr dq bs • {}) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).1 hrel.2.2).2.1
      rw [projectTid_atTid] at h1
      exact (Iris.ORA.unit_right_id_L (x := AtomSep.fragPtsTo addr dq bs)).symm ▸ h1
    have hcr := AtomSep.canRead_and_readBytes_of_fragPtsTo hsingle
    exact ⟨hrel.1, hrel.2.1, hcr.2.1, hcr.2.2.2⟩)

private theorem ownMtStateAuth_ptsToBytes_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo addr (.own 1) bs))) ⊢
      ⌜ms.shared.mem.canWrite addr bs.length = true⌝ :=
  (ownMtStateAuth_frag_agree ms _).trans (pure_elim' fun hrel => pure_intro <| by
    have hsingle : AtomSep.MachineRelProp (ms.toThreadSingle ts) (AtomSep.fragPtsTo addr (.own 1) bs • {}) := by
      have h1 := ((mtMachineRelProp_threadSingle_iff hts _).1 hrel.2.2).2.1
      rw [projectTid_atTid] at h1
      exact (Iris.ORA.unit_right_id_L (x := AtomSep.fragPtsTo addr (.own 1) bs)).symm ▸ h1
    exact (AtomSep.canWrite_of_fragPtsToUninit (ptsTo_to_uninit_rel hlen hsingle)).2)

private theorem mtStateAuth_update_regs_writeBytes_apply {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : AtomSep.MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hlen : oldBs.length = newBs.length)
    (hts : ms.threads tid = some ts)
    (hva : AtomSep.UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : AtomSep.MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr_eq : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl)
    (hmon : newMon = none ∨ newMon = ts.exclMon := by exact Or.inl rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs))) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
        regsOwnAt tid rb' ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) newBs))) := by
  have hva' : AtomSep.UserVaMapped (ms.applyThreadSingle tid ts s' newMon invOthers).shared.mem := by
    simp only [GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle, hmem]
    exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs
  have hsig' : MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) :=
    mtSigStateInv_applyThreadSingle hts hsig hos
  have hupd : iprop(ownMtStateAuth (Extra := Extra) ms ∗
      ownMtFrag (atTid tid (AtomSep.fragRegs rb • AtomSep.fragPtsTo ea (.own 1) oldBs))) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
        ownMtFrag (atTid tid (AtomSep.fragRegs rb' • AtomSep.fragPtsTo ea (.own 1) newBs))) := by
    refine ownMtStateAuth_frag_update hva' hsig' ?_ ?_ ?_ ?_
      (fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr_eq)
      (fun hmov_inv => mtMovprfxInv_applyThreadSingle hts hmov_inv (hmov (mtMovprfxInv_toThreadSingle hmov_inv hts)))
      (fun f_frame _ hhw =>
        mtHwMonRel_conc_preserved_swap (ms := ms)
          (ms' := ms.applyThreadSingle tid ts s' newMon invOthers)
          (f := atTid tid (AtomSep.fragRegs rb • AtomSep.fragPtsTo ea (.own 1) oldBs))
          (f' := atTid tid (AtomSep.fragRegs rb' • AtomSep.fragPtsTo ea (.own 1) newBs))
          (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
          (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
          rfl rfl hzva hcache (exclMonPreservedOrCleared_applyThreadSingle hts hmon) hhw (hcpu := hcpu))
    · intro f_frame _ _ hrel
      rcases (mtMachineRelProp_threadSingle_iff hts _).1 hrel with ⟨_, hsingle, _, _, hmon_pre, hhw_pre, _⟩
      rw [projectTid_op, projectTid_atTid] at hsingle hhw_pre
      have hsingle_next : AtomSep.MachineRelProp s'
          ((AtomSep.fragRegs rb' • AtomSep.fragPtsTo ea (.own 1) newBs) • projectTid tid f_frame) := by
        have hstep := AtomSep.machineRelProp_upd_linux (s := ms.toThreadSingle ts)
          (s' := { s' with exclFails := ts.exclFails })
          (rb := rb) (rb' := rb')
          (fPre := AtomSep.LinuxMemFrag.fragPtsTo ea (.own 1) oldBs)
          (fPost := AtomSep.LinuxMemFrag.fragPtsTo ea (.own 1) newBs)
          (by simpa [AtomSep.MachineRegs.ofState] using hrb')
          (by simpa [GhostMtState.toThreadSingle, MtState.toThreadSingle] using htpidr)
          (by simp [GhostMtState.toThreadSingle, MtState.toThreadSingle])
          (fun lbf hlrel => by
            simp only [GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, hmem, hos] at hlrel ⊢
            exact AtomSep.linuxMemRel_upd_ptsTo_writeBytes hlen hlrel)
          (hicache := hicache)
          (hcodePost := by intro a ag h; simp [AtomSep.LinuxMemFrag.fragPtsTo] at h)
          (projectTid tid f_frame)
          (by simpa [AtomSep.ofLinux_fragPtsTo] using hsingle)
        have hle := machineRelProp_exclFails_le (s := { s' with exclFails := ts.exclFails })
          (ef' := s'.exclFails) (by simpa using hexcl) hstep
        simpa [AtomSep.ofLinux_fragPtsTo] using hle
      have hmon_ok : ✓ ((AtomSep.fragRegs rb' • AtomSep.fragPtsTo ea (.own 1) newBs) •
          projectTid tid f_frame).exclMon := by
        have hmon_eq : ((AtomSep.fragRegs rb' • AtomSep.fragPtsTo ea (.own 1) newBs) •
            projectTid tid f_frame).exclMon =
          ((atTid tid (AtomSep.fragRegs rb • AtomSep.fragPtsTo ea (.own 1) oldBs) • f_frame).threads tid).exclMon := by
          simp [atTid, projectTid, toThreadCpu, AtomSep.fragRegs, AtomSep.fragRegsCore,
            AtomSep.fragPtsTo]
        exact hmon_eq.symm ▸ hmon_pre
      exact mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hrel)
        hsingle_next hmon_ok hhw_pre
    · intro _; intro t; simp only [atTid]; split <;> trivial
    · intro f_frame hprev
      exact mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hprev)
    · intro _
      rw [mtExclMonUnknownOnly_atTid_iff]
      exact exclMonUnknownOnly_unknown
  refine (sep_mono .rfl (mtEntails_of_eq (by rw [regsOwnAt_eq, ← ownMtFrag_op, ← atTid_op]))).trans ?_
  refine hupd.trans (bupd_mono (sep_mono .rfl (mtEntails_of_eq (by rw [atTid_op, ownMtFrag_op, ← regsOwnAt_eq]))))

private theorem status_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).status = s.status := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem pc_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).pc = s.pc + 4#64 := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem mem_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).mem = s.mem := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem tpidr_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).tpidrEl0 = s.tpidrEl0 := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem dit_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).dit = s.dit := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem os_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).os = s.os := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem exclFails_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).exclFails = s.exclFails := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem fpcr_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).fpcr = s.fpcr := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem sve_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).sve = s.sve := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem zvaGranule_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).zvaGranule = s.zvaGranule := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem cacheLine_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).cacheLine = s.cacheLine := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem cpu_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).cpu = s.cpu := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

private theorem exclMon_writeReg_advancePC (s : Arm64.State) (w : RegWidth) (rt : Reg) (v : BitVec 64) :
    ((s.writeReg w rt v).advancePC).exclMon = s.exclMon := by
  simp only [CpuState.advancePC, CpuState.writeReg]; split <;> rfl

/-- Helper: extract a pure fact `φ` from `A ⊢ ⌜φ⌝` while preserving `A ∗ R`. -/
private theorem pure_extract_frame {A R Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ iprop(⌜φ⌝)) (hcont : φ → iprop(A ∗ R) ⊢ Q) : iprop(A ∗ R) ⊢ Q := by
  have h1 : iprop(⌜φ⌝ ∧ A) ⊢ iprop(⌜φ⌝ ∗ A) :=
    (and_mono persistent .rfl).trans (persistently_and_imp_sep.trans (sep_mono persistently_elim .rfl))
  refine (sep_mono ((and_intro h .rfl).trans h1) .rfl).trans ?_
  rw [mtSep_assoc]
  exact mtU_sep_pure_elim_l hcont

/-- Extract `hfetch`, `hregs`, `hcr`, and `hread` from a single-step pre-state carrying `codeWord`,
    `regsOwnAt`, and a byte points-to fragment `fragPtsTo ea dq bs`. -/
private theorem wpOneStep_extract_read
    (prog : Arm64.Program) {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb : AtomSep.MachineRegs} {dq : DFrac} {bs : List (BitVec 8)}
    {Rest Q : MtIPropFor Extra}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hcont : prog.fetchState (ms.toThreadSingle ts) = some inst →
      AtomSep.MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      AtomSep.UserVaMapped ms.shared.mem → MtSigStateInv ms →
      ms.shared.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗
          Rest ∗ ownMtStateAuth ms) ⊢ Q) :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗
        Rest ∗ ownMtStateAuth ms) ⊢ Q := by
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗
      Rest ∗ ownMtStateAuth ms) =
    iprop((ownMtStateAuth ms ∗ codeWord pc word) ∗
      (regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ Rest)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign hdec) fun hfetch => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((ownMtStateAuth ms ∗ codeWord pc word) ∗
      (regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ Rest)) =
    iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗
      (codeWord pc word ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ Rest)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_regs_eq hts) fun hregs => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗
      (codeWord pc word ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ Rest)) =
    iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs))) ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ Rest)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_ptsToBytes_read hts) fun ⟨hva, hsig, hcr, hread⟩ => ?_
  exact (mtEntails_of_eq (by ac_rfl)).trans (hcont hfetch hregs hva hsig hcr hread)

/-- Extract `hfetch`, `hregs`, `hva`, `hsig`, `hcr`, `hread`, and `hcw` for a writable `(.own 1)` byte fragment. -/
private theorem wpOneStep_extract_rw
    (prog : Arm64.Program) {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb : AtomSep.MachineRegs} {bs : List (BitVec 8)}
    {Rest Q : MtIPropFor Extra}
    (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hcont : prog.fetchState (ms.toThreadSingle ts) = some inst →
      AtomSep.MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      AtomSep.UserVaMapped ms.shared.mem → MtSigStateInv ms →
      ms.shared.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      ms.shared.mem.canWrite ea bs.length = true →
      iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) bs)) ∗
          Rest ∗ ownMtStateAuth ms) ⊢ Q) :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) bs)) ∗
        Rest ∗ ownMtStateAuth ms) ⊢ Q := by
  refine wpOneStep_extract_read prog hts hpc halign hdec fun hfetch hregs hva hsig hcr hread => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) bs)) ∗
      Rest ∗ ownMtStateAuth ms) =
    iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) bs))) ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ Rest)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_ptsToBytes_canWrite hlen hts) fun hcw => ?_
  exact (mtEntails_of_eq (by ac_rfl)).trans (hcont hfetch hregs hva hsig hcr hread hcw)

/-- Helper: finalize a non-`SVC #0` `applyThreadSingle` running step inside `wpOneStepModeStop_tot_intro_running`. -/
private theorem finalize_applyThreadSingle_step
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {ms : GhostMtState} {tid os : Tid} {ts : ThreadState}
    {tr : List Arm64.Effect} {inst : Instr} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool} {Post : ThreadNextU → MtIPropFor Extra}
    {PostRes R : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (haw : ts.futexWait = none) (hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec : execThreadPure ms.ms os ts inst = ms.ms.applyThreadSingle os ts s' newMon invOthers)
    (hrun' : s'.status = .Running)
    (hstep_bupd : iprop(R ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
        ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ PostRes))
    (hpost : PostRes ⊢ Post (.runnable s'.pc))
    (hdet : execInstCore inst (ms.toThreadSingle ts) = .det (execInstPure inst (ms.toThreadSingle ts)) := by rfl) :
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms) ⊢
      iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗ ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
        |==> (∃ ms' : GhostMtState,
          ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
          MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
          Post (threadNextU ms' tid) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
          (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else emp))) := by
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms) =
    iprop(ownMtStateAuth ms ∗ (R ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_valid ms) fun ⟨_, hsig⟩ => ?_
  refine pure_extract_frame (ownMtStateAuth_movprfxInv ms) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hdet_exec : (execInst inst (ms.toThreadSingle ts)).Rel (execInstPure inst (ms.toThreadSingle ts)) := by
    unfold execInst
    have hmov' : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov
    rw [hmov', hdet]; rfl
  have hcan : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw :=
    ⟨execThreadPure ms.ms os ts inst, MtStep.exec hge hts_os hrun haw hfetch hnot_svc hdet_exec⟩
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(ownMtStateAuth ms ∗ (R ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms)) =
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms))).trans ?_
  refine emp_sep.2.trans (sep_mono (pure_intro hcan)
    (forall_intro fun ms'_raw => wand_intro (sep_comm.1.trans (mtU_sep_pure_elim_l fun hmt => ?_))))
  have hms' : ms'_raw = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    (mtStep_exec_inv hts_os haw hfetch hnot_svc hmt hmov hdet
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (mtStateWfU_sigTrampolineDepth hwf hts)).trans hexec
  subst hms'
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid := ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
  have htn : threadNextU ms' tid = .runnable s'.pc :=
    threadNextU_applyThreadSingle_running hge hrun'
  have hnext_lt : ¬ (ms'.nextTid > ms.nextTid) := by
    simp [ms', GhostMtState.nextTid, GhostMtState.applyThreadSingle]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
      ownExclMonAuth ms) =
    iprop((∃ rem : Nat, ownTraceChanAuth tr rem) ∗
      (erasedTrace ∗ (R ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms) ∗
        ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))))).trans ?_
  refine sep_exists_right.1.trans (exists_elim fun rem => ?_)
  refine bupd_step (R := iprop((R ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1)))
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem) (mtEntails_of_eq (by ac_rfl)) ?_
  refine bupd_step (R := iprop(((∃ rem', ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem') ∗ erasedTrace) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1)))
    hstep_bupd (mtEntails_of_eq (by ac_rfl)) ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((ownMtStateAuth ms' ∗ ownExclMonAuth ms' ∗ PostRes) ∗
      ((∃ rem', ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem') ∗ erasedTrace) ∗
      ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1)) =
    iprop((∃ rem', ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem') ∗
      (ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms') ∗ PostRes ∗ erasedTrace))).trans ?_
  refine sep_exists_right.1.trans (exists_elim fun rem' => ?_)
  have hinterp := mtStateInterpStop_applyThreadSingle_running (Extra := Extra) (prog := prog) (stop := stop)
    (newMon := newMon) (invOthers := invOthers)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) (rem' := rem') hwf hge hts hrun haw hrun'
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem' ∗
      (ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
        ownExclMonAuth ms') ∗ PostRes ∗ erasedTrace) =
    iprop((ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem' ∗
        blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms') ∗
      PostRes ∗ erasedTrace))).trans ?_
  refine (sep_mono hinterp (sep_elim_left.trans hpost)).trans ?_
  refine Entails.trans ?_ bupd_intro
  refine Entails.trans ?_ (exists_intro ms')
  rw [htn]; simp only [hnext_lt, ite_false]
  exact emp_sep.2.trans (sep_mono (pure_intro ⟨hms'_ms, hrel⟩)
    (sep_mono .rfl (sep_emp.2.trans (sep_mono .rfl (sep_emp.2.trans (sep_mono wokenRegsPoolU_applyThreadSingle .rfl))))))

/-- Shared read-only memory single-step template for `LDARB` / `LDAR`. -/
private theorem wpOneStep_ro_mem_step
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {dq : DFrac} {bs : List (BitVec 8)}
    {rb : AtomSep.MachineRegs} {rwW : RegWidth} {rt : Reg} {res : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hstep : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      ms.threads os = some ts →
      AtomSep.MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      AtomSep.UserVaMapped ms.shared.mem →
      ms.shared.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      execThreadPure ms os ts inst =
        ms.applyThreadSingle os ts (((ms.toThreadSingle ts).writeReg rwW rt res).advancePC) ts.exclMon false)
    (hdet : ∀ (ms : MtState) (ts : ThreadState), execInstCore inst (ms.toThreadSingle ts) = .det (execInstPure inst (ms.toThreadSingle ts)) := by intro _ _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg rwW rt res) ∗
          ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)))) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ erasedTrace) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) =
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗
      (erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms))).trans ?_
  refine wpOneStep_extract_read prog hts hpc halign hdec fun hfetch hregs hva hsig hcr hread => ?_
  let s := ms.toThreadSingle ts
  let s' := (s.writeReg rwW rt res).advancePC
  let R := iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)))
  let PostRes := iprop(codeWord (Extra := Extra) pc word ∗
    regsOwnAt tid (rb.writeReg rwW rt res) ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)))
  refine (mtEntails_of_eq (by dsimp only [R]; ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗
      (erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms) =
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine finalize_applyThreadSingle_step (Post := fun tn =>
      iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg rwW rt res) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs))))
    (PostRes := PostRes) hwf hge hl hrun haw hfetch
    hnot_svc (hstep ms.ms os ts hts_os hregs hva hcr hread)
    (by rw [status_writeReg_advancePC]; exact hrun) ?_ ?_ (hdet ms.ms ts)
  · refine bupd_step (R := iprop(codeWord pc word ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs)) ∗ ownExclMonAuth ms))
      (mtStateAuth_update_regs_apply (s' := s') (newMon := ts.exclMon) (invOthers := false) hts hva hsig
        (by rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg, hregs])
        (mem_writeReg_advancePC ..) (tpidr_writeReg_advancePC ..) (dit_writeReg_advancePC ..)
        (os_writeReg_advancePC ..) (by rw [exclFails_writeReg_advancePC]; exact Nat.le_refl _)
        (hfpcr := fpcr_writeReg_advancePC ..)
        (hmov := fun h => by rw [sve_writeReg_advancePC]; exact h)
        (hzva := zvaGranule_writeReg_advancePC ..)
        (hcache := cacheLine_writeReg_advancePC ..))
      (mtEntails_of_eq (by dsimp only [R]; ac_rfl)) ?_
    refine bupd_step (R := iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' ts.exclMon false) ∗ codeWord pc word ∗
        regsOwnAt tid (rb.writeReg rwW rt res) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq bs))))
      (exclMon_step_ro (ms' := ms.applyThreadSingle tid ts s' ts.exclMon false)
        (mem_writeReg_advancePC s rwW rt res) (Nat.le_refl _)
        (exclMonPreserved_applyThreadSingle hts (Or.inr rfl))) (mtEntails_of_eq (by ac_rfl)) ?_
    exact (mtEntails_of_eq (by dsimp only [PostRes]; ac_rfl)).trans bupd_intro
  · refine sep_elim_right.trans (emp_sep.2.trans (sep_mono (pure_intro ?_) .rfl))
    rw [pc_writeReg_advancePC]; simp [MtState.toThreadSingle, hpc]

/-- Shared RMW single-step template for `LDSETALB`/`LDCLRALB` and `LDSETAL`/`LDCLRAL`. -/
private theorem wpOneStep_rw_mem_step
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {oldBs newBs : List (BitVec 8)}
    {rb : AtomSep.MachineRegs} {r : ExclRes} {rwW : RegWidth} {rt : Reg} {res : BitVec 64}
    (hlen : oldBs.length = newBs.length) (hbound : oldBs.length ≤ 2 ^ 64)
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hstep : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      ms.threads os = some ts →
      AtomSep.MachineRegs.ofState (ms.toThreadSingle ts) = rb →
      AtomSep.UserVaMapped ms.shared.mem →
      ms.shared.mem.canRead ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), ms.shared.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      ms.shared.mem.canWrite ea oldBs.length = true →
      ms.shared.cpu.lse = true →
      execThreadPure ms os ts inst =
        ms.applyThreadSingle os ts
          ((((ms.toThreadSingle ts).storeMem ((ms.toThreadSingle ts).mem.writeBytes ea newBs)).writeReg rwW rt res).advancePC)
          none true)
    (hdet : ∀ (ms : MtState) (ts : ThreadState), execInstCore inst (ms.toThreadSingle ts) = .det (execInstPure inst (ms.toThreadSingle ts)) := by intro _ _; rfl) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg rwW rt res) ∗
          ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) newBs)) ∗
          exclMonAt tid none)) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗ exclMonAt tid r ∗ erasedTrace) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) =
    iprop((ownMtStateAuth ms ∗ mtCpuLse) ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗
        exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)))).trans ?_
  refine pure_extract_frame (ownMtStateAuth_cpuLse ms) fun hlse => ?_
  refine (sep_mono (sep_elim_left (Q := mtCpuLse (Extra := Extra))) .rfl).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(ownMtStateAuth ms ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗
        exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms)) =
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗
      (exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms))).trans ?_
  refine wpOneStep_extract_rw prog hbound hts hpc halign hdec fun hfetch hregs hva hsig hcr hread hcw => ?_
  let s := ms.toThreadSingle ts
  let s' := ((s.storeMem (s.mem.writeBytes ea newBs)).writeReg rwW rt res).advancePC
  let R := iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗ exclMonAt tid r)
  let PostRes := iprop(codeWord (Extra := Extra) pc word ∗
    regsOwnAt tid (rb.writeReg rwW rt res) ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) newBs)) ∗ exclMonAt tid none)
  refine (mtEntails_of_eq (by dsimp only [R]; ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) oldBs)) ∗
      (exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms) =
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine finalize_applyThreadSingle_step (Post := fun tn =>
      iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg rwW rt res) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) newBs)) ∗ exclMonAt tid none))
    (PostRes := PostRes) hwf hge hl hrun haw hfetch
    hnot_svc (hstep ms.ms os ts hts_os hregs hva hcr hread hcw hlse)
    (by rw [status_writeReg_advancePC]; exact hrun) ?_ ?_ (hdet ms.ms ts)
  · refine bupd_step (R := iprop(codeWord pc word ∗ exclMonAt tid r ∗ ownExclMonAuth ms))
      (mtStateAuth_update_regs_writeBytes_apply (s' := s') (newMon := none) (invOthers := true)
        (rb := rb) (rb' := rb.writeReg rwW rt res)
        (oldBs := oldBs) (newBs := newBs) hlen hts hva hsig
        (by rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg]
            exact congrArg (fun r => r.writeReg rwW rt res) hregs)
        (mem_writeReg_advancePC ..) (tpidr_writeReg_advancePC ..) (dit_writeReg_advancePC ..)
        (os_writeReg_advancePC ..) (by rw [exclFails_writeReg_advancePC]; exact Nat.le_refl _)
        (hfpcr_eq := fpcr_writeReg_advancePC ..)
        (hmov := fun h => by rw [sve_writeReg_advancePC]; exact h)
        (hzva := zvaGranule_writeReg_advancePC ..)
        (hcache := cacheLine_writeReg_advancePC ..)
        (hcpu := cpu_writeReg_advancePC ..))
      (mtEntails_of_eq (by dsimp only [R]; ac_rfl)) ?_
    refine bupd_step (R := iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗ codeWord pc word ∗
        regsOwnAt tid (rb.writeReg rwW rt res) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) newBs))))
      (exclMon_step_write (ts := ts) (s' := s') (newMon := none)) (mtEntails_of_eq (by ac_rfl)) ?_
    exact (mtEntails_of_eq (by dsimp only [PostRes]; ac_rfl)).trans bupd_intro
  · refine sep_elim_right.trans (emp_sep.2.trans (sep_mono (pure_intro ?_) .rfl))
    rw [pc_writeReg_advancePC]; simp [CpuState.storeMem, MtState.toThreadSingle, hpc]

/-- Single-step rule for 8-bit load-acquire `LDARB Wt, [Xn]`. -/
public theorem wpOneStep_ldar8
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {b : BitVec 8} {rn rt : Reg} {dq : DFrac} {rb : AtomSep.MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W8 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗ ptsTo8 ea dq b)) := by
  simp only [ptsTo8_eq_atTid tid]
  refine wpOneStep_ro_mem_step halign hdec (by intro h; cases h) fun ms os ts _ hregs hva hcr hread => ?_
  have hread8 : (ms.toThreadSingle ts).mem.read8 ea = b := by
    simpa [MtState.toThreadSingle, show ea + 0#64 = ea by bv_omega] using hread 0 (by simp)
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  have hcr' : (ms.toThreadSingle ts).mem.canRead ea 1 = true := hcr
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead _ hva (by omega) (by omega) hcr'
  have hs' : execInstPure (.ldarStlr .W8 true rn rt) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag,
      MemWidth.isAligned, MemWidth.bytes, Mem.readSized, hcr', hread8]
  unfold execThreadPure applyThreadExec
  rw [hs']
  simp [instrMayWriteMem, exclMon_writeReg_advancePC]; rfl

/-- Single-step rule for 64-bit load-acquire `LDAR Xt, [Xn]` (re-exported publicly by `TreiberStack`). -/
private theorem wpOneStep_ldar64
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {v : BitVec 64} {rn rt : Reg} {dq : DFrac} {rb : AtomSep.MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W64 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W64 rt v) ∗ ptsTo64 ea dq v)) := by
  simp only [ptsTo64_eq_atTid tid]
  refine wpOneStep_ro_mem_step halign hdec (by intro h; cases h) fun ms os ts _ hregs hva hcr hread => ?_
  have hread64 : (ms.toThreadSingle ts).mem.read64 ea = v :=
    read64_of_read8_leBytes64 (fun i hi => hread i (by simpa [leBytes64] using hi))
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  have hcr' : (ms.toThreadSingle ts).mem.canRead ea 8 = true := by simpa [MtState.toThreadSingle, leBytes64] using hcr
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead _ hva (by omega) (by omega) hcr'
  have hs' : execInstPure (.ldarStlr .W64 true rn rt) (ms.toThreadSingle ts) =
      ((ms.toThreadSingle ts).writeReg .W64 rt v).advancePC := by
    simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag,
      isAligned_w64_of_mod8 hea_align, MemWidth.bytes, Mem.readSized, hcr', hread64]
  unfold execThreadPure applyThreadExec
  rw [hs']
  simp [instrMayWriteMem, exclMon_writeReg_advancePC]; rfl

/-- Single-step rule for 8-bit LSE atomic RMW (`LDSETALB`, `LDCLRALB`, etc.), requiring `mtCpuLse` (`FEAT_LSE`). -/
public theorem wpOneStep_atomicRmw8
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {old : BitVec 8} {op : AtomicOp} {acq rel : Bool}
    {rs rn rt : Reg} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw op .W8 acq rel rs rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ ptsTo8 ea (.own 1) old ∗
        exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
          ptsTo8 ea (.own 1) ((evalAtomicOp op .W8 (old.zeroExtend 64) (rb.readReg64 rs)).truncate 8) ∗
          exclMonAt tid none)) := by
  simp only [ptsTo8_eq_atTid tid]
  refine wpOneStep_rw_mem_step rfl (by simp) halign hdec (by intro h; cases h) fun ms os ts _ hregs hva hcr hread hcw hlse => ?_
  have hread8 : (ms.toThreadSingle ts).mem.read8 ea = old := by
    simpa [MtState.toThreadSingle, show ea + 0#64 = ea by bv_omega] using hread 0 (by simp)
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  have hs_rs : (ms.toThreadSingle ts).readReg64 rs = rb.readReg64 rs := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs]
  have hcr' : (ms.toThreadSingle ts).mem.canRead ea 1 = true := hcr
  have hcw' : (ms.toThreadSingle ts).mem.canWrite ea 1 = true := hcw
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead _ hva (by omega) (by omega) hcr'
  have hs' : execInstPure (.atomicRmw op .W8 acq rel rs rn rt) (ms.toThreadSingle ts) =
      (((ms.toThreadSingle ts).storeMem ((ms.toThreadSingle ts).mem.writeBytes ea
        [(evalAtomicOp op .W8 (old.zeroExtend 64) (rb.readReg64 rs)).truncate 8])).writeReg
        .W32 rt (old.zeroExtend 64)).advancePC := by
    simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, hs_rs, huntag,
      show (ms.toThreadSingle ts).cpu.lse = true from hlse,
      MemWidth.isAligned, MemWidth.bytes, Mem.readSized, Mem.writeSized, Mem.writeBytes, hcr', hcw', hread8]
  unfold execThreadPure applyThreadExec
  rw [hs']
  simp [instrMayWriteMem, exclMon_writeReg_advancePC, CpuState.storeMem]

/-- Single-step rule for 64-bit LSE atomic RMW (`LDSETAL`, `LDCLRAL`, etc.), requiring `mtCpuLse` (`FEAT_LSE`). -/
public theorem wpOneStep_atomicRmw64
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {old : BitVec 64} {op : AtomicOp} {acq rel : Bool}
    {rs rn rt : Reg} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw op .W64 acq rel rs rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗
        exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W64 rt old) ∗
          ptsTo64 ea (.own 1) (evalAtomicOp op .W64 old (rb.readReg64 rs)) ∗
          exclMonAt tid none)) := by
  simp only [ptsTo64_eq_atTid tid]
  refine wpOneStep_rw_mem_step (by simp [leBytes64]) (by simp [leBytes64]) halign hdec (by intro h; cases h) fun ms os ts _ hregs hva hcr hread hcw hlse => ?_
  have hread64 : (ms.toThreadSingle ts).mem.read64 ea = old :=
    read64_of_read8_leBytes64 (fun i hi => hread i (by simpa [leBytes64] using hi))
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  have hs_rs : (ms.toThreadSingle ts).readReg64 rs = rb.readReg64 rs := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs]
  have hcr' : (ms.toThreadSingle ts).mem.canRead ea 8 = true := by simpa [MtState.toThreadSingle, leBytes64] using hcr
  have hcw' : (ms.toThreadSingle ts).mem.canWrite ea 8 = true := by simpa [MtState.toThreadSingle, leBytes64] using hcw
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead _ hva (by omega) (by omega) hcr'
  have hs' : execInstPure (.atomicRmw op .W64 acq rel rs rn rt) (ms.toThreadSingle ts) =
      (((ms.toThreadSingle ts).storeMem ((ms.toThreadSingle ts).mem.writeBytes ea
        (leBytes64 (evalAtomicOp op .W64 old (rb.readReg64 rs))))).writeReg
        .W64 rt old).advancePC := by
    simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, hs_rs, huntag,
      show (ms.toThreadSingle ts).cpu.lse = true from hlse,
      isAligned_w64_of_mod8 hea_align, MemWidth.bytes, Mem.readSized, Mem.writeSized,
      AtomSep.write64_eq_writeBytes, hcr', hcw', hread64]
  unfold execThreadPure applyThreadExec
  rw [hs']
  simp [instrMayWriteMem, exclMon_writeReg_advancePC, CpuState.storeMem]

/-- Single-step rule for 64-bit load-exclusive `LDAXR` / `LDXR Xt, [Xn]`. -/
public theorem wpOneStep_ldxr64
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {v : BitVec 64} {acq : Bool} {rn rt : Reg}
    {dq : DFrac} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr .W64 acq rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
        exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W64 rt v) ∗ ptsTo64 ea dq v ∗
          exclMonAt tid (some (ea, leBytes64 v)))) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  simp only [ptsTo64_eq_atTid tid]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗ exclMonAt tid r ∗ erasedTrace) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) =
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗
      (exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms))).trans ?_
  refine wpOneStep_extract_read prog hts hpc halign hdec fun hfetch hregs hva hsig hcr hread => ?_
  let s := ms.toThreadSingle ts
  have hread64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 (fun i hi => hread i (by simpa [leBytes64] using hi))
  have hs_rn : s.readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  let s' := ((s.writeReg .W64 rt v).setExclMon (some ⟨ea, 8⟩)).advancePC
  have hs' : execInstPure (.ldxr .W64 acq rn rt) s = s' := by
    have hcr' : s.mem.canRead ea 8 = true := by simpa [s, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, leBytes64] using hcr
    have huntag : s.untagDataAddr ea = ea :=
      AtomSep.untagDataAddr_eq_of_canRead s hva (by omega) (by omega) hcr'
    simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag, isAligned_w64_of_mod8 hea_align,
      MemWidth.bytes, Mem.readSized, hcr', hread64, s']
  have hrun' : s'.status = .Running := by
    change ((s.writeReg .W64 rt v).advancePC).status = .Running
    rw [status_writeReg_advancePC]; exact hrun
  have hexec : execThreadPure ms.ms os ts (.ldxr .W64 acq rn rt) =
      ms.ms.applyThreadSingle os ts s' (some ⟨ea, (leBytes64 v).length⟩) false := by
    unfold execThreadPure applyThreadExec
    rw [show ms.ms.toThreadSingle ts = s from rfl, hs']
    rfl
  let R := iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗ exclMonAt tid r)
  let PostRes := iprop(codeWord (Extra := Extra) pc word ∗
    regsOwnAt tid (rb.writeReg .W64 rt v) ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗ exclMonAt tid (some (ea, leBytes64 v)))
  refine (mtEntails_of_eq (by dsimp only [R]; ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗
      (exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms) =
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  refine finalize_applyThreadSingle_step (Post := fun tn =>
      iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg .W64 rt v) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗ exclMonAt tid (some (ea, leBytes64 v))))
    (PostRes := PostRes) hwf hge hl hrun haw hfetch (by intro h; cases h) hexec hrun' ?_ ?_
  · refine bupd_step (R := iprop(codeWord pc word ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v))) ∗
        exclMonAt tid r ∗ ownExclMonAuth ms))
      (mtStateAuth_update_regs_apply (s' := s')
        (newMon := some ⟨ea, (leBytes64 v).length⟩) (invOthers := false) hts hva hsig
        (by change AtomSep.MachineRegs.ofState ((s.writeReg .W64 rt v).advancePC) = _; rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg, hregs])
        (mem_writeReg_advancePC s .W64 rt v) (tpidr_writeReg_advancePC s .W64 rt v)
        (dit_writeReg_advancePC s .W64 rt v) (os_writeReg_advancePC s .W64 rt v)
        (by change ((s.writeReg .W64 rt v).advancePC).exclFails.length ≤ _; rw [exclFails_writeReg_advancePC]; exact Nat.le_refl _)
        (hfpcr := fpcr_writeReg_advancePC s .W64 rt v)
        (hmov := fun h => by change ((s.writeReg .W64 rt v).advancePC).sve.pendingMovprfx = none; rw [sve_writeReg_advancePC]; exact h)
        (hzva := zvaGranule_writeReg_advancePC s .W64 rt v)
        (hcache := cacheLine_writeReg_advancePC s .W64 rt v))
      (mtEntails_of_eq (by dsimp only [R]; ac_rfl)) ?_
    refine bupd_step (R := iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s'
        (some ⟨ea, (leBytes64 v).length⟩) false) ∗ codeWord pc word ∗
        regsOwnAt tid (rb.writeReg .W64 rt v) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea dq (leBytes64 v)))))
      (exclMon_step_ldxr (ts := ts) (s' := s')
        (mem_writeReg_advancePC s .W64 rt v) hread) (mtEntails_of_eq (by ac_rfl)) ?_
    exact (mtEntails_of_eq (by dsimp only [PostRes]; ac_rfl)).trans bupd_intro
  · refine sep_elim_right.trans (emp_sep.2.trans (sep_mono (pure_intro ?_) .rfl))
    congr 1
    change ((s.writeReg .W64 rt v).advancePC).pc = _
    rw [pc_writeReg_advancePC]; simp [s, MtState.toThreadSingle, hpc]

/-- Single-step rule for 64-bit store-exclusive `STLXR` / `STXR Ws, Xt, [Xn]`. -/
public theorem wpOneStep_stxr64
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word : BitVec 32} {expected cur : BitVec 64} {rel : Bool}
    {rs rn rt : Reg} {rb : AtomSep.MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr .W64 rel rs rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) (hea_align : ea.toNat % 8 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) cur ∗
        exclMonAt tid (some (ea, leBytes64 expected)) ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ exclMonAt tid none ∗
          ((⌜cur = expected⌝ ∗ regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt)) ∨
           (regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗ ptsTo64 ea (.own 1) cur)))) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  simp only [ptsTo64_eq_atTid tid]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
        exclMonAt tid (some (ea, leBytes64 expected)) ∗ erasedTrace) ∗
      ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) =
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
      (exclMonAt tid (some (ea, leBytes64 expected)) ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms))).trans ?_
  refine wpOneStep_extract_rw prog (by simp [leBytes64]) hts hpc halign hdec fun hfetch hregs hva hsig _ hread hcw => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
      (exclMonAt tid (some (ea, leBytes64 expected)) ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗
      ownMtStateAuth ms) =
    iprop((ownExclMonAuth ms ∗ exclMonAt tid (some (ea, leBytes64 expected))) ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
        erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1))))).trans ?_
  refine pure_extract_frame (exclMon_agree hts) fun hmon_match => ?_
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = ea := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs, hea]
  have hs_rt : s.readReg64 rt = rb.readReg64 rt := by rw [← AtomSep.MachineRegs.readReg64_ofState, hregs]
  have hcw' : s.mem.canWrite ea 8 = true := by simpa [s, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, leBytes64] using hcw
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by omega) (by omega) hcw'
  let R := iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
    ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
    exclMonAt tid (some (ea, leBytes64 expected)))
  refine (mtEntails_of_eq (by dsimp only [R]; ac_rfl :
    iprop((ownExclMonAuth ms ∗ exclMonAt tid (some (ea, leBytes64 expected))) ∗
      (codeWord pc word ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
        erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) =
    iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
      (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms))).trans ?_
  let StxrPost : ThreadNextU → MtIPropFor Extra := fun tn =>
    iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ exclMonAt tid none ∗
      ((⌜cur = expected⌝ ∗ regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
          ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 (rb.readReg64 rt))))) ∨
       (regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗
          ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))))))
  have hfail_step : ∀ (s' : Arm64.State),
      execThreadPure ms.ms os ts (.stxr .W64 rel rs rn rt) = ms.ms.applyThreadSingle os ts s' none false →
      s'.status = .Running → s'.pc = pc + 4#64 →
      AtomSep.MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 →
      s'.mem = ms.shared.mem → s'.tpidrEl0 = ts.tpidrEl0 → s'.dit = ts.dit →
      s'.os = s.os → s'.exclFails.length ≤ ts.exclFails.length →
      (∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank) →
      s'.fpcr = ts.fpcr →
      (ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none) →
      s'.zvaGranule = ms.shared.zvaGranule →
      s'.cacheLine = ms.shared.cacheLine →
      s'.cpu = ms.shared.cpu →
      iprop(R ∗ erasedTrace ∗ ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
        (∃ rem, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
      iprop(⌜∃ ms'_raw, MtStep prog ms.ms os ms'_raw⌝ ∗ ∀ ms'_raw : MtState, ⌜MtStep prog ms.ms os ms'_raw⌝ -∗
        |==> (∃ ms' : GhostMtState,
          ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
          MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
          StxrPost (threadNextU ms' tid) ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
          (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else emp))) :=
    fun s' hexec hrun' hpc' hrb' hmem htpidr hdit hos hlen hicache hfpcr hmov' hzva' hcache' hcpu' => by
      let PostRes := iprop(codeWord (Extra := Extra) pc word ∗ exclMonAt tid none ∗
        regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))))
      refine finalize_applyThreadSingle_step (Post := StxrPost) (PostRes := PostRes)
        hwf hge hl hrun haw hfetch (by intro h; cases h) hexec hrun' ?_ ?_
      · refine bupd_step (R := iprop(codeWord pc word ∗ ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗
            exclMonAt tid (some (ea, leBytes64 expected)) ∗ ownExclMonAuth ms))
          (mtStateAuth_update_regs_apply (s' := s') (newMon := none) (invOthers := false)
            hts hva hsig hrb' hmem htpidr hdit hos hlen hicache hfpcr hmov' hzva' hcache' hcpu')
          (mtEntails_of_eq (by dsimp only [R]; ac_rfl)) ?_
        refine bupd_step (R := iprop(ownMtStateAuth _ ∗ codeWord pc word ∗
            regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗
            ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur))) ∗ ownExclMonAuth ms))
          (exclMon_drop tid _) (mtEntails_of_eq (by ac_rfl)) ?_
        refine bupd_step (R := iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none false) ∗ codeWord pc word ∗ exclMonAt tid none ∗
            regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗
            ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 cur)))))
          (exclMon_step_ro (ms' := ms.applyThreadSingle tid ts s' none false) hmem (Nat.le_refl _)
            (exclMonPreserved_applyThreadSingle hts (Or.inl rfl))) (mtEntails_of_eq (by ac_rfl)) ?_
        exact (mtEntails_of_eq (by dsimp only [PostRes]; ac_rfl)).trans bupd_intro
      · refine sep_elim_right.trans (emp_sep.2.trans (sep_mono (pure_intro (by rw [hpc'])) ?_))
        exact sep_mono .rfl or_intro_r
  cases hmon : ts.exclMon with
  | none =>
    have hsmon : s.exclMon = none := hmon
    let s' := ((s.clearExclMon).writeReg .W32 rs 1#64).advancePC
    refine hfail_step s' ?_ ?_ ?_ ?_
      (mem_writeReg_advancePC ..) (tpidr_writeReg_advancePC ..) (dit_writeReg_advancePC ..)
      (os_writeReg_advancePC ..) (by rw [exclFails_writeReg_advancePC]; exact Nat.le_refl _)
      (fun _ => Nat.le_refl _) (fpcr_writeReg_advancePC ..)
      (fun h => by rw [sve_writeReg_advancePC]; exact h)
      (zvaGranule_writeReg_advancePC ..) (cacheLine_writeReg_advancePC ..) (cpu_writeReg_advancePC ..)
    · have hinst : execInstPure (.stxr .W64 rel rs rn rt) s = s' := by
        simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag,
          isAligned_w64_of_mod8 hea_align, MemWidth.bytes, hcw', hsmon, s']
      unfold execThreadPure applyThreadExec
      rw [show ms.ms.toThreadSingle ts = s from rfl, hinst, hmon]
      have hs'mon : s'.exclMon = none := exclMon_writeReg_advancePC ..
      simp [hs'mon]
    · rw [status_writeReg_advancePC]; exact hrun
    · rw [pc_writeReg_advancePC]; simp [CpuState.clearExclMon, s, MtState.toThreadSingle, hpc]
    · rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 1#64) hregs
  | some mon =>
    have ⟨hmon_eq, hcur_eq⟩ : mon = ⟨ea, 8⟩ ∧ cur = expected := by
      rcases hmon_match with hnone | ⟨hm, hmatch⟩
      · rw [hmon] at hnone; cases hnone
      · rw [hmon, Option.some.injEq] at hm
        refine ⟨hm, leBytes64_inj (List.ext_getElem (by simp [leBytes64]) fun i h1 h2 => ?_)⟩
        exact (hread i h1).symm.trans (hmatch i h2)
    subst hmon_eq
    have hsmon : s.exclMon = some ⟨ea, 8⟩ := hmon
    cases hfail : s.exclWillFail with
    | true =>
      let s' := (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).advancePC
      refine hfail_step s' ?_ ?_ ?_ ?_
        (mem_writeReg_advancePC ..) (tpidr_writeReg_advancePC ..) (dit_writeReg_advancePC ..)
        (os_writeReg_advancePC ..) ?_ (fun _ => Nat.le_refl _) (fpcr_writeReg_advancePC ..)
        (fun h => by rw [sve_writeReg_advancePC]; exact h)
        (zvaGranule_writeReg_advancePC ..) (cacheLine_writeReg_advancePC ..) (cpu_writeReg_advancePC ..)
      · have hinst : execInstPure (.stxr .W64 rel rs rn rt) s = s' := by
          simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag, isAligned_w64_of_mod8 hea_align,
            MemWidth.bytes, hcw', hsmon, hfail, s']
        unfold execThreadPure applyThreadExec
        rw [show ms.ms.toThreadSingle ts = s from rfl, hinst, hmon]
        have hs'mon : s'.exclMon = none := exclMon_writeReg_advancePC ..
        have hhd : ts.exclFails.headD false = true := hfail
        rw [hs'mon, hhd]
        simp only [Option.isSome_some, Bool.not_true, Bool.and_false]
      · rw [status_writeReg_advancePC]; exact hrun
      · rw [pc_writeReg_advancePC]; simp [CpuState.clearExclMon, CpuState.stepExclOracle, s, MtState.toThreadSingle, hpc]
      · rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg]
        exact congrArg (fun r => r.writeReg .W32 rs 1#64) hregs
      · rw [exclFails_writeReg_advancePC]; simp [CpuState.clearExclMon, CpuState.stepExclOracle, s, MtState.toThreadSingle]
    | false =>
      let newW := rb.readReg64 rt
      let s' := (((s.stepExclOracle).storeMem (s.mem.write64 ea newW)).writeReg .W32 rs 0#64).advancePC
      have hrun' : s'.status = .Running := by
        rw [status_writeReg_advancePC]; exact hrun
      have hexec : execThreadPure ms.ms os ts (.stxr .W64 rel rs rn rt) =
          ms.ms.applyThreadSingle os ts s' none true := by
        have hinst : execInstPure (.stxr .W64 rel rs rn rt) s = s' := by
          simp [execInstPure, checkRegSPAligned_of_ne_sp hrn, hs_rn, hs_rt, huntag, isAligned_w64_of_mod8 hea_align,
            MemWidth.bytes, Mem.writeSized, hcw', hsmon, hfail, s', newW]
        unfold execThreadPure applyThreadExec
        rw [show ms.ms.toThreadSingle ts = s from rfl, hinst, hmon]
        have hs'mon : s'.exclMon = none := exclMon_writeReg_advancePC ..
        have hhd : ts.exclFails.headD false = false := hfail
        rw [hs'mon, hrun', hhd]; rfl
      let PostRes := iprop(codeWord (Extra := Extra) pc word ∗ exclMonAt tid none ∗
        regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
        ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 newW))))
      refine finalize_applyThreadSingle_step (Post := StxrPost) (PostRes := PostRes)
        hwf hge hl hrun haw hfetch (by intro h; cases h) hexec hrun' ?_ ?_
      · refine bupd_step (R := iprop(codeWord pc word ∗ exclMonAt tid (some (ea, leBytes64 expected)) ∗ ownExclMonAuth ms))
          (mtStateAuth_update_regs_writeBytes_apply (s' := s') (newMon := none) (invOthers := true)
            (rb := rb) (rb' := rb.writeReg .W32 rs 0#64)
            (oldBs := leBytes64 cur) (newBs := leBytes64 newW)
            (by simp [leBytes64]) hts hva hsig
            (by rw [AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg]
                exact congrArg (fun r => r.writeReg .W32 rs 0#64) hregs)
            (by rw [mem_writeReg_advancePC]; exact AtomSep.write64_eq_writeBytes _ _ _)
            (tpidr_writeReg_advancePC ..) (dit_writeReg_advancePC ..) (os_writeReg_advancePC ..)
            (by rw [exclFails_writeReg_advancePC]; simp [CpuState.storeMem, CpuState.stepExclOracle, s, MtState.toThreadSingle])
            (hfpcr_eq := fpcr_writeReg_advancePC ..)
            (hmov := fun h => by rw [sve_writeReg_advancePC]; exact h)
            (hzva := zvaGranule_writeReg_advancePC ..)
            (hcache := cacheLine_writeReg_advancePC ..)
            (hcpu := cpu_writeReg_advancePC ..))
          (mtEntails_of_eq (by dsimp only [R]; ac_rfl)) ?_
        refine bupd_step (R := iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗ codeWord pc word ∗
            regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
            ownMtFrag (atTid tid (AtomSep.fragPtsTo ea (.own 1) (leBytes64 newW)))))
          (exclMon_step_write (ts := ts) (s' := s') (newMon := none)) (mtEntails_of_eq (by ac_rfl)) ?_
        exact (mtEntails_of_eq (by dsimp only [PostRes]; ac_rfl)).trans bupd_intro
      · refine sep_elim_right.trans (emp_sep.2.trans (sep_mono (pure_intro ?_) ?_))
        · rw [pc_writeReg_advancePC]; simp [CpuState.storeMem, CpuState.stepExclOracle, s, MtState.toThreadSingle, hpc]
        · exact sep_mono .rfl ((emp_sep.2.trans (sep_mono (pure_intro hcur_eq) .rfl)).trans or_intro_l)

end AtomicSteps

/-! ## Section 4: AArch64 Bitset Machine Code, Pure Step Helpers, & Bitmap Predicates -/

section BitsetCode

variable {Extra : Nat → Iris.GFunctor}

/-- 8-bit LSE atomic bit-set (`LDSETALB`): `x0 = base`, `x1 = idx`, returns old bit (`0`/`1`) in `x0`.
    9 instructions; clobbers only `x0, x2, x3, x4` and preserves all callee-saved registers.
```asm
  lsr   x2, x1, #3          // 0xd343fc22
  add   x2, x0, x2          // 0x8b020002
  and   x3, x1, #7          // 0x92400823
  movz  x4, #1              // 0xd2800024
  lsl   x4, x4, x3          // 0x9ac32084
  ldsetalb w4, w0, [x2]     // 0x38e43040
  lsr   x0, x0, x3          // 0x9ac32400
  and   x0, x0, #1          // 0x92400000
  ret                       // 0xd65f03c0
``` -/
@[expose] public def bitsetSetByteLseWords : List (BitVec 32) :=
  [0xd343fc22#32, 0x8b020002#32, 0x92400823#32, 0xd2800024#32, 0x9ac32084#32,
   0x38e43040#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 8-bit LSE atomic bit-clear (`LDCLRALB`): `x0 = base`, `x1 = idx`, returns old bit (`0`/`1`) in `x0`.
    9 instructions; clobbers only `x0, x2, x3, x4`. -/
@[expose] public def bitsetClearByteLseWords : List (BitVec 32) :=
  [0xd343fc22#32, 0x8b020002#32, 0x92400823#32, 0xd2800024#32, 0x9ac32084#32,
   0x38e41040#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 8-bit load-acquire bit-test (`LDARB`): `x0 = base`, `x1 = idx`, returns bit (`0`/`1`) in `x0`.
    7 instructions; clobbers only `x0, x2, x3`. -/
@[expose] public def bitsetTestByteWords : List (BitVec 32) :=
  [0xd343fc22#32, 0x8b020002#32, 0x92400823#32,
   0x08dffc40#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 64-bit LSE atomic bit-set (`LDSETAL`): `x0 = base`, `x1 = idx`, returns old bit (`0`/`1`) in `x0`.
    9 instructions; clobbers only `x0, x2, x3, x4`. -/
@[expose] public def bitsetSetWordLseWords : List (BitVec 32) :=
  [0xd346fc22#32, 0x8b020c02#32, 0x92401423#32, 0xd2800024#32, 0x9ac32084#32,
   0xf8e43040#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 64-bit LSE atomic bit-clear (`LDCLRAL`): `x0 = base`, `x1 = idx`, returns old bit (`0`/`1`) in `x0`.
    9 instructions; clobbers only `x0, x2, x3, x4`. -/
@[expose] public def bitsetClearWordLseWords : List (BitVec 32) :=
  [0xd346fc22#32, 0x8b020c02#32, 0x92401423#32, 0xd2800024#32, 0x9ac32084#32,
   0xf8e41040#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 64-bit load-acquire bit-test (`LDAR`): `x0 = base`, `x1 = idx`, returns bit (`0`/`1`) in `x0`.
    7 instructions; clobbers only `x0, x2, x3`. -/
@[expose] public def bitsetTestWordWords : List (BitVec 32) :=
  [0xd346fc22#32, 0x8b020c02#32, 0x92401423#32,
   0xc8dffc40#32, 0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 64-bit LL/SC atomic bit-set (`LDAXR` + `ORR` + `STLXR` + `CBNZ`): `x0 = base`, `x1 = idx`,
    returns old bit (`0`/`1`) in `x0`. 12 instructions; clobbers only `x0, x2..x6`. -/
@[expose] public def bitsetSetWordLlscWords : List (BitVec 32) :=
  [0xd346fc22#32, 0x8b020c02#32, 0x92401423#32, 0xd2800024#32, 0x9ac32084#32,
   0xc85ffc40#32, 0xaa040005#32, 0xc806fc45#32, 0x35ffffa6#32,
   0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

/-- 64-bit LL/SC atomic bit-clear (`LDAXR` + `BIC` + `STLXR` + `CBNZ`): `x0 = base`, `x1 = idx`,
    returns old bit (`0`/`1`) in `x0`. 12 instructions; clobbers only `x0, x2..x6`. -/
@[expose] public def bitsetClearWordLlscWords : List (BitVec 32) :=
  [0xd346fc22#32, 0x8b020c02#32, 0x92401423#32, 0xd2800024#32, 0x9ac32084#32,
   0xc85ffc40#32, 0x8a240005#32, 0xc806fc45#32, 0x35ffffa6#32,
   0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]

private theorem eval_lsr_x2_x1_3 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xd343fc22#32 rb = some (pc + 4#64, rb.writeReg .W64 .x2 (rb.x1 >>> 3)) := by
  have hdec : Arm64.decode 0xd343fc22#32 = some (.bitfield .W64 .UBFM .x2 .x1 3 63) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalBitfieldPure, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readGpr]
  rw [AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ 3 (by omega)]
  rfl

private theorem eval_add_x2_x0_x2 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x8b020002#32 rb = some (pc + 4#64, rb.writeReg .W64 .x2 (rb.x0 + rb.x2)) := by
  have hdec : Arm64.decode 0x8b020002#32 = some (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_and_x3_x1_7 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x92400823#32 rb = some (pc + 4#64, rb.writeReg .W64 .x3 (rb.x1 &&& 7#64)) := by
  have hdec : Arm64.decode 0x92400823#32 = some (.logicalImm .W64 .AND .x3 .x1 7#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_lsr_x2_x1_6 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xd346fc22#32 rb = some (pc + 4#64, rb.writeReg .W64 .x2 (rb.x1 >>> 6)) := by
  have hdec : Arm64.decode 0xd346fc22#32 = some (.bitfield .W64 .UBFM .x2 .x1 6 63) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalBitfieldPure, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readGpr]
  rw [AtomSep.BV.evalBitfield_W64_UBFM_lsr _ _ 6 (by omega)]
  rfl

private theorem eval_add_x2_x0_x2_lsl3 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x8b020c02#32 rb = some (pc + 4#64, rb.writeReg .W64 .x2 (rb.x0 + (rb.x2 <<< 3))) := by
  have hdec : Arm64.decode 0x8b020c02#32 = some (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 3) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_and_x3_x1_63 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x92401423#32 rb = some (pc + 4#64, rb.writeReg .W64 .x3 (rb.x1 &&& 63#64)) := by
  have hdec : Arm64.decode 0x92401423#32 = some (.logicalImm .W64 .AND .x3 .x1 63#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_movz_x4_1 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xd2800024#32 rb = some (pc + 4#64, rb.writeReg .W64 .x4 1#64) := by
  have hdec : Arm64.decode 0xd2800024#32 = some (.moveWide .W64 .MOVZ .x4 1#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure]

private theorem eval_lsl_x4_x4_x3 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x9ac32084#32 rb =
      some (pc + 4#64, rb.writeReg .W64 .x4 (rb.x4 <<< (rb.x3.toNat % 64))) := by
  have hdec : Arm64.decode 0x9ac32084#32 = some (.dataProc2 .W64 .LSLV .x4 .x4 .x3) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure,
    shift64, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_orr_x5_x0_x4 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xaa040005#32 rb = some (pc + 4#64, rb.writeReg .W64 .x5 (rb.x0 ||| rb.x4)) := by
  have hdec : Arm64.decode 0xaa040005#32 = some (.logicalShift .W64 .ORR .x5 .x0 .x4 .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, shiftVal, shift64,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_bic_x5_x0_x4 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x8a240005#32 rb = some (pc + 4#64, rb.writeReg .W64 .x5 (rb.x0 &&& ~~~rb.x4)) := by
  have hdec : Arm64.decode 0x8a240005#32 = some (.logicalShift .W64 .BIC .x5 .x0 .x4 .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, shiftVal, shift64,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_cbnz_w6_m12_zero (pc : BitVec 64) (rb : AtomSep.MachineRegs)
    (hx6 : rb.x6 = 0#64) :
    evalPureWord? pc 0x35ffffa6#32 rb = some (pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x35ffffa6#32 = some (.cbz .W32 true .x6 (-12#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg32, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readGpr, hx6]

private theorem eval_cbnz_w6_m12_one (pc : BitVec 64) (rb : AtomSep.MachineRegs)
    (hx6 : rb.x6 = 1#64) :
    evalPureWord? pc 0x35ffffa6#32 rb = some (pc + (-12#64), rb) := by
  have hdec : Arm64.decode 0x35ffffa6#32 = some (.cbz .W32 true .x6 (-12#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg32, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readGpr, hx6]

private theorem eval_lsr_x0_x0_x3 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x9ac32400#32 rb =
      some (pc + 4#64, rb.writeReg .W64 .x0 (rb.x0 >>> (rb.x3.toNat % 64))) := by
  have hdec : Arm64.decode 0x9ac32400#32 = some (.dataProc2 .W64 .LSRV .x0 .x0 .x3) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure,
    shift64, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_and_x0_x0_1 (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0x92400000#32 rb = some (pc + 4#64, rb.writeReg .W64 .x0 (rb.x0 &&& 1#64)) := by
  have hdec : Arm64.decode 0x92400000#32 = some (.logicalImm .W64 .AND .x0 .x0 1#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg64,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readGpr]

private theorem eval_ret (pc : BitVec 64) (rb : AtomSep.MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret .x30) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr]

/-- Update a single word `w` inside an `nWords`-word bitmap map. -/
@[expose] public def updateWord {nWords : Nat} (words : Fin nWords → BitVec 64)
    (w : Fin nWords) (v : BitVec 64) : Fin nWords → BitVec 64 :=
  fun u => if u = w then v else words u

/-- Bit `i` inside an `nWords`-word (64-bit little-endian word array) bitmap. -/
@[expose] public def bitmapBit {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) : Bool :=
  (words ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩).getLsbD (i.val % 64)

/-- The set of bit indices currently set (`= 1`) in `words`. -/
@[expose] public def bitmapSet {nWords : Nat} (words : Fin nWords → BitVec 64) : Nat → Prop :=
  fun k => ∃ (hk : k < 64 * nWords), bitmapBit words ⟨k, hk⟩ = true

/-- Contiguous ownership of `nWords` 64-bit words starting at `base`. -/
public def bitmapWords (base : BitVec 64) (nWords : Nat) (words : Fin nWords → BitVec 64) :
    MtIPropFor Extra :=
  bigSepFin nWords (fun w => ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (words w))

/-- Unfolding equality for `bitmapWords` (avoids `@[expose]` height inversion while letting external
    modules introduce `bitmapWords` from `bigSepFin` / `ptsTo64`). -/
public theorem bitmapWords_eq (base : BitVec 64) (nWords : Nat) (words : Fin nWords → BitVec 64) :
    bitmapWords (Extra := Extra) base nWords words =
      bigSepFin nWords (fun w => ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (words w)) := by
  rfl

public instance instTimelessBitmapWords (base : BitVec 64) (nWords : Nat)
    (words : Fin nWords → BitVec 64) :
    Timeless (bitmapWords (Extra := Extra) base nWords words) :=
  bigSepFin_timeless _ fun _ => inferInstance

/-- Focus word `w` out of `bitmapWords`, returning a wand to update it to any `v`. -/
public theorem bitmapWords_focus_word (base : BitVec 64) {nWords : Nat}
    (words : Fin nWords → BitVec 64) (w : Fin nWords) :
    bitmapWords (Extra := Extra) base nWords words ⊢
      iprop(ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (words w) ∗
        (∀ v : BitVec 64, ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v -∗
          bitmapWords base nWords (updateWord words w v))) := by
  unfold bitmapWords
  refine (bigSepFin_extract (fun u => ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * u.val)) (.own 1) (words u)) w).1.trans ?_
  refine sep_mono .rfl (forall_intro fun v => wand_intro ?_)
  have hsub : bigSepSub nWords (fun j => decide (j ≠ w))
      (fun u => ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * u.val)) (.own 1) (words u)) ⊢
      bigSepSub nWords (fun j => decide (j ≠ w))
        (fun u => ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * u.val)) (.own 1) (updateWord words w v u)) :=
    bigSepSub_mono_on fun u hu => by
      have hne : u ≠ w := by simpa using hu
      simp [updateWord, hne]
  refine (sep_mono hsub .rfl).trans (sep_comm.1.trans ?_)
  have hfin := (bigSepFin_extract (fun u => ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * u.val)) (.own 1) (updateWord words w v u)) w).2
  simpa [updateWord] using hfin

/-- Focus byte `(w, j)` out of `bitmapWords`, returning a wand to update it to any `b'`. -/
public theorem bitmapWords_focus_byte (base : BitVec 64) {nWords : Nat}
    (words : Fin nWords → BitVec 64) (w : Fin nWords) (j : Fin 8) :
    bitmapWords (Extra := Extra) base nWords words ⊢
      iprop(ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) (wordByte (words w) j.val) ∗
        (∀ b' : BitVec 8, ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
          bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) := by
  have haddr : base + BitVec.ofNat 64 (8 * w.val) + BitVec.ofNat 64 j.val =
      base + BitVec.ofNat 64 (8 * w.val + j.val) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  refine (bitmapWords_focus_word base words w).trans ?_
  refine (sep_mono (ptsTo64_focus_byte _ (.own 1) (words w) j) .rfl).trans ?_
  rw [haddr, mtSep_assoc]
  refine sep_mono .rfl (forall_intro fun b' => wand_intro ?_)
  have h1 : iprop((∀ b' : BitVec 8, ptsTo8 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (setWordByte (words w) j.val b')) ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b') ⊢
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (setWordByte (words w) j.val b') :=
    (sep_mono (forall_elim b') .rfl).trans (sep_comm.1.trans wand_elim_right)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (setWordByte (words w) j.val b')) ∗
      (∀ v, ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v -∗
        bitmapWords base nWords (updateWord words w v))) ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b') =
    iprop(((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) (setWordByte (words w) j.val b')) ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b') ∗
      (∀ v, ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v -∗
        bitmapWords base nWords (updateWord words w v))))).trans ?_
  exact (sep_mono h1 (forall_elim (setWordByte (words w) j.val b'))).trans wand_elim_right

private theorem getLsbD_one_ne_zero {i : Nat} (hi : i ≠ 0) : (1#64).getLsbD i = false := by
  cases i with
  | zero => contradiction
  | succ n => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem bit_extract_01 (v : BitVec 64) {k : Nat} (hk : k < 64) :
    ((v >>> k) &&& 1#64) = if v.getLsbD k then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases hv : v.getLsbD k
  · simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h0 : i = 0 <;> simp [h0, hv]
  · by_cases h0 : i = 0
    · subst h0; simp [hk, hv]
    · simp [BitVec.getLsbD_and, getLsbD_one_ne_zero h0]

private theorem byte_addr_eq (base idx : BitVec 64) {nWords : Nat} (_hidx : idx.toNat < 64 * nWords) :
    base + (idx >>> 3) = base + BitVec.ofNat 64 (8 * (idx.toNat / 64) + (idx.toNat % 64) / 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hmod : idx.toNat / 8 < 2 ^ 64 := by have := idx.isLt; omega
  have hdiv : 8 * (idx.toNat / 64) + (idx.toNat % 64) / 8 = idx.toNat / 8 := by omega
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdiv, Nat.mod_eq_of_lt hmod]

private theorem word_addr_eq (base idx : BitVec 64) {nWords : Nat}
    (hidx : idx.toNat < 64 * nWords) (hbound : base.toNat + 8 * nWords < 2 ^ 64) :
    base + ((idx >>> 6) <<< 3) = base + BitVec.ofNat 64 (8 * (idx.toNat / 64)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hq : idx.toNat / 64 < nWords := by omega
  have hlt : 8 * (idx.toNat / 64) < 2 ^ 64 := by omega
  have hsh : ((idx >>> 6) <<< 3).toNat = 8 * (idx.toNat / 64) := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have : idx.toNat / 2 ^ 6 * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  rw [hsh]; simp [Nat.mod_eq_of_lt hlt]

private theorem word_addr_align8 (base : BitVec 64) {nWords : Nat} (w : Fin nWords)
    (hbase : base.toNat % 8 = 0) (hbound : base.toNat + 8 * nWords < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * w.val)).toNat % 8 = 0 := by
  have hlt : base.toNat + 8 * w.val < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * w.val < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem bitmapBit_update_set {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (k : Fin (64 * nWords)) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    bitmapBit (updateWord words w (words w ||| (1#64 <<< (i.val % 64)))) k =
      if k = i then true else bitmapBit words k := by
  intro w
  simp only [bitmapBit, updateWord]
  by_cases hwk : (⟨k.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin nWords) = w
  · simp only [hwk, ↓reduceIte]
    have hdiv : k.val / 64 = i.val / 64 := congrArg Fin.val hwk
    by_cases hki : k = i
    · subst hki; simp [show k.val % 64 < 64 by omega]
    · have hmod : k.val % 64 ≠ i.val % 64 := by intro hm; apply hki; ext; omega
      simp [hki]
      by_cases hle : i.val % 64 ≤ k.val % 64
      · simp [hle]; omega
      · simp [hle]
  · simp only [hwk, ↓reduceIte]
    have hki : k ≠ i := fun h => hwk (by subst h; rfl)
    simp [hki]

private theorem bitmapBit_update_clr {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (k : Fin (64 * nWords)) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    bitmapBit (updateWord words w (words w &&& ~~~(1#64 <<< (i.val % 64)))) k =
      if k = i then false else bitmapBit words k := by
  intro w
  simp only [bitmapBit, updateWord]
  by_cases hwk : (⟨k.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin nWords) = w
  · simp only [hwk, ↓reduceIte]
    have hdiv : k.val / 64 = i.val / 64 := congrArg Fin.val hwk
    by_cases hki : k = i
    · subst hki; simp [show k.val % 64 < 64 by omega]
    · have hmod : k.val % 64 ≠ i.val % 64 := by intro hm; apply hki; ext; omega
      simp [hki, show k.val % 64 < 64 by omega]
      by_cases hle : i.val % 64 ≤ k.val % 64
      · intro _; right; omega
      · intro _; left; omega
  · simp only [hwk, ↓reduceIte]
    have hki : k ≠ i := fun h => hwk (by subst h; rfl)
    simp [hki]

private theorem bitmapSet_update_set {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (k : Nat) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    bitmapSet (updateWord words w (words w ||| (1#64 <<< (i.val % 64)))) k ↔
      (k = i.val ∨ bitmapSet words k) := by
  intro w; constructor
  · rintro ⟨hk, hbit⟩
    rw [bitmapBit_update_set words i ⟨k, hk⟩] at hbit
    by_cases hki : (⟨k, hk⟩ : Fin (64 * nWords)) = i
    · exact Or.inl (congrArg Fin.val hki)
    · simp only [hki, ↓reduceIte] at hbit; exact Or.inr ⟨hk, hbit⟩
  · rintro (rfl | ⟨hk, hbit⟩)
    · exact ⟨i.isLt, by rw [bitmapBit_update_set]; simp⟩
    · refine ⟨hk, ?_⟩
      rw [bitmapBit_update_set words i ⟨k, hk⟩]
      by_cases hki : (⟨k, hk⟩ : Fin (64 * nWords)) = i <;> simp [hki, hbit]

private theorem bitmapSet_update_clr {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (k : Nat) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    bitmapSet (updateWord words w (words w &&& ~~~(1#64 <<< (i.val % 64)))) k ↔
      (k ≠ i.val ∧ bitmapSet words k) := by
  intro w; constructor
  · rintro ⟨hk, hbit⟩
    rw [bitmapBit_update_clr words i ⟨k, hk⟩] at hbit
    by_cases hki : (⟨k, hk⟩ : Fin (64 * nWords)) = i
    · simp [hki] at hbit
    · simp only [hki, ↓reduceIte] at hbit
      exact ⟨fun he => hki (Fin.ext he), hk, hbit⟩
  · rintro ⟨hne, hk, hbit⟩
    refine ⟨hk, ?_⟩
    rw [bitmapBit_update_clr words i ⟨k, hk⟩]
    have hki : (⟨k, hk⟩ : Fin (64 * nWords)) ≠ i := fun h => hne (congrArg Fin.val h)
    simp [hki, hbit]

private theorem preservesCalleeRegs_writeReg_caller (rb : AtomSep.MachineRegs) (w : RegWidth)
    {r : Reg} (hr : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x5 ∨ r = .x6) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg w r v) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;>
    simp [PreservesCalleeRegs, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr]

private theorem step_pure_mode {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : iprop(codeWord pc word ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run (A := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb')) (R := iprop(codeWord pc word ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ((mtEntails_of_eq (by ac_rfl)).trans hcont)
  have hdup : iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace) ⊢
      iprop((codeWord pc word ∗ erasedTrace) ∗ (codeWord pc word ∗ erasedTrace)) := persistent_sep_dup.1
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R) =
    iprop((codeWord pc word ∗ erasedTrace) ∗ (regsOwnAt tid rb ∗ R)))).trans ?_
  refine (sep_mono hdup .rfl).trans (mtEntails_of_eq (by ac_rfl :
    iprop(((codeWord pc word ∗ erasedTrace) ∗ (codeWord pc word ∗ erasedTrace)) ∗ (regsOwnAt tid rb ∗ R)) =
    iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace) ∗ (codeWord pc word ∗ erasedTrace ∗ R))))

/-- Step the shared 2-instruction bit extraction suffix (`LSR X0, X0, X3; AND X0, X0, #1`) up to `RET`. -/
private theorem step_bit_suffix_before_ret {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hcont : ∀ rb1 : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb1 →
      rb1.x0 = ((rb.x0 >>> (rb.x3.toNat % 64)) &&& 1#64) →
      iprop(codeWord (pc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 8#64)) :
    iprop(codeWords (Extra := Extra) pc [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  simp only [codeWords_cons, codeWords_nil]
  have ha1 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hp8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  rw [hp8]
  let rb1 := rb.writeReg .W64 .x0 (rb.x0 >>> (rb.x3.toNat % 64))
  let rb2 := rb1.writeReg .W64 .x0 (rb1.x0 &&& 1#64)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc 0x9ac32400#32 ∗ codeWord (pc + 4#64) 0x92400000#32 ∗ codeWord (pc + 8#64) 0xd65f03c0#32 ∗ emp) ∗
      regsOwnAt tid rb ∗ erasedTrace ∗ R) =
    iprop(codeWord pc 0x9ac32400#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x92400000#32 ∗ codeWord (pc + 8#64) 0xd65f03c0#32 ∗ emp ∗ R)))).trans
    (step_pure_mode halign (eval_lsr_x0_x0_x3 pc rb) ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc 0x9ac32400#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x92400000#32 ∗ codeWord (pc + 8#64) 0xd65f03c0#32 ∗ emp ∗ R)) =
    iprop(codeWord (pc + 4#64) 0x92400000#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord pc 0x9ac32400#32 ∗ codeWord (pc + 8#64) 0xd65f03c0#32 ∗ emp ∗ R)))).trans
    (step_pure_mode ha1 (eval_and_x0_x0_1 (pc + 4#64) rb1) ?_)
  rw [hp8]
  have hcal : PreservesCalleeRegs rb rb2 :=
    (preservesCalleeRegs_writeReg_caller rb .W64 (Or.inl rfl) _).trans
      (preservesCalleeRegs_writeReg_caller rb1 .W64 (Or.inl rfl) _)
  have hx0 : rb2.x0 = ((rb.x0 >>> (rb.x3.toNat % 64)) &&& 1#64) := by
    simp [rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 4#64) 0x92400000#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord pc 0x9ac32400#32 ∗ codeWord (pc + 8#64) 0xd65f03c0#32 ∗ emp ∗ R)) =
    iprop((codeWord (pc + 8#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗ R) ∗
      (codeWord (pc + 4#64) 0x92400000#32 ∗ codeWord pc 0x9ac32400#32 ∗ emp)))).trans ?_
  exact sep_elim_left.trans (hcont rb2 hcal hx0)

/-- Execute `RET` in arbitrary `m : WpMode`. -/
private theorem step_ret_mode {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hcont : iprop(regsOwnAt tid rb ∗ R) ⊢ wpModeStop m prog stop tid E rb.x30) :
    iprop(codeWord (Extra := Extra) pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (A := iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb)) (R := R)
    (wpOneStep_evalPureWord halign (eval_ret pc rb)) (mtEntails_of_eq (by ac_rfl)) hcont

/-- Execute `RET` in `.div` mode while stripping `▷ L` via `wpStop_step_run_later`. -/
private theorem step_ret_div_later {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs} {L R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hcont : iprop(regsOwnAt tid rb ∗ L ∗ R) ⊢ wpStop prog stop tid E rb.x30) :
    iprop(codeWord (Extra := Extra) pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗ ▷ L ∗ R) ⊢
      wpStop prog stop tid E pc :=
  wpStop_step_run_later (A := iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb)) (L := L) (R := R)
    (wpOneStep_evalPureWord halign (eval_ret pc rb)) (mtEntails_of_eq (by ac_rfl))
    (sep_elim_right.trans hcont)

/-- Step the 3-instruction byte address prefix (`LSR X2, X1, #3; ADD X2, X0, X2; AND X3, X1, #7`). -/
private theorem step_byte_addr_prefix {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc base idx : BitVec 64} {tail : List (BitVec 32)} {rb : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx)
    (hcont : ∀ rb1 : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb1 →
      rb1.x2 = base + (idx >>> 3) →
      rb1.x3 = idx &&& 7#64 →
      iprop(codeWords (pc + 12#64) tail ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 12#64)) :
    iprop(codeWords (Extra := Extra) pc (0xd343fc22#32 :: 0x8b020002#32 :: 0x92400823#32 :: tail) ∗
        regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  simp only [codeWords_cons]
  have ha1 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have ha2 : (pc + 8#64).toNat % 4 = 0 := by bv_omega
  have hp8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  have hp12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_omega
  rw [hp8, hp12]
  let rb1 := rb.writeReg .W64 .x2 (rb.x1 >>> 3)
  let rb2 := rb1.writeReg .W64 .x2 (rb1.x0 + rb1.x2)
  let rb3 := rb2.writeReg .W64 .x3 (rb2.x1 &&& 7#64)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc 0xd343fc22#32 ∗ codeWord (pc + 4#64) 0x8b020002#32 ∗
        codeWord (pc + 8#64) 0x92400823#32 ∗ codeWords (pc + 12#64) tail) ∗
      regsOwnAt tid rb ∗ erasedTrace ∗ R) =
    iprop(codeWord pc 0xd343fc22#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020002#32 ∗ codeWord (pc + 8#64) 0x92400823#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode halign (eval_lsr_x2_x1_3 pc rb) ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc 0xd343fc22#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020002#32 ∗ codeWord (pc + 8#64) 0x92400823#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop(codeWord (pc + 4#64) 0x8b020002#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord pc 0xd343fc22#32 ∗ codeWord (pc + 8#64) 0x92400823#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode ha1 (eval_add_x2_x0_x2 (pc + 4#64) rb1) ?_)
  rw [hp8]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 4#64) 0x8b020002#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord pc 0xd343fc22#32 ∗ codeWord (pc + 8#64) 0x92400823#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop(codeWord (pc + 8#64) 0x92400823#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020002#32 ∗ codeWord pc 0xd343fc22#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode ha2 (eval_and_x3_x1_7 (pc + 8#64) rb2) ?_)
  rw [hp12]
  have hcal : PreservesCalleeRegs rb rb3 :=
    (preservesCalleeRegs_writeReg_caller rb .W64 (Or.inr (Or.inl rfl)) _).trans
      ((preservesCalleeRegs_writeReg_caller rb1 .W64 (Or.inr (Or.inl rfl)) _).trans
        (preservesCalleeRegs_writeReg_caller rb2 .W64 (Or.inr (Or.inr (Or.inl rfl))) _))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 8#64) 0x92400823#32 ∗ regsOwnAt tid rb3 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020002#32 ∗ codeWord pc 0xd343fc22#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop((codeWords (pc + 12#64) tail ∗ regsOwnAt tid rb3 ∗ erasedTrace ∗ R) ∗
      (codeWord (pc + 8#64) 0x92400823#32 ∗ codeWord (pc + 4#64) 0x8b020002#32 ∗ codeWord pc 0xd343fc22#32)))).trans ?_
  refine sep_elim_left.trans (hcont rb3 hcal ?_ ?_)
  · simp [rb3, rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr, hx0, hx1]
  · simp [rb3, rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr, hx1]

/-- Step the 3-instruction word address prefix (`LSR X2, X1, #6; ADD X2, X0, X2, LSL #3; AND X3, X1, #63`). -/
private theorem step_word_addr_prefix {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc base idx : BitVec 64} {tail : List (BitVec 32)} {rb : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx)
    (hcont : ∀ rb1 : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb1 →
      rb1.x2 = base + ((idx >>> 6) <<< 3) →
      rb1.x3 = idx &&& 63#64 →
      iprop(codeWords (pc + 12#64) tail ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 12#64)) :
    iprop(codeWords (Extra := Extra) pc (0xd346fc22#32 :: 0x8b020c02#32 :: 0x92401423#32 :: tail) ∗
        regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  simp only [codeWords_cons]
  have ha1 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have ha2 : (pc + 8#64).toNat % 4 = 0 := by bv_omega
  have hp8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  have hp12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_omega
  rw [hp8, hp12]
  let rb1 := rb.writeReg .W64 .x2 (rb.x1 >>> 6)
  let rb2 := rb1.writeReg .W64 .x2 (rb1.x0 + (rb1.x2 <<< 3))
  let rb3 := rb2.writeReg .W64 .x3 (rb2.x1 &&& 63#64)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc 0xd346fc22#32 ∗ codeWord (pc + 4#64) 0x8b020c02#32 ∗
        codeWord (pc + 8#64) 0x92401423#32 ∗ codeWords (pc + 12#64) tail) ∗
      regsOwnAt tid rb ∗ erasedTrace ∗ R) =
    iprop(codeWord pc 0xd346fc22#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020c02#32 ∗ codeWord (pc + 8#64) 0x92401423#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode halign (eval_lsr_x2_x1_6 pc rb) ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc 0xd346fc22#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020c02#32 ∗ codeWord (pc + 8#64) 0x92401423#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop(codeWord (pc + 4#64) 0x8b020c02#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord pc 0xd346fc22#32 ∗ codeWord (pc + 8#64) 0x92401423#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode ha1 (eval_add_x2_x0_x2_lsl3 (pc + 4#64) rb1) ?_)
  rw [hp8]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 4#64) 0x8b020c02#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord pc 0xd346fc22#32 ∗ codeWord (pc + 8#64) 0x92401423#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop(codeWord (pc + 8#64) 0x92401423#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020c02#32 ∗ codeWord pc 0xd346fc22#32 ∗ codeWords (pc + 12#64) tail ∗ R)))).trans
    (step_pure_mode ha2 (eval_and_x3_x1_63 (pc + 8#64) rb2) ?_)
  rw [hp12]
  have hcal : PreservesCalleeRegs rb rb3 :=
    (preservesCalleeRegs_writeReg_caller rb .W64 (Or.inr (Or.inl rfl)) _).trans
      ((preservesCalleeRegs_writeReg_caller rb1 .W64 (Or.inr (Or.inl rfl)) _).trans
        (preservesCalleeRegs_writeReg_caller rb2 .W64 (Or.inr (Or.inr (Or.inl rfl))) _))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 8#64) 0x92401423#32 ∗ regsOwnAt tid rb3 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x8b020c02#32 ∗ codeWord pc 0xd346fc22#32 ∗ codeWords (pc + 12#64) tail ∗ R)) =
    iprop((codeWords (pc + 12#64) tail ∗ regsOwnAt tid rb3 ∗ erasedTrace ∗ R) ∗
      (codeWord (pc + 8#64) 0x92401423#32 ∗ codeWord (pc + 4#64) 0x8b020c02#32 ∗ codeWord pc 0xd346fc22#32)))).trans ?_
  refine sep_elim_left.trans (hcont rb3 hcal ?_ ?_)
  · simp [rb3, rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr, hx0, hx1]
  · simp [rb3, rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr, hx1]

/-- Step the 2-instruction bitmask builder (`MOVZ X4, #1; LSL X4, X4, X3`). -/
private theorem step_mask_prefix {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {tail : List (BitVec 32)} {rb : AtomSep.MachineRegs}
    {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hcont : ∀ rb1 : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb1 →
      rb1.x2 = rb.x2 → rb1.x3 = rb.x3 → rb1.x4 = (1#64 <<< (rb.x3.toNat % 64)) →
      iprop(codeWords (pc + 8#64) tail ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 8#64)) :
    iprop(codeWords (Extra := Extra) pc (0xd2800024#32 :: 0x9ac32084#32 :: tail) ∗
        regsOwnAt tid rb ∗ erasedTrace ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  simp only [codeWords_cons]
  have ha1 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hp8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  rw [hp8]
  let rb1 := rb.writeReg .W64 .x4 1#64
  let rb2 := rb1.writeReg .W64 .x4 (rb1.x4 <<< (rb1.x3.toNat % 64))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord pc 0xd2800024#32 ∗ codeWord (pc + 4#64) 0x9ac32084#32 ∗ codeWords (pc + 8#64) tail) ∗
      regsOwnAt tid rb ∗ erasedTrace ∗ R) =
    iprop(codeWord pc 0xd2800024#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x9ac32084#32 ∗ codeWords (pc + 8#64) tail ∗ R)))).trans
    (step_pure_mode halign (eval_movz_x4_1 pc rb) ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord pc 0xd2800024#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord (pc + 4#64) 0x9ac32084#32 ∗ codeWords (pc + 8#64) tail ∗ R)) =
    iprop(codeWord (pc + 4#64) 0x9ac32084#32 ∗ regsOwnAt tid rb1 ∗ erasedTrace ∗
      (codeWord pc 0xd2800024#32 ∗ codeWords (pc + 8#64) tail ∗ R)))).trans
    (step_pure_mode ha1 (eval_lsl_x4_x4_x3 (pc + 4#64) rb1) ?_)
  rw [hp8]
  have hcal : PreservesCalleeRegs rb rb2 :=
    (preservesCalleeRegs_writeReg_caller rb .W64 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _).trans
      (preservesCalleeRegs_writeReg_caller rb1 .W64 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord (pc + 4#64) 0x9ac32084#32 ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗
      (codeWord pc 0xd2800024#32 ∗ codeWords (pc + 8#64) tail ∗ R)) =
    iprop((codeWords (pc + 8#64) tail ∗ regsOwnAt tid rb2 ∗ erasedTrace ∗ R) ∗
      (codeWord (pc + 4#64) 0x9ac32084#32 ∗ codeWord pc 0xd2800024#32)))).trans ?_
  refine sep_elim_left.trans (hcont rb2 hcal ?_ ?_ ?_) <;>
    simp [rb2, rb1, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
      AtomSep.MachineRegs.writeGpr]

end BitsetCode

/-! ## Section 5: Part A — Monotonic Concurrent Bitset (`MonoBitset`) -/

section MonoBitset

variable {Extra : Nat → Iris.GFunctor}

/-- Invariant for a monotonic concurrent bitmap over `nWords` 64-bit words (`64 * nWords` bits):
    owns all `nWords` 64-bit words, authoritative monotone set `monoSetAuth γ (bitmapSet words)`,
    and per-bit payload `P i.val` for every currently-unset bit (`bitmapBit words i = false`). -/
public def monoBitsetInv [InConstG Extra (MonoSetUR Nat)]
    (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ words : Fin nWords → BitVec 64,
    bitmapWords base nWords words ∗
    monoSetAuth γ (bitmapSet words) ∗
    bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => P i.val))

/-- Persistent handle to a monotonic concurrent bitmap at 8-byte-aligned `base` (`nWords` words),
    bundling `mtCpuLse` (`FEAT_LSE`) for LSE set operations. -/
public def isMonoBitset [InConstG Extra (MonoSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗
    inv N.mask (monoBitsetInv γ base nWords P))

/-- Persistent witness that bit `idx` has been set in monotonic bitmap `γ`. -/
public def bitSet [InConstG Extra (MonoSetUR Nat)] (γ : GName) (idx : Nat) : MtIPropFor Extra :=
  monoSetElem γ idx

public instance instPersistentIsMonoBitset [InConstG Extra (MonoSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) :
    Persistent (isMonoBitset (Extra := Extra) N γ base nWords P) := by
  unfold isMonoBitset; infer_instance

public instance instPersistentBitSet [InConstG Extra (MonoSetUR Nat)] (γ : GName) (idx : Nat) :
    Persistent (bitSet (Extra := Extra) γ idx) := by
  unfold bitSet; infer_instance

public instance instTimelessBitSet [InConstG Extra (MonoSetUR Nat)] (γ : GName) (idx : Nat) :
    Timeless (bitSet (Extra := Extra) γ idx) := by
  unfold bitSet; infer_instance

/-- Allocate a monotonic concurrent bitmap from `mtCpuLse`, zeroed memory, and initial per-bit resources `P i`. -/
public theorem monoBitset_alloc [InConstG Extra (MonoSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra)
    (halign : base.toNat % 8 = 0) (hbound : base.toNat + 8 * nWords < 2 ^ 64) :
    iprop(mtCpuLse (Extra := Extra) ∗ bitmapWords base nWords (fun _ => 0#64) ∗
        bigSepFin (64 * nWords) (fun i => P i.val)) ⊢
      AtomSep.MtIris.fupd E E (iprop(∃ γ : GName, isMonoBitset N γ base nWords P)) := by
  have hzero_bit : ∀ i : Fin (64 * nWords), !bitmapBit (fun _ : Fin nWords => 0#64) i = true := by
    intro i; simp [bitmapBit]
  have hzero_set : ∀ k : Nat, (fun _ : Nat => False) k ↔ bitmapSet (fun _ : Fin nWords => 0#64) k := by
    intro k; simp [bitmapSet, bitmapBit]
  refine (emp_sep.2.trans (sep_mono (monoSet_alloc_fupd (α := Nat) E (fun _ : Nat => False)) .rfl)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_elim (sep_exists_right.1.trans (exists_elim fun γ => ?_)))
  have hinv : iprop(monoSetAuth (Extra := Extra) (α := Nat) γ (fun _ : Nat => False) ∗
      bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) ⊢
      monoBitsetInv γ base nWords P := by
    refine (sep_mono (monoSetAuth_congr γ hzero_set) (sep_mono .rfl (bigSepSub_true (64 * nWords) (fun i => P i.val)).2)).trans ?_
    rw [← bigSepSub_congr (fun i => P i.val) hzero_bit]
    refine (mtEntails_of_eq (by ac_rfl)).trans (exists_intro (fun _ : Fin nWords => 0#64))
  refine ((mtEntails_of_eq (by ac_rfl :
      iprop(monoSetAuth (Extra := Extra) (α := Nat) γ (fun _ : Nat => False) ∗
        mtCpuLse ∗ bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) =
      iprop((monoSetAuth γ (fun _ : Nat => False) ∗
        bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) ∗
        mtCpuLse))).trans
    (sep_mono (hinv.trans (later_intro.trans (inv_alloc_ns N E _))) .rfl)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  exact ((mtEntails_of_eq (by ac_rfl :
      iprop(inv N.mask (monoBitsetInv γ base nWords P) ∗ mtCpuLse) =
      iprop(mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)))).trans
    (emp_sep.2.trans (sep_mono (pure_intro (And.intro halign hbound)) .rfl))).trans
    (exists_intro (Ψ := fun γ => isMonoBitset N γ base nWords P) γ)

private theorem monoBitset_open_inv [InConstG Extra (MonoSetUR Nat)]
    (E : CoPset) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) :
    iprop(▷ monoBitsetInv (Extra := Extra) γ base nWords P) ⊢
      AtomSep.MtIris.fupd E E (iprop(∃ words : Fin nWords → BitVec 64,
        bitmapWords base nWords words ∗
        monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val)))) := by
  unfold monoBitsetInv
  refine later_exists.2.trans (exists_elim fun words => ?_)
  refine (later_sep.1.trans (sep_mono .rfl later_sep.1)).trans ?_
  refine (sep_mono (fupd_timeless (E := E)) (sep_mono (fupd_timeless (E := E)) (later_bigSepSub _ _).1)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_elim ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(bitmapWords base nWords words ∗
      AtomSep.MtIris.fupd E E (monoSetAuth γ (bitmapSet words)) ∗
      bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val))) =
    iprop(AtomSep.MtIris.fupd E E (monoSetAuth γ (bitmapSet words)) ∗
      (bitmapWords base nWords words ∗
       bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val)))))).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  exact (mtEntails_of_eq (by ac_rfl)).trans (exists_intro words)

private theorem monoBitset_close_inv [InConstG Extra (MonoSetUR Nat)]
    (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) (words : Fin nWords → BitVec 64) :
    iprop(bitmapWords (Extra := Extra) base nWords words ∗
        monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val))) ⊢
      iprop(▷ monoBitsetInv γ base nWords P) := by
  unfold monoBitsetInv
  refine (sep_mono later_intro (sep_mono later_intro (later_bigSepSub _ _).2)).trans ?_
  refine ((sep_mono .rfl later_sep.2).trans later_sep.2).trans (later_mono ?_)
  exact exists_intro (Ψ := fun w => iprop(bitmapWords base nWords w ∗ monoSetAuth γ (bitmapSet w) ∗
    bigSepSub (64 * nWords) (fun i => !bitmapBit w i) (fun i => P i.val))) words

private theorem updateWord_or_self_of_bit_true {nWords : Nat}
    (words : Fin nWords → BitVec 64) (i : Fin (64 * nWords))
    (hb : bitmapBit words i = true) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    updateWord words w (words w ||| (1#64 <<< (i.val % 64))) = words := by
  intro w; funext u; simp only [updateWord]
  split
  · next hu =>
    subst hu; apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hkm : k = i.val % 64
    · subst hkm
      have hb' : (words w).getLsbD (i.val % 64) = true := hb
      simp [hb', show i.val % 64 < 64 by omega]
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hle : i.val % 64 ≤ k
      · simp [getLsbD_one_ne_zero (show k - i.val % 64 ≠ 0 by omega)]
      · simp [hle]
  · rfl

private theorem monoBitset_step_set_ghost [InConstG Extra (MonoSetUR Nat)]
    (γ : GName) {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (Q : Nat → MtIPropFor Extra) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    let words' := updateWord words w (words w ||| (1#64 <<< (i.val % 64)))
    iprop(monoSetAuth (Extra := Extra) γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => Q k.val)) ⊢
      |==> iprop(monoSetAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val) ∗
        bitSet γ i.val ∗
        (if bitmapBit words i then emp else Q i.val)) := by
  intro w words'
  cases hb : bitmapBit words i
  · have hrem := (bigSepSub_remove (S := fun k => !bitmapBit words k)
      (fun k : Fin (64 * nWords) => Q k.val) i (by simp [hb])).1
    have hcongr : bigSepSub (64 * nWords) (fun j => if j = i then false else !bitmapBit words j) (fun k => Q k.val) =
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val) :=
      bigSepSub_congr _ fun k => by rw [bitmapBit_update_set]; by_cases hki : k = i <;> simp [hki]
    have hins : monoSetAuth (Extra := Extra) γ (bitmapSet words) ⊢
        |==> iprop(monoSetAuth γ (bitmapSet words') ∗ bitSet γ i.val) :=
      (monoSet_insert γ (bitmapSet words) i.val).trans (bupd_mono (sep_mono
        (monoSetAuth_congr γ (fun k => (bitmapSet_update_set words i k).symm)) .rfl))
    refine (sep_mono hins (hrem.trans (mtEntails_of_eq (by rw [hcongr])))).trans ?_
    refine Iris.bupd_frame_right.trans (bupd_mono (mtEntails_of_eq (by simp only [Bool.false_eq_true, ↓reduceIte]; ac_rfl)))
  · have heq : words' = words := updateWord_or_self_of_bit_true words i hb
    rw [heq]
    have hget : monoSetAuth (Extra := Extra) γ (bitmapSet words) ⊢
        |==> iprop(monoSetAuth γ (bitmapSet words) ∗ bitSet γ i.val) :=
      monoSet_elem_get γ ⟨i.isLt, hb⟩
    refine (sep_mono hget .rfl).trans (Iris.bupd_frame_right.trans (bupd_mono ?_))
    simp only [↓reduceIte]
    exact sep_emp.2.trans (mtEntails_of_eq (by ac_rfl))

private theorem wand_elim_pure {φ : Prop} {A : MtIPropFor Extra} (hφ : φ) :
    iprop(⌜φ⌝ -∗ A) ⊢ A :=
  (emp_sep.2.trans (sep_mono (pure_intro hφ) .rfl)).trans wand_elim_right

private theorem fupd_strip_cond_timeless {E : CoPset} {Q : MtIPropFor Extra} [Timeless Q]
    (p : Prop) [Decidable p] :
    (if p then iprop(▷ Q) else iprop(emp)) ⊢
      AtomSep.MtIris.fupd E E (if p then Q else iprop(emp)) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact fupd_timeless
  · simp only [hp, ↓reduceIte]; exact AtomSep.MtIris.fupd_intro

private theorem fupd_strip_cond_lc {E : CoPset} {Q : MtIPropFor Extra}
    (p : Prop) [Decidable p] :
    iprop((£ 1 : MtIPropFor Extra) ∗ (if p then ▷ Q else emp)) ⊢
      AtomSep.MtIris.fupd E E (if p then Q else iprop(emp)) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact Iris.BI.wand_elim (Iris.BI.wand_entails (Iris.lc_fupd_elim_later (E := E)))
  · simp only [hp, ↓reduceIte]; exact sep_elim_right.trans AtomSep.MtIris.fupd_intro

private theorem step_ret_strip_cond_div
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : AtomSep.MachineRegs}
    {Q R : MtIPropFor Extra} (p : Prop) [Decidable p]
    (halign : pc.toNat % 4 = 0)
    (hcont : iprop(regsOwnAt tid rb ∗ (if p then Q else emp) ∗ R) ⊢
      wpStop prog stop tid E rb.x30) :
    iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (if p then ▷ Q else emp) ∗ R) ⊢
      wpStop prog stop tid E pc := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at hcont ⊢
    exact step_ret_div_later halign hcont
  · simp only [hp, ↓reduceIte] at hcont ⊢
    rw [← wpModeStop_div] at hcont ⊢
    exact step_ret_mode (R := iprop(emp ∗ R)) halign hcont

private theorem elim_ret_mono_cont
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {rb rb' : AtomSep.MachineRegs}
    {W Q : MtIPropFor Extra}
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ W ∗
        (if rb'.x0 = 0#64 then Q else emp) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗
          ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
          (if rb''.x0 = 0#64 then Q else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E rb'.x30 := by
  rw [hcal.x30_eq]
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (forall_elim rb'))))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_elim_pure hcal))))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_elim_pure h01))))).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp) ∗
      (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗
        wpModeStop m prog stop tid E rb.x30)) =
    iprop((regsOwnAt tid rb' ∗ (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((exclMonAt tid none -∗ W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp)) =
    iprop((exclMonAt tid none ∗ (exclMonAt tid none -∗ W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      W ∗ (if rb'.x0 = 0#64 then Q else emp)) =
    iprop((W ∗ (W -∗ (if rb'.x0 = 0#64 then Q else emp) -∗ wpModeStop m prog stop tid E rb.x30)) ∗
      (if rb'.x0 = 0#64 then Q else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  exact (mtEntails_of_eq (by ac_rfl :
    iprop(((if rb'.x0 = 0#64 then Q else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      (if rb'.x0 = 0#64 then Q else emp)) =
    iprop((if rb'.x0 = 0#64 then Q else emp) ∗
      ((if rb'.x0 = 0#64 then Q else emp) -∗ wpModeStop m prog stop tid E rb.x30)))).trans wand_elim_right

private theorem ret_mono_timeless
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {W Q : MtIPropFor Extra} [Timeless Q]
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
          (if rb''.x0 = 0#64 then Q else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
      (if rb''.x0 = 0#64 then Q else emp) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗ K0) ⊢ _
  refine wpModeStop_fupd_step (A := if rb'.x0 = 0#64 then iprop(▷ Q) else iprop(emp))
    (B := if rb'.x0 = 0#64 then Q else iprop(emp))
    (R := iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ W ∗ K0))
    (fupd_strip_cond_timeless (E := E) (rb'.x0 = 0#64)) (mtEntails_of_eq (by ac_rfl)) ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((if rb'.x0 = 0#64 then Q else emp) ∗
      (codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ W ∗ K0)) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp) ∗ K0)))).trans ?_
  exact step_ret_mode halign (elim_ret_mono_cont hcal h01)

private theorem ret_mono_lc
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {W Q : MtIPropFor Extra}
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗
        ((£ 1 : MtIPropFor Extra) ∗
          (∀ rb'' : AtomSep.MachineRegs,
            ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
            regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
            (if rb''.x0 = 0#64 then Q else emp) -∗
            wpModeStop m prog stop tid E rb.x30))) ⊢
      wpModeStop m prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
      (if rb''.x0 = 0#64 then Q else emp) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗
    ((£ 1 : MtIPropFor Extra) ∗ K0)) ⊢ _
  refine wpModeStop_fupd_step
    (A := iprop((£ 1 : MtIPropFor Extra) ∗ (if rb'.x0 = 0#64 then ▷ Q else emp)))
    (B := if rb'.x0 = 0#64 then Q else iprop(emp))
    (R := iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ W ∗ K0))
    (fupd_strip_cond_lc (E := E) (rb'.x0 = 0#64)) (mtEntails_of_eq (by ac_rfl)) ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((if rb'.x0 = 0#64 then Q else emp) ∗
      (codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ W ∗ K0)) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp) ∗ K0)))).trans ?_
  exact step_ret_mode halign (elim_ret_mono_cont hcal h01)

private theorem ret_mono_div
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {W Q : MtIPropFor Extra}
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
          (if rb''.x0 = 0#64 then Q else emp) -∗
          wpModeStop .div prog stop tid E rb.x30)) ⊢
      wpModeStop .div prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ W -∗
      (if rb''.x0 = 0#64 then Q else emp) -∗
      wpModeStop .div prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗ K0) ⊢ _
  rw [wpModeStop_div]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then ▷ Q else emp) ∗ K0) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (if rb'.x0 = 0#64 then ▷ Q else emp) ∗ (exclMonAt tid none ∗ W ∗ K0)))).trans ?_
  refine step_ret_strip_cond_div (rb'.x0 = 0#64) halign ?_
  rw [← wpModeStop_div]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ (if rb'.x0 = 0#64 then Q else emp) ∗ (exclMonAt tid none ∗ W ∗ K0)) =
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ W ∗ (if rb'.x0 = 0#64 then Q else emp) ∗ K0))).trans ?_
  exact elim_ret_mono_cont (m := .div) hcal h01

private theorem wpStop_loeb_at {α : Type}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : α → MtIPropFor Extra}
    (h : ∀ x : α, iprop(▷ (∀ y : α, P y -∗ wpStop prog stop tid E pc) ∗ P x) ⊢
      wpStop prog stop tid E pc) :
    ∀ x : α, P x ⊢ wpStop prog stop tid E pc := by
  have hall : (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(∀ x : α, P x -∗ wpStop prog stop tid E pc) :=
    mtU_loeb (forall_intro fun x => Iris.BI.wand_intro (h x))
  intro x
  exact emp_sep.2.trans ((sep_mono hall .rfl).trans ((sep_mono (forall_elim x) .rfl).trans wand_elim_left))

private theorem pers_dup_extract {A B : MtIPropFor Extra} [Persistent A] (h : A ⊢ B) :
    A ⊢ iprop(B ∗ A) :=
  persistent_sep_dup.1.trans (sep_mono h .rfl)

private theorem mtSep_or_l {A B C D : MtIPropFor Extra}
    (h1 : iprop(A ∗ C) ⊢ D) (h2 : iprop(B ∗ C) ⊢ D) :
    iprop((A ∨ B) ∗ C) ⊢ D :=
  (sep_mono (or_elim (Iris.BI.wand_intro h1) (Iris.BI.wand_intro h2)) .rfl).trans wand_elim_left

private theorem updateWord_self {nWords : Nat} (words : Fin nWords → BitVec 64) (w : Fin nWords) :
    updateWord words w (words w) = words := by
  funext u; simp only [updateWord]; split
  · next hu => subst hu; rfl
  · rfl

private theorem setWordByte_wordByte (w : BitVec 64) (j : Fin 8) :
    setWordByte w j.val (wordByte w j.val) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [setWordByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, _root_.decide_true, Bool.true_and]
  by_cases hge : 8 * j.val ≤ k
  · have hnlt : ¬ k < 8 * j.val := by omega
    by_cases hlt : k - 8 * j.val < 8
    · have hwb := wordByte_getLsbD w j hlt
      have hadd : 8 * j.val + (k - 8 * j.val) = k := by omega
      rw [hadd] at hwb
      simp only [hnlt, _root_.decide_false, Bool.not_false, Bool.true_and,
        show k - 8 * j.val < 64 by omega, _root_.decide_true, hwb]
      cases w.getLsbD k <;> simp
    · have hff : (0xff#64).getLsbD (k - 8 * j.val) = false := by
        simp only [BitVec.getLsbD_ofNat, show k - 8 * j.val < 64 by omega, _root_.decide_true, Bool.true_and]
        have hpow : 2 ^ 8 ≤ 2 ^ (k - 8 * j.val) := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : 255 / 2 ^ (k - 8 * j.val) = 0 := Nat.div_eq_of_lt (by omega)
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have hwb : (wordByte w j.val).getLsbD (k - 8 * j.val) = false := by
        rw [BitVec.getLsbD]
        have hpow : 2 ^ 8 ≤ 2 ^ (k - 8 * j.val) := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt2 : (wordByte w j.val).toNat < 2 ^ (k - 8 * j.val) := by
          have := (wordByte w j.val).isLt; omega
        exact Nat.testBit_lt_two_pow hlt2
      simp [hnlt, hff, hwb]
  · have hltj : k < 8 * j.val := by omega
    simp [hltj]

private theorem elim_ret_test_cont
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {rb rb' : AtomSep.MachineRegs}
    {W : MtIPropFor Extra}
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(regsOwnAt tid rb' ∗ (if rb'.x0 = 1#64 then W else emp) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗
          ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗
          (if rb''.x0 = 1#64 then W else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E rb'.x30 := by
  rw [hcal.x30_eq]
  refine (sep_mono .rfl (sep_mono .rfl (forall_elim rb'))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (wand_elim_pure hcal))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (wand_elim_pure h01))).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ (if rb'.x0 = 1#64 then W else emp) ∗
      (regsOwnAt tid rb' -∗ (if rb'.x0 = 1#64 then W else emp) -∗ wpModeStop m prog stop tid E rb.x30)) =
    iprop((regsOwnAt tid rb' ∗ (regsOwnAt tid rb' -∗ (if rb'.x0 = 1#64 then W else emp) -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ (if rb'.x0 = 1#64 then W else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  exact (mtEntails_of_eq (by ac_rfl :
    iprop(((if rb'.x0 = 1#64 then W else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      (if rb'.x0 = 1#64 then W else emp)) =
    iprop((if rb'.x0 = 1#64 then W else emp) ∗
      ((if rb'.x0 = 1#64 then W else emp) -∗ wpModeStop m prog stop tid E rb.x30)))).trans wand_elim_right

private theorem monoBitset_step_test_ghost [InConstG Extra (MonoSetUR Nat)]
    (γ : GName) {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) :
    monoSetAuth (Extra := Extra) γ (bitmapSet words) ⊢
      |==> iprop(monoSetAuth γ (bitmapSet words) ∗
        (if bitmapBit words i then bitSet γ i.val else emp)) := by
  cases hb : bitmapBit words i
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact sep_emp.2.trans bupd_intro
  · simp only [↓reduceIte]; exact monoSet_elem_get γ ⟨i.isLt, hb⟩

private theorem monoBitset_set_byte_lse_before_ret [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    {K : MtIPropFor Extra}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords)
    (hret : ∀ rb' : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb' →
      (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) →
      iprop(codeWord (fnPc + 32#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ bitSet γ idx.toNat ∗
        (if rb'.x0 = 0#64 then ▷ P idx.toNat else emp) ∗ K) ⊢
        wpModeStop m prog stop tid E (fnPc + 32#64)) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢
      wpModeStop m prog stop tid E fnPc := by
  unfold isMonoBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetSetByteLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetSetByteLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => ?_
  unfold bitsetSetByteLseWords
  refine step_byte_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let j : Fin 8 := ⟨(idx.toNat % 64) / 8, by omega⟩
  let b : Nat := idx.toNat % 8
  have hb8 : b < 8 := by dsimp [b]; omega
  have hbit_eq : 8 * j.val + b = idx.toNat % 64 := by dsimp [j, b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]; omega
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val + j.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact byte_addr_eq base idx hidx
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K) =
    iprop(inv N.mask (monoBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))) ?_
  refine (sep_mono (monoBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_byte base words w j) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldB := wordByte (words w) j.val
  let newB : BitVec 8 := (evalAtomicOp .SET .W8 (oldB.zeroExtend 64) (rb2.readReg64 .x4)).truncate 8
  have hnewB : newB = oldB ||| (1#8 <<< b) := by
    simp only [newB, evalAtomicOp_set8, hx4_val]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, hk]
  have hnewWord : setWordByte (words w) j.val newB = words w ||| (1#64 <<< (idx.toNat % 64)) := by
    rw [hnewB, setWordByte_or_bit (words w) j hb8, hbit_eq]
  let words' := updateWord words w (words w ||| (1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W32 .x0 (oldB.zeroExtend 64)
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none))
    (R := iprop((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_atomicRmw8 ha20 (by decide : Arm64.decode 0x38e43040#32 = some (.atomicRmw .SET .W8 true true .x4 .x2 .x0)) (by decide) hea)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
          (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
            bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
          monoSetAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗
            (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
              bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
            monoSetAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo8 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newB)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewWord]
  have hghost := (monoBitset_step_set_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none) ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop((monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
        (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
          bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((monoSetAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val)) ∗
        bitSet γ i.val ∗ (if bitmapBit words i then emp else ▷ P i.val)) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop((bitmapWords base nWords words' ∗ monoSetAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
        (if bitmapBit words i then emp else ▷ P i.val) ∗ K)))).trans ?_
  refine sep_mono (monoBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hbit_x0 : rb4.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb3_x0 : rb3.x0 = oldB.zeroExtend 64 := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ (by omega)]
    have hlsb : (oldB.zeroExtend 64).getLsbD b = bitmapBit words i := by
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show b < 64 by omega, _root_.decide_true,
        Bool.true_and, oldB, wordByte_getLsbD (words w) j hb8, hbit_eq, bitmapBit, w, i]
    rw [hlsb]
  have h01 : rb4.x0 = 0#64 ∨ rb4.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then (iprop(emp) : MtIPropFor Extra) else iprop(▷ P i.val)) =
      (if rb4.x0 = 0#64 then iprop(▷ P idx.toNat) else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W32 (Or.inl rfl) _).trans hcal4))
  exact hret rb4 hcal_all h01

/-- 8-bit LSE monotonic bit-set (`LDSETALB`), mode-polymorphic (`m : WpMode`), arbitrary `P`:
    returns old bit (`0`/`1`) in `x0`, ALWAYS delivers persistent `bitSet γ idx.toNat`, and
    delivers `▷ P idx.toNat` on the winning first set (`rb'.x0 = 0#64`). -/
public theorem monoBitset_set_byte_lse_later [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then ▷ P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact step_ret_mode (by bv_omega) (elim_ret_mono_cont hcal h01)

/-- 8-bit LSE monotonic bit-set (`LDSETALB`), mode-polymorphic, timeless `P idx.toNat`. -/
public theorem monoBitset_set_byte_lse_timeless [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} [Timeless (P idx.toNat)]
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_timeless (by bv_omega) hcal h01

/-- 8-bit LSE monotonic bit-set (`LDSETALB`), mode-polymorphic, arbitrary `P` using one later credit `£ 1`. -/
public theorem monoBitset_set_byte_lse_lc [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ (£ 1 : MtIPropFor Extra) ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_lc (by bv_omega) hcal h01

/-- 8-bit LSE monotonic bit-set (`LDSETALB`) in `.div` mode (`wpStop`), arbitrary `P` without `£ 1`. -/
public theorem monoBitset_set_byte_lse [InConstG Extra (MonoSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  refine monoBitset_set_byte_lse_before_ret (m := .div) halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_div (by bv_omega) hcal h01

private theorem monoBitset_set_word_lse_before_ret [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    {K : MtIPropFor Extra}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords)
    (hret : ∀ rb' : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb' →
      (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) →
      iprop(codeWord (fnPc + 32#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ bitSet γ idx.toNat ∗
        (if rb'.x0 = 0#64 then ▷ P idx.toNat else emp) ∗ K) ⊢
        wpModeStop m prog stop tid E (fnPc + 32#64)) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢
      wpModeStop m prog stop tid E fnPc := by
  unfold isMonoBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetSetWordLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetSetWordLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => ?_
  unfold bitsetSetWordLseWords
  refine step_word_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  have hb64 : b < 64 := by dsimp [b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact word_addr_eq base idx hidx hbound
  have hea_align : (base + BitVec.ofNat 64 (8 * w.val)).toNat % 8 = 0 :=
    word_addr_align8 base w hbase_align hbound
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K) =
    iprop(inv N.mask (monoBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))) ?_
  refine (sep_mono (monoBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words w) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldW := words w
  let newW : BitVec 64 := evalAtomicOp .SET .W64 oldW (rb2.readReg64 .x4)
  have hnewW : newW = oldW ||| (1#64 <<< b) := by
    simp only [newW, evalAtomicOp_set64, hx4_val]
  let words' := updateWord words w (words w ||| (1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W64 .x0 oldW
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none))
    (R := iprop((∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_atomicRmw64 ha20 (by decide : Arm64.decode 0xf8e43040#32 = some (.atomicRmw .SET .W64 true true .x4 .x2 .x0)) (by decide) hea hea_align)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
          (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
            bitmapWords base nWords (updateWord words w v'))) ∗
          monoSetAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗
            (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
              bitmapWords base nWords (updateWord words w v')) ∗
            monoSetAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v'))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newW)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewW, oldW, b]
  have hghost := (monoBitset_step_set_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none) ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop((monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
        (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
          bitmapWords base nWords (updateWord words w v'))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((monoSetAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val)) ∗
        bitSet γ i.val ∗ (if bitmapBit words i then emp else ▷ P i.val)) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop((bitmapWords base nWords words' ∗ monoSetAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
        (if bitmapBit words i then emp else ▷ P i.val) ∗ K)))).trans ?_
  refine sep_mono (monoBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hbit_x0 : rb4.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb3_x0 : rb3.x0 = oldW := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ hb64]
    rfl
  have h01 : rb4.x0 = 0#64 ∨ rb4.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then (iprop(emp) : MtIPropFor Extra) else iprop(▷ P i.val)) =
      (if rb4.x0 = 0#64 then iprop(▷ P idx.toNat) else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W64 (Or.inl rfl) _).trans hcal4))
  exact hret rb4 hcal_all h01

/-- 64-bit LSE monotonic bit-set (`LDSETAL`), mode-polymorphic, arbitrary `P` (`▷ P idx.toNat` on first set). -/
public theorem monoBitset_set_word_lse_later [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then ▷ P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_word_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact step_ret_mode (by bv_omega) (elim_ret_mono_cont hcal h01)

/-- 64-bit LSE monotonic bit-set (`LDSETAL`), mode-polymorphic, timeless `P idx.toNat`. -/
public theorem monoBitset_set_word_lse_timeless [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} [Timeless (P idx.toNat)]
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_word_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_timeless (by bv_omega) hcal h01

/-- 64-bit LSE monotonic bit-set (`LDSETAL`), mode-polymorphic, arbitrary `P` using one later credit `£ 1`. -/
public theorem monoBitset_set_word_lse_lc [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ (£ 1 : MtIPropFor Extra) ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine monoBitset_set_word_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_lc (by bv_omega) hcal h01

/-- 64-bit LSE monotonic bit-set (`LDSETAL`) in `.div` mode (`wpStop`), arbitrary `P` without `£ 1`. -/
public theorem monoBitset_set_word_lse [InConstG Extra (MonoSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  refine monoBitset_set_word_lse_before_ret (m := .div) halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_mono_div (by bv_omega) hcal h01

/-- Loop body helper for 64-bit LL/SC monotonic bit-set (`LDAXR`+`ORR`+`STLXR`+`CBNZ`) with
    bundled persistent context `Ctx` to keep separation-logic framing O(1). -/
private theorem monoBitset_set_word_llsc_loop [InConstG Extra (MonoSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs}
    {Ctx K : MtIPropFor Extra} [Persistent Ctx]
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hidx : idx.toNat < 64 * nWords)
    (hbase_align : base.toNat % 8 = 0) (hbound : base.toNat + 8 * nWords < 2 ^ 64)
    (hLd : Ctx ⊢ codeWord (fnPc + 20#64) 0xc85ffc40#32)
    (hOrr : Ctx ⊢ codeWord (fnPc + 24#64) 0xaa040005#32)
    (hSt : Ctx ⊢ codeWord (fnPc + 28#64) 0xc806fc45#32)
    (hBr : Ctx ⊢ codeWord (fnPc + 32#64) 0x35ffffa6#32)
    (hTail : Ctx ⊢ codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32])
    (hIV : Ctx ⊢ inv N.mask (monoBitsetInv γ base nWords P))
    (hTr : Ctx ⊢ erasedTrace)
    (hK : K = iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
      (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
      wpModeStop .div prog stop tid E rb.x30)) :
    let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    let b : Nat := idx.toNat % 64
    let ea : BitVec 64 := base + BitVec.ofNat 64 (8 * w.val)
    ∀ st : AtomSep.MachineRegs × ExclRes,
      iprop(⌜st.1.x2 = ea ∧ st.1.x3 = BitVec.ofNat 64 b ∧ st.1.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb st.1⌝ ∗
        Ctx ∗ regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ K) ⊢
      wpStop prog stop tid E (fnPc + 20#64) := by
  intro w b ea
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  have hb64 : b < 64 := by dsimp [b]; omega
  have hea_align : ea.toNat % 8 = 0 := word_addr_align8 base w hbase_align hbound
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have ha28 : (fnPc + 28#64).toNat % 4 = 0 := by bv_omega
  have ha32 : (fnPc + 32#64).toNat % 4 = 0 := by bv_omega
  have ha36 : (fnPc + 36#64).toNat % 4 = 0 := by bv_omega
  have ha44 : (fnPc + 44#64).toNat % 4 = 0 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp28 : fnPc + 24#64 + 4#64 = fnPc + 28#64 := by bv_omega
  have hp32 : fnPc + 28#64 + 4#64 = fnPc + 32#64 := by bv_omega
  have hp36 : fnPc + 32#64 + 4#64 = fnPc + 36#64 := by bv_omega
  have hp44 : fnPc + 36#64 + 8#64 = fnPc + 44#64 := by bv_omega
  have hpBack : fnPc + 32#64 + (-12#64) = fnPc + 20#64 := by bv_omega
  let loopP : AtomSep.MachineRegs × ExclRes → MtIPropFor Extra := fun st =>
    iprop(⌜st.1.x2 = ea ∧ st.1.x3 = BitVec.ofNat 64 b ∧ st.1.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb st.1⌝ ∗
      Ctx ∗ regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : AtomSep.MachineRegs × ExclRes, loopP y -∗ wpStop prog stop tid E (fnPc + 20#64))
  have hCtx_ld : Ctx ⊢ iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hLd).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_orr : Ctx ⊢ iprop(codeWord (fnPc + 24#64) 0xaa040005#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hOrr).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_st : Ctx ⊢ iprop(codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hSt).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_br : Ctx ⊢ iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hBr).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_tail : Ctx ⊢ iprop(codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace) :=
    (pers_dup_extract hTail).trans (sep_mono .rfl hTr)
  refine wpStop_loeb_at (P := loopP) fun ⟨rb_l, r_l⟩ => ?_
  change iprop(▷ IH ∗ (⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
    Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)) ⊢ _
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(▷ IH ∗ (⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
      Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)) =
    iprop(⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
      (▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hl_x2, hl_x3, hl_x4, hl_cal⟩ => ?_
  -- +20: LDAXR X0, [X2]
  rw [← wpModeStop_div]
  refine wpModeStop_step_inv (m := .div) (I := monoBitsetInv γ base nWords P)
    (R := iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)) hsub
    ((mtEntails_of_eq (by ac_rfl :
      iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K) =
      iprop(Ctx ∗ (▷ IH ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)))).trans
      ((sep_mono (pers_dup_extract hIV) .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  refine (sep_mono (monoBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words0 => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words0 ∗ monoSetAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val))) ∗
      ▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K) =
    iprop(bitmapWords base nWords words0 ∗ Ctx ∗
      (monoSetAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
        ▷ IH ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words0 w) (sep_mono hCtx_ld .rfl)).trans ?_
  let w0 := words0 w
  let rb_ld := rb_l.writeReg .W64 .x0 w0
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ regsOwnAt tid rb_l ∗ ptsTo64 ea (.own 1) w0 ∗
      exclMonAt tid r_l ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb_ld ∗ ptsTo64 ea (.own 1) w0 ∗ exclMonAt tid (some (ea, leBytes64 w0))))
    (R := iprop((∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v')) ∗
      monoSetAuth γ (bitmapSet words0) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
      ▷ IH ∗ Ctx ∗ K))
    (wpOneStep_ldxr64 ha20 (by decide : Arm64.decode 0xc85ffc40#32 = some (.ldxr .W64 true .x2 .x0)) (by decide) (by rw [show rb_l.readReg64 .x2 = rb_l.x2 from rfl, hl_x2]) hea_align)
    (mtEntails_of_eq (by dsimp only [ea]; ac_rfl)) ?_
  rw [hp24, threadContOf_runnable, wpModeStop_div]
  have hrepack0 : iprop(ptsTo64 (Extra := Extra) ea (.own 1) w0 ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v'))) ⊢
      bitmapWords base nWords words0 := by
    refine (sep_mono .rfl (forall_elim w0)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    rw [updateWord_self]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb_ld ∗ ptsTo64 ea (.own 1) w0 ∗ exclMonAt tid (some (ea, leBytes64 w0))) ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v')) ∗
      monoSetAuth γ (bitmapSet words0) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
      ▷ IH ∗ Ctx ∗ K) =
    iprop(((ptsTo64 ea (.own 1) w0 ∗ (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v'))) ∗
        monoSetAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val))) ∗
      (▷ IH ∗ Ctx ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K)))).trans ?_
  refine (sep_mono ((sep_mono hrepack0 .rfl).trans (monoBitset_close_inv γ base nWords P words0)) ?_).trans AtomSep.MtIris.fupd_intro
  -- +24: ORR X5, X0, X4 (strips ▷ IH and mints £ 1)
  let rb_or := rb_ld.writeReg .W64 .x5 (rb_ld.x0 ||| rb_ld.x4)
  refine wpStop_step_run_later
    (A := iprop(codeWord (fnPc + 24#64) 0xaa040005#32 ∗ regsOwnAt tid rb_ld ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb_or))
    (L := IH)
    (R := iprop(Ctx ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K))
    (wpOneStep_evalPureWord ha24 (eval_orr_x5_x0_x4 (fnPc + 24#64) rb_ld))
    ((mtEntails_of_eq (by ac_rfl :
      iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K) =
      iprop(Ctx ∗ (▷ IH ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K)))).trans
      ((sep_mono hCtx_orr .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  rw [hp28]
  have hor_x0 : rb_or.x0 = w0 := by
    simp [rb_or, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
  have hor_x2 : rb_or.x2 = ea := by
    simp [rb_or, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x2]
  have hor_x3 : rb_or.x3 = BitVec.ofNat 64 b := by
    simp [rb_or, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x3]
  have hor_x4 : rb_or.x4 = (1#64 <<< b) := by
    simp [rb_or, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x4]
  have hor_x5 : rb_or.readReg64 .x5 = (w0 ||| (1#64 <<< b)) := by
    simp [rb_or, rb_ld, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeReg,
      AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x4]
  have hor_cal : PreservesCalleeRegs rb rb_or :=
    hl_cal.trans ((preservesCalleeRegs_writeReg_caller rb_l .W64 (Or.inl rfl) _).trans
      (preservesCalleeRegs_writeReg_caller rb_ld .W64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _))
  -- +28: STLXR W6, X5, [X2] (opens invariant WITHOUT ▷ using £ 1)
  refine wpStop_step_inv_lc (I := monoBitsetInv γ base nWords P)
    (R := iprop(IH ∗ Ctx ∗ regsOwnAt tid rb_or ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K)) hsub
    ((mtEntails_of_eq (by ac_rfl :
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb_or ∗ IH ∗ Ctx ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K) =
      iprop(Ctx ∗ ((£ 1 : MtIPropFor Extra) ∗ IH ∗ regsOwnAt tid rb_or ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K)))).trans
      ((sep_mono (pers_dup_extract hIV) .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  unfold monoBitsetInv
  refine sep_exists_right.1.trans (exists_elim fun words_cur => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words_cur ∗ monoSetAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val)) ∗
      IH ∗ Ctx ∗ regsOwnAt tid rb_or ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K) =
    iprop(bitmapWords base nWords words_cur ∗ Ctx ∗
      (monoSetAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        IH ∗ regsOwnAt tid rb_or ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words_cur w) (sep_mono hCtx_st .rfl)).trans ?_
  let rb_ok := rb_or.writeReg .W32 .x6 0#64
  let rb_fail := rb_or.writeReg .W32 .x6 1#64
  refine wpOneStepModeStop_div_of_tot
    (A := iprop(codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ regsOwnAt tid rb_or ∗ ptsTo64 ea (.own 1) (words_cur w) ∗
      exclMonAt tid (some (ea, leBytes64 w0)) ∗ erasedTrace))
    (R := iprop((∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
      monoSetAuth γ (bitmapSet words_cur) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
      IH ∗ Ctx ∗ K))
    (wpOneStep_stxr64 ha28 (by decide : Arm64.decode 0xc806fc45#32 = some (.stxr .W64 true .x6 .x2 .x5)) (by decide) (by rw [show rb_or.readReg64 .x2 = rb_or.x2 from rfl, hor_x2]) hea_align)
    (mtEntails_of_eq (by dsimp only [ea]; ac_rfl)) fun tn => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
      (⌜tn = .runnable (fnPc + 28#64 + 4#64)⌝ ∗ exclMonAt tid none ∗
        ((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_or.readReg64 .x5)) ∨
         (regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w)))) ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
      monoSetAuth γ (bitmapSet words_cur) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
      IH ∗ Ctx ∗ K) =
    iprop(⌜tn = .runnable (fnPc + 28#64 + 4#64)⌝ ∗
      (((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_or.readReg64 .x5)) ∨
        (regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w))) ∗
      (exclMonAt tid none ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
        monoSetAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        IH ∗ Ctx ∗ K ∗ (£ 1 : MtIPropFor Extra)))))).trans ?_
  refine mtU_sep_pure_elim_l fun htn => ?_
  rw [htn, hp32, threadContOf_runnable]
  refine mtSep_or_l ?_ ?_
  · -- Commit branch (`words_cur w = w0`, `x6 = 0`)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_or.readReg64 .x5)) ∗
        (exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          monoSetAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          IH ∗ Ctx ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop(⌜words_cur w = w0⌝ ∗
        (regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_or.readReg64 .x5) ∗ exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          monoSetAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          Ctx ∗ K ∗ (IH ∗ (£ 1 : MtIPropFor Extra)))))).trans ?_
    refine mtU_sep_pure_elim_l fun hcur_eq => ?_
    let words' := updateWord words_cur w (words_cur w ||| (1#64 <<< (idx.toNat % 64)))
    have hrepack' : iprop(ptsTo64 (Extra := Extra) ea (.own 1) (rb_or.readReg64 .x5) ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ⊢
        bitmapWords base nWords words' := by
      refine (sep_mono .rfl (forall_elim (rb_or.readReg64 .x5))).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
      simp only [words', hor_x5, hcur_eq, b]
    have hghost := (monoBitset_step_set_ghost γ words_cur i P).trans (bupd_fupd (E := E \ N.mask))
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_or.readReg64 .x5) ∗ exclMonAt tid none ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
        monoSetAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        Ctx ∗ K ∗ (IH ∗ (£ 1 : MtIPropFor Extra))) =
      iprop((monoSetAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val)) ∗
        (ptsTo64 ea (.own 1) (rb_or.readReg64 .x5) ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K) ∗ (IH ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine ((sep_mono hghost (sep_mono hrepack' sep_elim_left)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((monoSetAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => P k.val) ∗
          bitSet γ i.val ∗ (if bitmapBit words_cur i then emp else P i.val)) ∗
        bitmapWords base nWords words' ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K)) =
      iprop((bitmapWords base nWords words' ∗ monoSetAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => P k.val)) ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
          (if bitmapBit words_cur i then emp else P i.val) ∗ K)))).trans ?_
    refine sep_mono (exists_intro (Ψ := fun ws => iprop(bitmapWords base nWords ws ∗
        monoSetAuth γ (bitmapSet ws) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit ws k) (fun k => P k.val))) words') ?_
    -- +32: CBNZ W6, #-12 (not taken since w6 = 0)
    rw [← wpModeStop_div]
    have hx6_ok : rb_ok.x6 = 0#64 := by
      simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    refine (sep_mono hCtx_br .rfl).trans ((mtEntails_of_eq (by ac_rfl :
      iprop((codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) ∗
        regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
        (if bitmapBit words_cur i then emp else P i.val) ∗ K) =
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_ok ∗ erasedTrace ∗
        (Ctx ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
          (if bitmapBit words_cur i then emp else P i.val) ∗ K)))).trans ?_)
    refine step_pure_mode (m := .div) ha32 (eval_cbnz_w6_m12_zero (fnPc + 32#64) rb_ok hx6_ok) ?_
    rw [hp36]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_ok ∗ erasedTrace ∗
        (Ctx ∗ exclMonAt tid none ∗ bitSet γ i.val ∗ (if bitmapBit words_cur i then emp else P i.val) ∗ K)) =
      iprop((Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
        (if bitmapBit words_cur i then emp else P i.val) ∗ K) ∗
        (codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace)))).trans ?_
    refine sep_elim_left.trans ((sep_mono hCtx_tail .rfl).trans ?_)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace) ∗
        regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ bitSet γ i.val ∗
        (if bitmapBit words_cur i then emp else P i.val) ∗ K) =
      iprop(codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb_ok ∗ erasedTrace ∗
        (exclMonAt tid none ∗ bitSet γ i.val ∗ (if bitmapBit words_cur i then emp else P i.val) ∗ K)))).trans ?_
    refine step_bit_suffix_before_ret (m := .div) ha36 fun rb4 hcal4 hx0_4 => ?_
    rw [hp44]
    have hbit_x0 : rb4.x0 = if bitmapBit words_cur i then 1#64 else 0#64 := by
      have hrb_x0 : rb_ok.x0 = w0 := by
        simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.writeGpr, hor_x0]
      have hrb_x3 : rb_ok.x3.toNat % 64 = b := by
        have : rb_ok.x3 = BitVec.ofNat 64 b := by
          simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
            AtomSep.MachineRegs.writeGpr, hor_x3]
        rw [this]; simp [b]
      rw [hx0_4, hrb_x0, hrb_x3, ← hcur_eq, bit_extract_01 _ hb64]
      rfl
    have h01 : rb4.x0 = 0#64 ∨ rb4.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words_cur i <;> simp
    have hcond : (if bitmapBit words_cur i then (iprop(emp) : MtIPropFor Extra) else P i.val) =
        (if rb4.x0 = 0#64 then P idx.toNat else iprop(emp)) := by
      rw [hbit_x0]; cases bitmapBit words_cur i <;> simp [i]
    rw [hcond]
    have hcal_all : PreservesCalleeRegs rb rb4 :=
      hor_cal.trans ((preservesCalleeRegs_writeReg_caller rb_or .W32 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _).trans hcal4)
    refine step_ret_mode (m := .div) ha44 ?_
    rw [hK]
    exact elim_ret_mono_cont (m := .div) hcal_all h01
  · -- Fail branch (`x6 = 1`, jump back to `fnPc + 20#64` and apply `IH`)
    have hrepack_f : iprop(ptsTo64 (Extra := Extra) ea (.own 1) (words_cur w) ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ⊢
        bitmapWords base nWords words_cur := by
      refine (sep_mono .rfl (forall_elim (words_cur w))).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
      rw [updateWord_self]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w)) ∗
        (exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          monoSetAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          IH ∗ Ctx ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop(((ptsTo64 ea (.own 1) (words_cur w) ∗
            (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ∗
          monoSetAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val)) ∗
        (Ctx ∗ regsOwnAt tid rb_fail ∗ IH ∗ exclMonAt tid none ∗ K ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine (sep_mono ((sep_mono hrepack_f .rfl).trans
      (exists_intro (Ψ := fun ws => iprop(bitmapWords base nWords ws ∗
        monoSetAuth γ (bitmapSet ws) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit ws k) (fun k => P k.val))) words_cur)) ?_).trans AtomSep.MtIris.fupd_intro
    rw [← wpModeStop_div]
    have hx6_f : rb_fail.x6 = 1#64 := by
      simp [rb_fail, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    refine (sep_mono hCtx_br .rfl).trans ((mtEntails_of_eq (by ac_rfl :
      iprop((codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) ∗
        regsOwnAt tid rb_fail ∗ IH ∗ exclMonAt tid none ∗ K ∗ (£ 1 : MtIPropFor Extra)) =
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_fail ∗ erasedTrace ∗
        (IH ∗ Ctx ∗ exclMonAt tid none ∗ K ∗ (£ 1 : MtIPropFor Extra))))).trans ?_)
    refine step_pure_mode (m := .div) ha32 (eval_cbnz_w6_m12_one (fnPc + 32#64) rb_fail hx6_f) ?_
    rw [hpBack, wpModeStop_div]
    have hf_cond : rb_fail.x2 = ea ∧ rb_fail.x3 = BitVec.ofNat 64 b ∧
        rb_fail.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_fail := by
      refine ⟨?_, ?_, ?_, hor_cal.trans
        (preservesCalleeRegs_writeReg_caller rb_or .W32 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _)⟩ <;>
        simp [rb_fail, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.writeGpr, hor_x2, hor_x3, hor_x4]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_fail ∗ erasedTrace ∗
        (IH ∗ Ctx ∗ exclMonAt tid none ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop((IH ∗ (Ctx ∗ regsOwnAt tid rb_fail ∗ exclMonAt tid none ∗ K)) ∗
        (codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine sep_elim_left.trans ((sep_mono (forall_elim (rb_fail, none))
      (emp_sep.2.trans (sep_mono (pure_intro hf_cond) .rfl))).trans wand_elim_left)

/-- 64-bit LL/SC monotonic bit-set (`LDAXR` + `ORR` + `STLXR` + `CBNZ`) in `.div` mode (`wpStop`),
    arbitrary `P` without `£ 1`: returns old bit (`0`/`1`) in `x0`, ALWAYS delivers persistent
    `bitSet γ idx.toNat`, and delivers bare `P idx.toNat` on the winning first set (`rb'.x0 = 0#64`). -/
public theorem monoBitset_set_word_llsc [InConstG Extra (MonoSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLlscWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
          (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γ idx.toNat -∗
      (if rb'.x0 = 0#64 then P idx.toNat else emp) -∗
      wpModeStop .div prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetSetWordLlscWords ∗ isMonoBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  unfold isMonoBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetSetWordLlscWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (mtCpuLse ∗
        (codeWords fnPc bitsetSetWordLlscWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          (inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K)))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => sep_elim_right.trans ?_
  unfold bitsetSetWordLlscWords
  refine step_word_addr_prefix (m := .div) halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp28 : fnPc + 24#64 + 4#64 = fnPc + 28#64 := by bv_omega
  have hp32 : fnPc + 28#64 + 4#64 = fnPc + 32#64 := by bv_omega
  have hp36 : fnPc + 32#64 + 4#64 = fnPc + 36#64 := by bv_omega
  refine step_mask_prefix (m := .div) ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, wpModeStop_div]
  rw [codeWords_cons, hp24, codeWords_cons, hp28, codeWords_cons, hp32, codeWords_cons, hp36]
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  let ea : BitVec 64 := base + BitVec.ofNat 64 (8 * w.val)
  have hx2_init : rb2.x2 = ea := by rw [hx2_2, hx2_1]; exact word_addr_eq base idx hidx hbound
  have hx3_init : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx4_init : rb2.x4 = (1#64 <<< b) := by
    rw [hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2, hx3_init]; simp [b]
    rw [h3]
  let Ctx : MtIPropFor Extra :=
    iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ codeWord (fnPc + 24#64) 0xaa040005#32 ∗
      codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗
      codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      inv N.mask (monoBitsetInv γ base nWords P) ∗ erasedTrace)
  refine (mtEntails_of_eq (by dsimp only [Ctx]; ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ codeWord (fnPc + 24#64) 0xaa040005#32 ∗
        codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗
        codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K) =
    iprop(Ctx ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ K))).trans ?_
  refine (emp_sep.2.trans (sep_mono (pure_intro (And.intro hx2_init (And.intro hx3_init (And.intro hx4_init (hcal1.trans hcal2))))) .rfl)).trans ?_
  exact monoBitset_set_word_llsc_loop (Ctx := Ctx) (K := K) halign hsub hidx hbase_align hbound
    sep_elim_left (sep_elim_right.trans sep_elim_left)
    (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_right)))))
    rfl (rb2, r)

/-- 8-bit acquire monotonic bit-test (`LDARB`), mode-polymorphic, arbitrary `P`, no `exclMonAt` needed:
    returns bit (`0`/`1`) in `x0`; if `rb'.x0 = 1#64`, yields persistent `bitSet γ idx.toNat`. -/
public theorem monoBitset_test_byte [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetTestByteWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗
          (if rb'.x0 = 1#64 then bitSet γ idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ (if rb'.x0 = 1#64 then bitSet γ idx.toNat else emp) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetTestByteWords ∗ isMonoBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ K) ⊢ _
  unfold isMonoBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetTestByteWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (mtCpuLse ∗
        (codeWords fnPc bitsetTestByteWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          (inv N.mask (monoBitsetInv γ base nWords P) ∗ K)))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨_hbase_align, _hbound⟩ => sep_elim_right.trans ?_
  unfold bitsetTestByteWords
  refine step_byte_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha16 : (fnPc + 16#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp16 : fnPc + 12#64 + 4#64 = fnPc + 16#64 := by bv_omega
  have hp24 : fnPc + 16#64 + 8#64 = fnPc + 24#64 := by bv_omega
  rw [codeWords_cons, hp16]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let j : Fin 8 := ⟨(idx.toNat % 64) / 8, by omega⟩
  let b : Nat := idx.toNat % 8
  have hb8 : b < 8 := by dsimp [b]; omega
  have hbit_eq : 8 * j.val + b = idx.toNat % 64 := by dsimp [j, b]; omega
  have hx3_val : rb1.x3 = BitVec.ofNat 64 b := by
    rw [hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb1.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]; omega
  have hea : rb1.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val + j.val) := by
    rw [show rb1.readReg64 .x2 = rb1.x2 from rfl, hx2_1]
    exact byte_addr_eq base idx hidx
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb1 ∗ erasedTrace ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ K) =
    iprop(inv N.mask (monoBitsetInv γ base nWords P) ∗
      (codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb1 ∗ erasedTrace ∗ K)))) ?_
  refine (sep_mono (monoBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb1 ∗ erasedTrace ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb1 ∗ erasedTrace ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_byte base words w j) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldB := wordByte (words w) j.val
  let rb2 := rb1.writeReg .W32 .x0 (oldB.zeroExtend 64)
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ regsOwnAt tid rb1 ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb2 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB))
    (R := iprop((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_ldar8 ha12 (by decide : Arm64.decode 0x08dffc40#32 = some (.ldarStlr .W8 true .x2 .x0)) (by decide) hea)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
          (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
            bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
          monoSetAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb1 ∗ erasedTrace ∗ K) =
        iprop(erasedTrace ∗
          (codeWord (fnPc + 12#64) 0x08dffc40#32 ∗ regsOwnAt tid rb1 ∗
            ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
            (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
              bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
            monoSetAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp16, threadContOf_runnable]
  have hrepack : iprop(ptsTo8 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ⊢
      bitmapWords base nWords words := by
    refine (sep_mono .rfl (forall_elim oldB)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    rw [setWordByte_wordByte, updateWord_self]
  have hghost := (monoBitset_step_test_ghost (Extra := Extra) γ words i).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb2 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB) ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop(monoSetAuth γ (bitmapSet words) ∗
      (ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
        (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
          bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
      (bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((monoSetAuth γ (bitmapSet words) ∗ (if bitmapBit words i then bitSet γ i.val else emp)) ∗
      bitmapWords base nWords words ∗
      (bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ K)) =
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗
        ((if bitmapBit words i then bitSet γ i.val else emp) ∗ K))))).trans ?_
  refine sep_mono (monoBitset_close_inv γ base nWords P words) ?_
  refine step_bit_suffix_before_ret ha16 fun rb3 hcal3 hx0_3 => ?_
  rw [hp24]
  have hbit_x0 : rb3.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb2_x0 : rb2.x0 = oldB.zeroExtend 64 := by
      simp [rb2, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb2_x3 : rb2.x3.toNat % 64 = b := by
      have : rb2.x3 = rb1.x3 := by
        simp [rb2, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_3, hrb2_x0, hrb2_x3, bit_extract_01 _ (by omega)]
    have hlsb : (oldB.zeroExtend 64).getLsbD b = bitmapBit words i := by
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show b < 64 by omega, _root_.decide_true,
        Bool.true_and, oldB, wordByte_getLsbD (words w) j hb8, hbit_eq, bitmapBit, w, i]
    rw [hlsb]
  have h01 : rb3.x0 = 0#64 ∨ rb3.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then bitSet (Extra := Extra) γ i.val else iprop(emp)) =
      (if rb3.x0 = 1#64 then bitSet γ idx.toNat else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb3 :=
    hcal1.trans ((preservesCalleeRegs_writeReg_caller rb1 .W32 (Or.inl rfl) _).trans hcal3)
  exact step_ret_mode ha24 (elim_ret_test_cont hcal_all h01)

/-- 64-bit acquire monotonic bit-test (`LDAR`), mode-polymorphic, arbitrary `P`, no `exclMonAt` needed:
    returns bit (`0`/`1`) in `x0`; if `rb'.x0 = 1#64`, yields persistent `bitSet γ idx.toNat`. -/
public theorem monoBitset_test_word [InConstG Extra (MonoSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetTestWordWords ∗
        isMonoBitset N γ base nWords P ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗
          (if rb'.x0 = 1#64 then bitSet γ idx.toNat else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ (if rb'.x0 = 1#64 then bitSet γ idx.toNat else emp) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetTestWordWords ∗ isMonoBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ K) ⊢ _
  unfold isMonoBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetTestWordWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (monoBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (mtCpuLse ∗
        (codeWords fnPc bitsetTestWordWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          (inv N.mask (monoBitsetInv γ base nWords P) ∗ K)))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => sep_elim_right.trans ?_
  unfold bitsetTestWordWords
  refine step_word_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha16 : (fnPc + 16#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp16 : fnPc + 12#64 + 4#64 = fnPc + 16#64 := by bv_omega
  have hp24 : fnPc + 16#64 + 8#64 = fnPc + 24#64 := by bv_omega
  rw [codeWords_cons, hp16]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  have hb64 : b < 64 := by dsimp [b]; omega
  have hx3_val : rb1.x3 = BitVec.ofNat 64 b := by
    rw [hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb1.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]
  have hea : rb1.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val) := by
    rw [show rb1.readReg64 .x2 = rb1.x2 from rfl, hx2_1]
    exact word_addr_eq base idx hidx hbound
  have hea_align : (base + BitVec.ofNat 64 (8 * w.val)).toNat % 8 = 0 :=
    word_addr_align8 base w hbase_align hbound
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb1 ∗ erasedTrace ∗ inv N.mask (monoBitsetInv γ base nWords P) ∗ K) =
    iprop(inv N.mask (monoBitsetInv γ base nWords P) ∗
      (codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb1 ∗ erasedTrace ∗ K)))) ?_
  refine (sep_mono (monoBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb1 ∗ erasedTrace ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb1 ∗ erasedTrace ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words w) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldW := words w
  let rb2 := rb1.writeReg .W64 .x0 oldW
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ regsOwnAt tid rb1 ∗
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb2 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW))
    (R := iprop((∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_ldar64 ha12 (by decide : Arm64.decode 0xc8dffc40#32 = some (.ldarStlr .W64 true .x2 .x0)) (by decide) hea hea_align)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
          (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
            bitmapWords base nWords (updateWord words w v'))) ∗
          monoSetAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb1 ∗ erasedTrace ∗ K) =
        iprop(erasedTrace ∗
          (codeWord (fnPc + 12#64) 0xc8dffc40#32 ∗ regsOwnAt tid rb1 ∗
            ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
            (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
              bitmapWords base nWords (updateWord words w v')) ∗
            monoSetAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp16, threadContOf_runnable]
  have hrepack : iprop(ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v'))) ⊢
      bitmapWords base nWords words := by
    refine (sep_mono .rfl (forall_elim oldW)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    rw [updateWord_self]
  have hghost := (monoBitset_step_test_ghost (Extra := Extra) γ words i).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb2 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW) ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      monoSetAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop(monoSetAuth γ (bitmapSet words) ∗
      (ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
        (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
          bitmapWords base nWords (updateWord words w v'))) ∗
      (bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((monoSetAuth γ (bitmapSet words) ∗ (if bitmapBit words i then bitSet γ i.val else emp)) ∗
      bitmapWords base nWords words ∗
      (bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ K)) =
    iprop((bitmapWords base nWords words ∗ monoSetAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 16#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗
        ((if bitmapBit words i then bitSet γ i.val else emp) ∗ K))))).trans ?_
  refine sep_mono (monoBitset_close_inv γ base nWords P words) ?_
  refine step_bit_suffix_before_ret ha16 fun rb3 hcal3 hx0_3 => ?_
  rw [hp24]
  have hbit_x0 : rb3.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb2_x0 : rb2.x0 = oldW := by
      simp [rb2, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb2_x3 : rb2.x3.toNat % 64 = b := by
      have : rb2.x3 = rb1.x3 := by
        simp [rb2, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_3, hrb2_x0, hrb2_x3, bit_extract_01 _ hb64]
    rfl
  have h01 : rb3.x0 = 0#64 ∨ rb3.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then bitSet (Extra := Extra) γ i.val else iprop(emp)) =
      (if rb3.x0 = 1#64 then bitSet γ idx.toNat else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb3 :=
    hcal1.trans ((preservesCalleeRegs_writeReg_caller rb1 .W64 (Or.inl rfl) _).trans hcal3)
  exact step_ret_mode ha24 (elim_ret_test_cont hcal_all h01)

end MonoBitset

/-! ## Section 6: Part B — Exclusive-Token Clearable Bitset (`AllocBitset`) -/

section AllocBitset

variable {Extra : Nat → Iris.GFunctor}

/-- Invariant for an exclusive-token clearable concurrent bitmap over `nWords` 64-bit words
    (`64 * nWords` bits): owns all `nWords` 64-bit words, authoritative exclusive set
    `setAuth γ (bitmapSet words)`, and per-bit resource `P i.val` for every currently-unset bit. -/
public def allocBitsetInv [InConstG Extra (AuthSetUR Nat)]
    (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ words : Fin nWords → BitVec 64,
    bitmapWords base nWords words ∗
    setAuth γ (bitmapSet words) ∗
    bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => P i.val))

/-- Persistent handle to a clearable concurrent allocation bitmap at 8-byte-aligned `base`,
    bundling `mtCpuLse` (`FEAT_LSE`) for LSE trySet/clear operations. -/
public def isAllocBitset [InConstG Extra (AuthSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗
    inv N.mask (allocBitsetInv γ base nWords P))

/-- Exclusive token certifying that bit `idx` is currently set (`1`) and granting unique right
    to clear bit `idx` back to `0`. -/
public def bitClearTok [InConstG Extra (AuthSetUR Nat)] (γ : GName) (idx : Nat) : MtIPropFor Extra :=
  setElem γ idx

public instance instPersistentIsAllocBitset [InConstG Extra (AuthSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) :
    Persistent (isAllocBitset (Extra := Extra) N γ base nWords P) := by
  unfold isAllocBitset; infer_instance

public instance instTimelessBitClearTok [InConstG Extra (AuthSetUR Nat)] (γ : GName) (idx : Nat) :
    Timeless (bitClearTok (Extra := Extra) γ idx) := by
  unfold bitClearTok; infer_instance

/-- Two clear tokens for the same bit index are contradictory (exclusive ownership). -/
public theorem bitClearTok_exclusive [InConstG Extra (AuthSetUR Nat)] (γ : GName) (idx : Nat) :
    iprop(bitClearTok (Extra := Extra) γ idx ∗ bitClearTok γ idx) ⊢ ⌜False⌝ :=
  setElem_exclusive γ idx

/-- Allocate an exclusive-token clearable concurrent bitmap from `mtCpuLse`, zeroed memory, and initial `P i`. -/
public theorem allocBitset_alloc [InConstG Extra (AuthSetUR Nat)]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra)
    (halign : base.toNat % 8 = 0) (hbound : base.toNat + 8 * nWords < 2 ^ 64) :
    iprop(mtCpuLse (Extra := Extra) ∗ bitmapWords base nWords (fun _ => 0#64) ∗
        bigSepFin (64 * nWords) (fun i => P i.val)) ⊢
      AtomSep.MtIris.fupd E E (iprop(∃ γ : GName, isAllocBitset N γ base nWords P)) := by
  have hzero_bit : ∀ i : Fin (64 * nWords), !bitmapBit (fun _ : Fin nWords => 0#64) i = true := by
    intro i; simp [bitmapBit]
  have hzero_set : ∀ k : Nat, (fun _ : Nat => False) k ↔ bitmapSet (fun _ : Fin nWords => 0#64) k := by
    intro k; simp [bitmapSet, bitmapBit]
  refine (emp_sep.2.trans (sep_mono ((setAuth_alloc (α := Nat) (fun _ : Nat => False)).trans (bupd_fupd (E := E))) .rfl)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_elim (sep_exists_right.1.trans (exists_elim fun γ => ?_)))
  have hinv : iprop(setAuth (Extra := Extra) (α := Nat) γ (fun _ : Nat => False) ∗
      bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) ⊢
      allocBitsetInv γ base nWords P := by
    rw [setAuth_congr γ hzero_set]
    refine (sep_mono .rfl (sep_mono .rfl (bigSepSub_true (64 * nWords) (fun i => P i.val)).2)).trans ?_
    rw [← bigSepSub_congr (fun i => P i.val) hzero_bit]
    refine (mtEntails_of_eq (by ac_rfl)).trans (exists_intro (fun _ : Fin nWords => 0#64))
  refine ((mtEntails_of_eq (by ac_rfl :
      iprop(setAuth (Extra := Extra) (α := Nat) γ (fun _ : Nat => False) ∗
        mtCpuLse ∗ bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) =
      iprop((setAuth γ (fun _ : Nat => False) ∗
        bitmapWords base nWords (fun _ => 0#64) ∗ bigSepFin (64 * nWords) (fun i => P i.val)) ∗
        mtCpuLse))).trans
    (sep_mono (hinv.trans (later_intro.trans (inv_alloc_ns N E _))) .rfl)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  exact ((mtEntails_of_eq (by ac_rfl :
      iprop(inv N.mask (allocBitsetInv γ base nWords P) ∗ mtCpuLse) =
      iprop(mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)))).trans
    (emp_sep.2.trans (sep_mono (pure_intro (And.intro halign hbound)) .rfl))).trans
    (exists_intro (Ψ := fun γ => isAllocBitset N γ base nWords P) γ)

private theorem allocBitset_open_inv [InConstG Extra (AuthSetUR Nat)]
    (E : CoPset) (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) :
    iprop(▷ allocBitsetInv (Extra := Extra) γ base nWords P) ⊢
      AtomSep.MtIris.fupd E E (iprop(∃ words : Fin nWords → BitVec 64,
        bitmapWords base nWords words ∗
        setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val)))) := by
  unfold allocBitsetInv
  refine later_exists.2.trans (exists_elim fun words => ?_)
  refine (later_sep.1.trans (sep_mono .rfl later_sep.1)).trans ?_
  refine (sep_mono (fupd_timeless (E := E)) (sep_mono (fupd_timeless (E := E)) (later_bigSepSub _ _).1)).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_elim ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(bitmapWords base nWords words ∗
      AtomSep.MtIris.fupd E E (setAuth γ (bitmapSet words)) ∗
      bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val))) =
    iprop(AtomSep.MtIris.fupd E E (setAuth γ (bitmapSet words)) ∗
      (bitmapWords base nWords words ∗
       bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val)))))).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  exact (mtEntails_of_eq (by ac_rfl)).trans (exists_intro words)

private theorem allocBitset_close_inv [InConstG Extra (AuthSetUR Nat)]
    (γ : GName) (base : BitVec 64) (nWords : Nat)
    (P : Nat → MtIPropFor Extra) (words : Fin nWords → BitVec 64) :
    iprop(bitmapWords (Extra := Extra) base nWords words ∗
        setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun i => !bitmapBit words i) (fun i => iprop(▷ P i.val))) ⊢
      iprop(▷ allocBitsetInv γ base nWords P) := by
  unfold allocBitsetInv
  refine (sep_mono later_intro (sep_mono later_intro (later_bigSepSub _ _).2)).trans ?_
  refine ((sep_mono .rfl later_sep.2).trans later_sep.2).trans (later_mono ?_)
  exact exists_intro (Ψ := fun w => iprop(bitmapWords base nWords w ∗ setAuth γ (bitmapSet w) ∗
    bigSepSub (64 * nWords) (fun i => !bitmapBit w i) (fun i => P i.val))) words

private theorem allocBitset_step_trySet_ghost [InConstG Extra (AuthSetUR Nat)]
    (γ : GName) {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (Q : Nat → MtIPropFor Extra) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    let words' := updateWord words w (words w ||| (1#64 <<< (i.val % 64)))
    iprop(setAuth (Extra := Extra) γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => Q k.val)) ⊢
      |==> iprop(setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val) ∗
        (if bitmapBit words i then emp else bitClearTok γ i.val ∗ Q i.val)) := by
  intro w words'
  cases hb : bitmapBit words i
  · have hfresh : ¬ bitmapSet words i.val := by
      rintro ⟨_, hbi⟩; simp [hb] at hbi
    have hrem := (bigSepSub_remove (S := fun k => !bitmapBit words k)
      (fun k : Fin (64 * nWords) => Q k.val) i (by simp [hb])).1
    have hcongr : bigSepSub (64 * nWords) (fun j => if j = i then false else !bitmapBit words j) (fun k => Q k.val) =
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val) :=
      bigSepSub_congr _ fun k => by rw [bitmapBit_update_set]; by_cases hki : k = i <;> simp [hki]
    have hset_eq : (fun x => bitmapSet words x ∨ x = i.val) = bitmapSet words' :=
      funext fun x => propext (Or.comm.trans (bitmapSet_update_set words i x).symm)
    have hins : setAuth (Extra := Extra) γ (bitmapSet words) ⊢
        |==> iprop(setAuth γ (bitmapSet words') ∗ bitClearTok γ i.val) := by
      have h0 := setAuth_insert (Extra := Extra) γ hfresh
      rw [hset_eq] at h0; exact h0
    refine (sep_mono hins (hrem.trans (mtEntails_of_eq (by rw [hcongr])))).trans ?_
    refine Iris.bupd_frame_right.trans (bupd_mono (mtEntails_of_eq (by simp only [Bool.false_eq_true, ↓reduceIte]; ac_rfl)))
  · have heq : words' = words := updateWord_or_self_of_bit_true words i hb
    rw [heq]; simp only [↓reduceIte]
    exact (sep_emp.2.trans (mtEntails_of_eq (by ac_rfl))).trans bupd_intro

private theorem allocBitset_step_clear_ghost [InConstG Extra (AuthSetUR Nat)]
    (γ : GName) {nWords : Nat} (words : Fin nWords → BitVec 64)
    (i : Fin (64 * nWords)) (Q : Nat → MtIPropFor Extra) :
    let w : Fin nWords := ⟨i.val / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    let words' := updateWord words w (words w &&& ~~~(1#64 <<< (i.val % 64)))
    iprop(setAuth (Extra := Extra) γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => Q k.val) ∗
        bitClearTok γ i.val ∗ Q i.val) ⊢
      |==> iprop(⌜bitmapBit words i = true⌝ ∗
        setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val)) := by
  intro w words'
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => Q k.val) ∗
      bitClearTok γ i.val ∗ Q i.val) =
    iprop((setAuth γ (bitmapSet words) ∗ bitClearTok γ i.val) ∗
      (Q i.val ∗ bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => Q k.val))))).trans ?_
  refine pure_extract_frame (setAuth_elem_mem γ (bitmapSet words) i.val) fun hmem => ?_
  have hbit : bitmapBit words i = true := by rcases hmem with ⟨_, hbi⟩; exact hbi
  have hdel : iprop(setAuth (Extra := Extra) γ (bitmapSet words) ∗ bitClearTok γ i.val) ⊢
      |==> setAuth γ (bitmapSet words') := by
    have h0 := setAuth_delete (Extra := Extra) γ (bitmapSet words) i.val
    have hset_eq : (fun x => bitmapSet words x ∧ x ≠ i.val) = bitmapSet words' :=
      funext fun x => propext (And.comm.trans (bitmapSet_update_clr words i x).symm)
    rw [hset_eq] at h0; exact h0
  have hins := (bigSepSub_insert (S := fun k => !bitmapBit words k)
    (fun k : Fin (64 * nWords) => Q k.val) i (by simp [hbit])).1
  have hcongr : bigSepSub (64 * nWords) (fun j => if j = i then true else !bitmapBit words j) (fun k => Q k.val) =
      bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => Q k.val) :=
    bigSepSub_congr _ fun k => by rw [bitmapBit_update_clr]; by_cases hki : k = i <;> simp [hki]
  refine (sep_mono hdel (hins.trans (mtEntails_of_eq (by rw [hcongr])))).trans ?_
  refine Iris.bupd_frame_right.trans (bupd_mono ?_)
  exact emp_sep.2.trans (sep_mono (pure_intro hbit) .rfl)

private theorem fupd_strip_cond2_timeless {E : CoPset} {T Q : MtIPropFor Extra} [Timeless Q]
    (p : Prop) [Decidable p] :
    (if p then iprop(T ∗ ▷ Q) else iprop(emp)) ⊢
      AtomSep.MtIris.fupd E E (if p then iprop(T ∗ Q) else iprop(emp)) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact (sep_mono .rfl (fupd_timeless (E := E))).trans fupd_frame_l
  · simp only [hp, ↓reduceIte]; exact AtomSep.MtIris.fupd_intro

private theorem fupd_strip_cond2_lc {E : CoPset} {T Q : MtIPropFor Extra}
    (p : Prop) [Decidable p] :
    iprop((£ 1 : MtIPropFor Extra) ∗ (if p then iprop(T ∗ ▷ Q) else iprop(emp))) ⊢
      AtomSep.MtIris.fupd E E (if p then iprop(T ∗ Q) else iprop(emp)) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    have hlc : iprop((£ 1 : MtIPropFor Extra) ∗ ▷ Q) ⊢ AtomSep.MtIris.fupd E E Q :=
      Iris.BI.wand_elim (Iris.BI.wand_entails (Iris.lc_fupd_elim_later (E := E)))
    exact (mtEntails_of_eq (by ac_rfl)).trans ((sep_mono .rfl hlc).trans fupd_frame_l)
  · simp only [hp, ↓reduceIte]; exact sep_elim_right.trans AtomSep.MtIris.fupd_intro

private theorem step_ret_strip_cond2_div
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : AtomSep.MachineRegs}
    {T Q R : MtIPropFor Extra} (p : Prop) [Decidable p]
    (halign : pc.toNat % 4 = 0)
    (hcont : iprop(regsOwnAt tid rb ∗ (if p then iprop(T ∗ Q) else iprop(emp)) ∗ R) ⊢
      wpStop prog stop tid E rb.x30) :
    iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (if p then iprop(T ∗ ▷ Q) else iprop(emp)) ∗ R) ⊢
      wpStop prog stop tid E pc := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at hcont ⊢
    exact (mtEntails_of_eq (by ac_rfl :
      iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗ (T ∗ ▷ Q) ∗ R) =
      iprop(codeWord pc 0xd65f03c0#32 ∗ regsOwnAt tid rb ∗ erasedTrace ∗ ▷ Q ∗ (T ∗ R)))).trans
      (step_ret_div_later halign ((mtEntails_of_eq (by ac_rfl :
        iprop(regsOwnAt tid rb ∗ Q ∗ (T ∗ R)) =
        iprop(regsOwnAt tid rb ∗ (T ∗ Q) ∗ R))).trans hcont))
  · simp only [hp, ↓reduceIte] at hcont ⊢
    rw [← wpModeStop_div] at hcont ⊢
    exact step_ret_mode (R := iprop(emp ∗ R)) halign hcont

private theorem elim_ret_alloc_cont
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {rb rb' : AtomSep.MachineRegs}
    {C : MtIPropFor Extra}
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗
        (if rb'.x0 = 0#64 then C else emp) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗
          ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
          (if rb''.x0 = 0#64 then C else emp) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E rb'.x30 := by
  rw [hcal.x30_eq]
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (forall_elim rb')))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_elim_pure hcal)))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (wand_elim_pure h01)))).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ (if rb'.x0 = 0#64 then C else emp) ∗
      (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ (if rb'.x0 = 0#64 then C else emp) -∗
        wpModeStop m prog stop tid E rb.x30)) =
    iprop((regsOwnAt tid rb' ∗ (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ (if rb'.x0 = 0#64 then C else emp) -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ exclMonAt tid none ∗ (if rb'.x0 = 0#64 then C else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((exclMonAt tid none -∗ (if rb'.x0 = 0#64 then C else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      exclMonAt tid none ∗ (if rb'.x0 = 0#64 then C else emp)) =
    iprop((exclMonAt tid none ∗ (exclMonAt tid none -∗ (if rb'.x0 = 0#64 then C else emp) -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ (if rb'.x0 = 0#64 then C else emp)))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  exact (mtEntails_of_eq (by ac_rfl :
    iprop(((if rb'.x0 = 0#64 then C else emp) -∗ wpModeStop m prog stop tid E rb.x30) ∗
      (if rb'.x0 = 0#64 then C else emp)) =
    iprop((if rb'.x0 = 0#64 then C else emp) ∗
      ((if rb'.x0 = 0#64 then C else emp) -∗ wpModeStop m prog stop tid E rb.x30)))).trans wand_elim_right

private theorem ret_alloc_timeless
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {T Q : MtIPropFor Extra} [Timeless Q]
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
          (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
      (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗ K0) ⊢ _
  refine wpModeStop_fupd_step (A := if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp))
    (B := if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp))
    (R := iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ K0))
    (fupd_strip_cond2_timeless (E := E) (rb'.x0 = 0#64)) (mtEntails_of_eq (by ac_rfl)) ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗
      (codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ K0)) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗ K0)))).trans ?_
  exact step_ret_mode halign (elim_ret_alloc_cont hcal h01)

private theorem ret_alloc_lc
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {T Q : MtIPropFor Extra}
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗
        ((£ 1 : MtIPropFor Extra) ∗
          (∀ rb'' : AtomSep.MachineRegs,
            ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
            regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
            (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
            wpModeStop m prog stop tid E rb.x30))) ⊢
      wpModeStop m prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
      (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗
    ((£ 1 : MtIPropFor Extra) ∗ K0)) ⊢ _
  refine wpModeStop_fupd_step
    (A := iprop((£ 1 : MtIPropFor Extra) ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp))))
    (B := if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp))
    (R := iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ K0))
    (fupd_strip_cond2_lc (E := E) (rb'.x0 = 0#64)) (mtEntails_of_eq (by ac_rfl)) ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗
      (codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗ exclMonAt tid none ∗ K0)) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗ K0)))).trans ?_
  exact step_ret_mode halign (elim_ret_alloc_cont hcal h01)

private theorem ret_alloc_div
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {retPc : BitVec 64} {rb rb' : AtomSep.MachineRegs}
    {T Q : MtIPropFor Extra}
    (halign : retPc.toNat % 4 = 0)
    (hcal : PreservesCalleeRegs rb rb') (h01 : rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
          (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
          wpModeStop .div prog stop tid E rb.x30)) ⊢
      wpModeStop .div prog stop tid E retPc := by
  let K0 : MtIPropFor Extra :=
    iprop(∀ rb'' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb''⌝ -∗ ⌜rb''.x0 = 0#64 ∨ rb''.x0 = 1#64⌝ -∗
      regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
      (if rb''.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) -∗
      wpModeStop .div prog stop tid E rb.x30)
  change iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
    exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗ K0) ⊢ _
  rw [wpModeStop_div]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗ K0) =
    iprop(codeWord retPc 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
      (if rb'.x0 = 0#64 then iprop(T ∗ ▷ Q) else iprop(emp)) ∗ (exclMonAt tid none ∗ K0)))).trans ?_
  refine step_ret_strip_cond2_div (rb'.x0 = 0#64) halign ?_
  rw [← wpModeStop_div]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ (if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗ (exclMonAt tid none ∗ K0)) =
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ (if rb'.x0 = 0#64 then iprop(T ∗ Q) else iprop(emp)) ∗ K0))).trans ?_
  exact elim_ret_alloc_cont (m := .div) hcal h01

private theorem elim_ret_clear_cont
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {rb rb' : AtomSep.MachineRegs}
    (hcal : PreservesCalleeRegs rb rb') (hx0 : rb'.x0 = 1#64) :
    iprop(regsOwnAt (Extra := Extra) tid rb' ∗ exclMonAt tid none ∗
        (∀ rb'' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb''⌝ -∗
          ⌜rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E rb'.x30 := by
  rw [hcal.x30_eq]
  refine (sep_mono .rfl (sep_mono .rfl (forall_elim rb'))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (wand_elim_pure hcal))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (wand_elim_pure hx0))).trans ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗
      (regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)) =
    iprop((regsOwnAt tid rb' ∗ (regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)) ∗ exclMonAt tid none))).trans ?_
  refine (sep_mono wand_elim_right .rfl).trans ?_
  exact (mtEntails_of_eq (by ac_rfl :
    iprop((exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30) ∗ exclMonAt tid none) =
    iprop(exclMonAt tid none ∗ (exclMonAt tid none -∗ wpModeStop m prog stop tid E rb.x30)))).trans wand_elim_right

private theorem allocBitset_trySet_lse_before_ret [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    {K : MtIPropFor Extra}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords)
    (hret : ∀ rb' : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb' →
      (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) →
      iprop(codeWord (fnPc + 32#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗
        (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) ∗ K) ⊢
        wpModeStop m prog stop tid E (fnPc + 32#64)) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢
      wpModeStop m prog stop tid E fnPc := by
  unfold isAllocBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetSetWordLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetSetWordLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => ?_
  unfold bitsetSetWordLseWords
  refine step_word_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  have hb64 : b < 64 := by dsimp [b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact word_addr_eq base idx hidx hbound
  have hea_align : (base + BitVec.ofNat 64 (8 * w.val)).toNat % 8 = 0 :=
    word_addr_align8 base w hbase_align hbound
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K) =
    iprop(inv N.mask (allocBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))) ?_
  refine (sep_mono (allocBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words w) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldW := words w
  let newW : BitVec 64 := evalAtomicOp .SET .W64 oldW (rb2.readReg64 .x4)
  have hnewW : newW = oldW ||| (1#64 <<< b) := by simp only [newW, evalAtomicOp_set64, hx4_val]
  let words' := updateWord words w (words w ||| (1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W64 .x0 oldW
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none))
    (R := iprop((∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_atomicRmw64 ha20 (by decide : Arm64.decode 0xf8e43040#32 = some (.atomicRmw .SET .W64 true true .x4 .x2 .x0)) (by decide) hea hea_align)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
          (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
            bitmapWords base nWords (updateWord words w v'))) ∗
          setAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e43040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗
            (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
              bitmapWords base nWords (updateWord words w v')) ∗
            setAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v'))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newW)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewW, oldW, b]
  have hghost := (allocBitset_step_trySet_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none) ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop((setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
        (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
          bitmapWords base nWords (updateWord words w v'))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val)) ∗
        (if bitmapBit words i then emp else bitClearTok γ i.val ∗ ▷ P i.val)) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop((bitmapWords base nWords words' ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗
        (if bitmapBit words i then emp else bitClearTok γ i.val ∗ ▷ P i.val) ∗ K)))).trans ?_
  refine sep_mono (allocBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hbit_x0 : rb4.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb3_x0 : rb3.x0 = oldW := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ hb64]; rfl
  have h01 : rb4.x0 = 0#64 ∨ rb4.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then (iprop(emp) : MtIPropFor Extra) else iprop(bitClearTok γ i.val ∗ ▷ P i.val)) =
      (if rb4.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W64 (Or.inl rfl) _).trans hcal4))
  exact hret rb4 hcal_all h01

/-- 64-bit LSE try-set (`LDSETAL`), mode-polymorphic, arbitrary `P`: on winning (`rb'.x0 = 0#64`),
    delivers exclusive `bitClearTok γ idx.toNat ∗ ▷ P idx.toNat`. -/
public theorem allocBitset_trySet_lse_later [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact step_ret_mode (by bv_omega) (elim_ret_alloc_cont hcal h01)

/-- 64-bit LSE try-set (`LDSETAL`), mode-polymorphic, timeless `P idx.toNat`. -/
public theorem allocBitset_trySet_lse_timeless [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} [Timeless (P idx.toNat)]
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_timeless (by bv_omega) hcal h01

/-- 64-bit LSE try-set (`LDSETAL`), mode-polymorphic, arbitrary `P` using one later credit `£ 1`. -/
public theorem allocBitset_trySet_lse_lc [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ (£ 1 : MtIPropFor Extra) ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_lc (by bv_omega) hcal h01

/-- 64-bit LSE try-set (`LDSETAL`) in `.div` mode (`wpStop`), arbitrary `P` without `£ 1`. -/
public theorem allocBitset_trySet_lse [InConstG Extra (AuthSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  refine allocBitset_trySet_lse_before_ret (m := .div) halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_div (by bv_omega) hcal h01

private theorem allocBitset_trySet_byte_lse_before_ret [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    {K : MtIPropFor Extra}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords)
    (hret : ∀ rb' : AtomSep.MachineRegs,
      PreservesCalleeRegs rb rb' →
      (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) →
      iprop(codeWord (fnPc + 32#64) 0xd65f03c0#32 ∗ regsOwnAt tid rb' ∗ erasedTrace ∗
        exclMonAt tid none ∗
        (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) ∗ K) ⊢
        wpModeStop m prog stop tid E (fnPc + 32#64)) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢
      wpModeStop m prog stop tid E fnPc := by
  unfold isAllocBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetSetByteLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetSetByteLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨_hbase_align, _hbound⟩ => ?_
  unfold bitsetSetByteLseWords
  refine step_byte_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let j : Fin 8 := ⟨(idx.toNat % 64) / 8, by omega⟩
  let b : Nat := idx.toNat % 8
  have hb8 : b < 8 := by dsimp [b]; omega
  have hbit_eq : 8 * j.val + b = idx.toNat % 64 := by dsimp [j, b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]; omega
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val + j.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact byte_addr_eq base idx hidx
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ K) =
    iprop(inv N.mask (allocBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))) ?_
  refine (sep_mono (allocBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_byte base words w j) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldB := wordByte (words w) j.val
  let newB : BitVec 8 := (evalAtomicOp .SET .W8 (oldB.zeroExtend 64) (rb2.readReg64 .x4)).truncate 8
  have hnewB : newB = oldB ||| (1#8 <<< b) := by
    simp only [newB, evalAtomicOp_set8, hx4_val]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, hk]
  have hnewWord : setWordByte (words w) j.val newB = words w ||| (1#64 <<< (idx.toNat % 64)) := by
    rw [hnewB, setWordByte_or_bit (words w) j hb8, hbit_eq]
  let words' := updateWord words w (words w ||| (1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W32 .x0 (oldB.zeroExtend 64)
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none))
    (R := iprop((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K))
    (wpOneStep_atomicRmw8 ha20 (by decide : Arm64.decode 0x38e43040#32 = some (.atomicRmw .SET .W8 true true .x4 .x2 .x0)) (by decide) hea)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
          (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
            bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
          setAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e43040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗
            (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
              bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
            setAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo8 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newB)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewWord]
  have hghost := (allocBitset_step_trySet_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none) ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗ K) =
    iprop((setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      (ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
        (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
          bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val)) ∗
        (if bitmapBit words i then emp else bitClearTok γ i.val ∗ ▷ P i.val)) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop((bitmapWords base nWords words' ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗
        (if bitmapBit words i then emp else bitClearTok γ i.val ∗ ▷ P i.val) ∗ K)))).trans ?_
  refine sep_mono (allocBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hbit_x0 : rb4.x0 = if bitmapBit words i then 1#64 else 0#64 := by
    have hrb3_x0 : rb3.x0 = oldB.zeroExtend 64 := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ (by omega)]
    have hlsb : (oldB.zeroExtend 64).getLsbD b = bitmapBit words i := by
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show b < 64 by omega, _root_.decide_true,
        Bool.true_and, oldB, wordByte_getLsbD (words w) j hb8, hbit_eq, bitmapBit, w, i]
    rw [hlsb]
  have h01 : rb4.x0 = 0#64 ∨ rb4.x0 = 1#64 := by rw [hbit_x0]; cases bitmapBit words i <;> simp
  have hcond : (if bitmapBit words i then (iprop(emp) : MtIPropFor Extra) else iprop(bitClearTok γ i.val ∗ ▷ P i.val)) =
      (if rb4.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) := by
    rw [hbit_x0]; cases bitmapBit words i <;> simp [i]
  rw [hcond]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W32 (Or.inl rfl) _).trans hcal4))
  exact hret rb4 hcal_all h01

/-- 8-bit LSE try-set (`LDSETALB`), mode-polymorphic, arbitrary `P` (`▷ P idx.toNat` on win). -/
public theorem allocBitset_trySet_byte_lse_later [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ ▷ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact step_ret_mode (by bv_omega) (elim_ret_alloc_cont hcal h01)

/-- 8-bit LSE try-set (`LDSETALB`), mode-polymorphic, timeless `P idx.toNat`. -/
public theorem allocBitset_trySet_byte_lse_timeless [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} [Timeless (P idx.toNat)]
    {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_timeless (by bv_omega) hcal h01

/-- 8-bit LSE try-set (`LDSETALB`), mode-polymorphic, arbitrary `P` using one later credit `£ 1`. -/
public theorem allocBitset_trySet_byte_lse_lc [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ (£ 1 : MtIPropFor Extra) ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  refine allocBitset_trySet_byte_lse_before_ret halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_lc (by bv_omega) hcal h01

/-- 8-bit LSE try-set (`LDSETALB`) in `.div` mode (`wpStop`), arbitrary `P` without `£ 1`. -/
public theorem allocBitset_trySet_byte_lse [InConstG Extra (AuthSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetSetByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γ idx.toNat ∗ P idx.toNat) else iprop(emp)) -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  refine allocBitset_trySet_byte_lse_before_ret (m := .div) halign hsub hx0 hx1 hidx fun rb' hcal h01 => ?_
  exact ret_alloc_div (by bv_omega) hcal h01

/-- 64-bit LSE atomic bit-clear (`LDCLRAL`), mode-polymorphic, arbitrary `P` without `£ 1`:
    consumes exclusive `bitClearTok γ idx.toNat ∗ P idx.toNat`, clears bit `idx` back to `0`,
    and proves `rb'.x0 = 1#64` (the bit was indeed set). -/
public theorem allocBitset_clear_lse [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetClearWordLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetClearWordLseWords ∗ isAllocBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) ⊢ _
  unfold isAllocBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetClearWordLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetClearWordLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => ?_
  unfold bitsetClearWordLseWords
  refine step_word_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have ha32 : (fnPc + 32#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  have hb64 : b < 64 := by dsimp [b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact word_addr_eq base idx hidx hbound
  have hea_align : (base + BitVec.ofNat 64 (8 * w.val)).toNat % 8 = 0 :=
    word_addr_align8 base w hbase_align hbound
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(inv N.mask (allocBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))) ?_
  refine (sep_mono (allocBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words w) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldW := words w
  let newW : BitVec 64 := evalAtomicOp .CLR .W64 oldW (rb2.readReg64 .x4)
  have hnewW : newW = oldW &&& ~~~(1#64 <<< b) := by simp only [newW, evalAtomicOp_clr64, hx4_val]
  let words' := updateWord words w (words w &&& ~~~(1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W64 .x0 oldW
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none))
    (R := iprop((∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))
    (wpOneStep_atomicRmw64 ha20 (by decide : Arm64.decode 0xf8e41040#32 = some (.atomicRmw .CLR .W64 true true .x4 .x2 .x0)) (by decide) hea hea_align)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗
          (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
            bitmapWords base nWords (updateWord words w v'))) ∗
          setAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0xf8e41040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) oldW ∗ exclMonAt tid r ∗
            (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
              bitmapWords base nWords (updateWord words w v')) ∗
            setAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
            bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo64 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v'))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newW)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewW, oldW, b]
  have hghost : iprop(setAuth (Extra := Extra) γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat) ⊢
      AtomSep.MtIris.fupd (E \ N.mask) (E \ N.mask)
        iprop(⌜bitmapBit words i = true⌝ ∗ setAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) :=
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl later_intro))).trans
      ((allocBitset_step_clear_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask)))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗ exclMonAt tid none) ∗
      (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
        bitmapWords base nWords (updateWord words w v')) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop((setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat) ∗
      (ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) newW ∗
        (∀ v', ptsTo64 (base + BitVec.ofNat 64 (8 * w.val)) (.own 1) v' -∗
          bitmapWords base nWords (updateWord words w v'))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((⌜bitmapBit words i = true⌝ ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop(⌜bitmapBit words i = true⌝ ∗
      ((bitmapWords base nWords words' ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun hbit => ?_
  refine sep_mono (allocBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hx0_one : rb4.x0 = 1#64 := by
    have hrb3_x0 : rb3.x0 = oldW := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ hb64]
    have : oldW.getLsbD b = true := hbit
    simp [this]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W64 (Or.inl rfl) _).trans hcal4))
  exact step_ret_mode ha32 (elim_ret_clear_cont hcal_all hx0_one)

/-- 8-bit LSE atomic bit-clear (`LDCLRALB`), mode-polymorphic, arbitrary `P` without `£ 1`:
    consumes exclusive `bitClearTok γ idx.toNat ∗ P idx.toNat`, clears bit `idx` back to `0`,
    and proves `rb'.x0 = 1#64`. -/
public theorem allocBitset_clear_byte_lse [InConstG Extra (AuthSetUR Nat)]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetClearByteLseWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E fnPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetClearByteLseWords ∗ isAllocBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) ⊢ _
  unfold isAllocBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetClearByteLseWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (codeWords fnPc bitsetClearByteLseWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
        (mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨_hbase_align, _hbound⟩ => ?_
  unfold bitsetClearByteLseWords
  refine step_byte_addr_prefix halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have ha32 : (fnPc + 32#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp32 : fnPc + 24#64 + 8#64 = fnPc + 32#64 := by bv_omega
  refine step_mask_prefix ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, codeWords_cons, hp24]
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let j : Fin 8 := ⟨(idx.toNat % 64) / 8, by omega⟩
  let b : Nat := idx.toNat % 8
  have hb8 : b < 8 := by dsimp [b]; omega
  have hbit_eq : 8 * j.val + b = idx.toNat % 64 := by dsimp [j, b]; omega
  have hx3_val : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx3_toNat : rb2.x3.toNat % 64 = b := by rw [hx3_val]; simp [b]; omega
  have hea : rb2.readReg64 .x2 = base + BitVec.ofNat 64 (8 * w.val + j.val) := by
    rw [show rb2.readReg64 .x2 = rb2.x2 from rfl, hx2_2, hx2_1]
    exact byte_addr_eq base idx hidx
  have hx4_val : rb2.readReg64 .x4 = (1#64 <<< b) := by
    rw [show rb2.readReg64 .x4 = rb2.x4 from rfl, hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2]; exact hx3_toNat
    rw [h3]
  refine wpModeStop_step_inv hsub (mtEntails_of_eq (by ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0x38e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(inv N.mask (allocBitsetInv γ base nWords P) ∗
      (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))) ?_
  refine (sep_mono (allocBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words ∗ setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val))) ∗
      mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(bitmapWords base nWords words ∗
      (setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_byte base words w j) .rfl).trans ?_
  have hdup_tr : (erasedTrace : MtIPropFor Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) := persistent_sep_dup.1
  let oldB := wordByte (words w) j.val
  let newB : BitVec 8 := (evalAtomicOp .CLR .W8 (oldB.zeroExtend 64) (rb2.readReg64 .x4)).truncate 8
  have hnewB : newB = oldB &&& ~~~(1#8 <<< b) := by
    simp only [newB, evalAtomicOp_clr8, hx4_val]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate, hk]
  have hnewWord : setWordByte (words w) j.val newB = words w &&& ~~~(1#64 <<< (idx.toNat % 64)) := by
    rw [hnewB, setWordByte_and_not_bit (words w) j hb8, hbit_eq]
  let words' := updateWord words w (words w &&& ~~~(1#64 <<< (idx.toNat % 64)))
  let rb3 := rb2.writeReg .W32 .x0 (oldB.zeroExtend 64)
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ regsOwnAt tid rb2 ∗
      ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none))
    (R := iprop((∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))
    (wpOneStep_atomicRmw8 ha20 (by decide : Arm64.decode 0x38e41040#32 = some (.atomicRmw .CLR .W8 true true .x4 .x2 .x0)) (by decide) hea)
    (by
      refine (mtEntails_of_eq (by ac_rfl :
        iprop((ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗
          (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
            bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
          setAuth γ (bitmapSet words) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
          mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
          regsOwnAt tid rb2 ∗ erasedTrace ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
        iprop(erasedTrace ∗
          (mtCpuLse ∗ codeWord (fnPc + 20#64) 0x38e41040#32 ∗ regsOwnAt tid rb2 ∗
            ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) oldB ∗ exclMonAt tid r ∗
            (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
              bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
            setAuth γ (bitmapSet words) ∗
            bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
            codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
            bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
      exact (sep_mono hdup_tr .rfl).trans (mtEntails_of_eq (by ac_rfl)))
    ?_
  rw [hp24, threadContOf_runnable]
  have hrepack : iprop(ptsTo8 (Extra := Extra) (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ⊢
      bitmapWords base nWords words' := by
    refine (sep_mono .rfl (forall_elim newB)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    simp only [words', hnewWord]
  have hghost : iprop(setAuth (Extra := Extra) γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat) ⊢
      AtomSep.MtIris.fupd (E \ N.mask) (E \ N.mask)
        iprop(⌜bitmapBit words i = true⌝ ∗ setAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) :=
    (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl later_intro))).trans
      ((allocBitset_step_clear_ghost γ words i (fun k => iprop(▷ P k))).trans (bupd_fupd (E := E \ N.mask)))
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb3 ∗ ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗ exclMonAt tid none) ∗
      (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
        bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b'))) ∗
      setAuth γ (bitmapSet words) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
      codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop((setAuth γ (bitmapSet words) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words k) (fun k => iprop(▷ P k.val)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat) ∗
      (ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) newB ∗
        (∀ b', ptsTo8 (base + BitVec.ofNat 64 (8 * w.val + j.val)) (.own 1) b' -∗
          bitmapWords base nWords (updateWord words w (setWordByte (words w) j.val b')))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)))).trans ?_
  refine ((sep_mono hghost (sep_mono hrepack .rfl)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((⌜bitmapBit words i = true⌝ ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      bitmapWords base nWords words' ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K)) =
    iprop(⌜bitmapBit words i = true⌝ ∗
      ((bitmapWords base nWords words' ∗ setAuth γ (bitmapSet words') ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => iprop(▷ P k.val))) ∗
      (codeWords (fnPc + 24#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb3 ∗ erasedTrace ∗ exclMonAt tid none ∗ K))))).trans ?_
  refine mtU_sep_pure_elim_l fun hbit => ?_
  refine sep_mono (allocBitset_close_inv γ base nWords P words') ?_
  refine step_bit_suffix_before_ret ha24 fun rb4 hcal4 hx0_4 => ?_
  rw [hp32]
  have hx0_one : rb4.x0 = 1#64 := by
    have hrb3_x0 : rb3.x0 = oldB.zeroExtend 64 := by
      simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3.toNat % 64 = b := by
      have : rb3.x3 = rb2.x3 := by
        simp [rb3, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
      rw [this, hx3_toNat]
    rw [hx0_4, hrb3_x0, hrb3_x3, bit_extract_01 _ (by omega)]
    have hlsb : (oldB.zeroExtend 64).getLsbD b = true := by
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show b < 64 by omega, _root_.decide_true,
        Bool.true_and, oldB, wordByte_getLsbD (words w) j hb8, hbit_eq]
      exact hbit
    simp [hlsb]
  have hcal_all : PreservesCalleeRegs rb rb4 :=
    hcal1.trans (hcal2.trans ((preservesCalleeRegs_writeReg_caller rb2 .W32 (Or.inl rfl) _).trans hcal4))
  exact step_ret_mode ha32 (elim_ret_clear_cont hcal_all hx0_one)

/-- Loop body helper for 64-bit LL/SC atomic bit-clear (`LDAXR`+`BIC`+`STLXR`+`CBNZ`) with
    bundled persistent context `Ctx`. -/
private theorem allocBitset_clear_llsc_loop [InConstG Extra (AuthSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs}
    {Ctx K : MtIPropFor Extra} [Persistent Ctx]
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hidx : idx.toNat < 64 * nWords)
    (hbase_align : base.toNat % 8 = 0) (hbound : base.toNat + 8 * nWords < 2 ^ 64)
    (hLd : Ctx ⊢ codeWord (fnPc + 20#64) 0xc85ffc40#32)
    (hBic : Ctx ⊢ codeWord (fnPc + 24#64) 0x8a240005#32)
    (hSt : Ctx ⊢ codeWord (fnPc + 28#64) 0xc806fc45#32)
    (hBr : Ctx ⊢ codeWord (fnPc + 32#64) 0x35ffffa6#32)
    (hTail : Ctx ⊢ codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32])
    (hIV : Ctx ⊢ inv N.mask (allocBitsetInv γ base nWords P))
    (hTr : Ctx ⊢ erasedTrace)
    (hK : K = iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop .div prog stop tid E rb.x30)) :
    let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
    let b : Nat := idx.toNat % 64
    let ea : BitVec 64 := base + BitVec.ofNat 64 (8 * w.val)
    ∀ st : AtomSep.MachineRegs × ExclRes,
      iprop(⌜st.1.x2 = ea ∧ st.1.x3 = BitVec.ofNat 64 b ∧ st.1.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb st.1⌝ ∗
        Ctx ∗ regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) ⊢
      wpStop prog stop tid E (fnPc + 20#64) := by
  intro w b ea
  let i : Fin (64 * nWords) := ⟨idx.toNat, hidx⟩
  have hb64 : b < 64 := by dsimp [b]; omega
  have hea_align : ea.toNat % 8 = 0 := word_addr_align8 base w hbase_align hbound
  have ha20 : (fnPc + 20#64).toNat % 4 = 0 := by bv_omega
  have ha24 : (fnPc + 24#64).toNat % 4 = 0 := by bv_omega
  have ha28 : (fnPc + 28#64).toNat % 4 = 0 := by bv_omega
  have ha32 : (fnPc + 32#64).toNat % 4 = 0 := by bv_omega
  have ha36 : (fnPc + 36#64).toNat % 4 = 0 := by bv_omega
  have ha44 : (fnPc + 44#64).toNat % 4 = 0 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp28 : fnPc + 24#64 + 4#64 = fnPc + 28#64 := by bv_omega
  have hp32 : fnPc + 28#64 + 4#64 = fnPc + 32#64 := by bv_omega
  have hp36 : fnPc + 32#64 + 4#64 = fnPc + 36#64 := by bv_omega
  have hp44 : fnPc + 36#64 + 8#64 = fnPc + 44#64 := by bv_omega
  have hpBack : fnPc + 32#64 + (-12#64) = fnPc + 20#64 := by bv_omega
  let loopP : AtomSep.MachineRegs × ExclRes → MtIPropFor Extra := fun st =>
    iprop(⌜st.1.x2 = ea ∧ st.1.x3 = BitVec.ofNat 64 b ∧ st.1.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb st.1⌝ ∗
      Ctx ∗ regsOwnAt tid st.1 ∗ exclMonAt tid st.2 ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)
  let IH : MtIPropFor Extra :=
    iprop(∀ y : AtomSep.MachineRegs × ExclRes, loopP y -∗ wpStop prog stop tid E (fnPc + 20#64))
  have hCtx_ld : Ctx ⊢ iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hLd).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_bic : Ctx ⊢ iprop(codeWord (fnPc + 24#64) 0x8a240005#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hBic).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_st : Ctx ⊢ iprop(codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hSt).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_br : Ctx ⊢ iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) :=
    (pers_dup_extract hBr).trans (sep_mono .rfl (pers_dup_extract hTr))
  have hCtx_tail : Ctx ⊢ iprop(codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace) :=
    (pers_dup_extract hTail).trans (sep_mono .rfl hTr)
  refine wpStop_loeb_at (P := loopP) fun ⟨rb_l, r_l⟩ => ?_
  change iprop(▷ IH ∗ (⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
    Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)) ⊢ _
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(▷ IH ∗ (⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
      Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)) =
    iprop(⌜rb_l.x2 = ea ∧ rb_l.x3 = BitVec.ofNat 64 b ∧ rb_l.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_l⌝ ∗
      (▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hl_x2, hl_x3, hl_x4, hl_cal⟩ => ?_
  -- +20: LDAXR X0, [X2]
  rw [← wpModeStop_div]
  refine wpModeStop_step_inv (m := .div) (I := allocBitsetInv γ base nWords P)
    (R := iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)) hsub
    ((mtEntails_of_eq (by ac_rfl :
      iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
      iprop(Ctx ∗ (▷ IH ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans
      ((sep_mono (pers_dup_extract hIV) .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  refine (sep_mono (allocBitset_open_inv (E \ N.mask) γ base nWords P) .rfl).trans ?_
  refine fupd_frame_r.trans ((AtomSep.MtIris.fupd_mono ?_).trans fupd_wpOneStepModeStop)
  refine sep_exists_right.1.trans (exists_elim fun words0 => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words0 ∗ setAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val))) ∗
      ▷ IH ∗ Ctx ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(bitmapWords base nWords words0 ∗ Ctx ∗
      (setAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
        ▷ IH ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words0 w) (sep_mono hCtx_ld .rfl)).trans ?_
  let w0 := words0 w
  let rb_ld := rb_l.writeReg .W64 .x0 w0
  refine wpOneStepModeStop_mode_run_of_tot
    (A := iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ regsOwnAt tid rb_l ∗ ptsTo64 ea (.own 1) w0 ∗
      exclMonAt tid r_l ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb_ld ∗ ptsTo64 ea (.own 1) w0 ∗ exclMonAt tid (some (ea, leBytes64 w0))))
    (R := iprop((∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v')) ∗
      setAuth γ (bitmapSet words0) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
      ▷ IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))
    (wpOneStep_ldxr64 ha20 (by decide : Arm64.decode 0xc85ffc40#32 = some (.ldxr .W64 true .x2 .x0)) (by decide) (by rw [show rb_l.readReg64 .x2 = rb_l.x2 from rfl, hl_x2]) hea_align)
    (mtEntails_of_eq (by dsimp only [ea]; ac_rfl)) ?_
  rw [hp24, threadContOf_runnable, wpModeStop_div]
  have hrepack0 : iprop(ptsTo64 (Extra := Extra) ea (.own 1) w0 ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v'))) ⊢
      bitmapWords base nWords words0 := by
    refine (sep_mono .rfl (forall_elim w0)).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
    rw [updateWord_self]
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb_ld ∗ ptsTo64 ea (.own 1) w0 ∗ exclMonAt tid (some (ea, leBytes64 w0))) ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v')) ∗
      setAuth γ (bitmapSet words0) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val)) ∗
      ▷ IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(((ptsTo64 ea (.own 1) w0 ∗ (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words0 w v'))) ∗
        setAuth γ (bitmapSet words0) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words0 k) (fun k => iprop(▷ P k.val))) ∗
      (▷ IH ∗ Ctx ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine (sep_mono ((sep_mono hrepack0 .rfl).trans (allocBitset_close_inv γ base nWords P words0)) ?_).trans AtomSep.MtIris.fupd_intro
  -- +24: BIC X5, X0, X4 (strips ▷ IH and mints £ 1)
  let rb_bic := rb_ld.writeReg .W64 .x5 (rb_ld.x0 &&& ~~~rb_ld.x4)
  refine wpStop_step_run_later
    (A := iprop(codeWord (fnPc + 24#64) 0x8a240005#32 ∗ regsOwnAt tid rb_ld ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb_bic))
    (L := IH)
    (R := iprop(Ctx ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))
    (wpOneStep_evalPureWord ha24 (eval_bic_x5_x0_x4 (fnPc + 24#64) rb_ld))
    ((mtEntails_of_eq (by ac_rfl :
      iprop(▷ IH ∗ Ctx ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
      iprop(Ctx ∗ (▷ IH ∗ regsOwnAt tid rb_ld ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans
      ((sep_mono hCtx_bic .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  rw [hp28]
  have hbic_x0 : rb_bic.x0 = w0 := by
    simp [rb_bic, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
  have hbic_x2 : rb_bic.x2 = ea := by
    simp [rb_bic, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x2]
  have hbic_x3 : rb_bic.x3 = BitVec.ofNat 64 b := by
    simp [rb_bic, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x3]
  have hbic_x4 : rb_bic.x4 = (1#64 <<< b) := by
    simp [rb_bic, rb_ld, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x4]
  have hbic_x5 : rb_bic.readReg64 .x5 = (w0 &&& ~~~(1#64 <<< b)) := by
    simp [rb_bic, rb_ld, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readGpr, AtomSep.MachineRegs.writeReg,
      AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr, hl_x4]
  have hbic_cal : PreservesCalleeRegs rb rb_bic :=
    hl_cal.trans ((preservesCalleeRegs_writeReg_caller rb_l .W64 (Or.inl rfl) _).trans
      (preservesCalleeRegs_writeReg_caller rb_ld .W64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _))
  -- +28: STLXR W6, X5, [X2] (opens invariant WITHOUT ▷ using £ 1)
  refine wpStop_step_inv_lc (I := allocBitsetInv γ base nWords P)
    (R := iprop(IH ∗ Ctx ∗ regsOwnAt tid rb_bic ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)) hsub
    ((mtEntails_of_eq (by ac_rfl :
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb_bic ∗ IH ∗ Ctx ∗
        exclMonAt tid (some (ea, leBytes64 w0)) ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
      iprop(Ctx ∗ ((£ 1 : MtIPropFor Extra) ∗ IH ∗ regsOwnAt tid rb_bic ∗
        exclMonAt tid (some (ea, leBytes64 w0)) ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans
      ((sep_mono (pers_dup_extract hIV) .rfl).trans (mtEntails_of_eq (by ac_rfl)))) ?_
  unfold allocBitsetInv
  refine sep_exists_right.1.trans (exists_elim fun words_cur => ?_)
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((bitmapWords base nWords words_cur ∗ setAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val)) ∗
      IH ∗ Ctx ∗ regsOwnAt tid rb_bic ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(bitmapWords base nWords words_cur ∗ Ctx ∗
      (setAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        IH ∗ regsOwnAt tid rb_bic ∗ exclMonAt tid (some (ea, leBytes64 w0)) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))).trans ?_
  refine (sep_mono (bitmapWords_focus_word base words_cur w) (sep_mono hCtx_st .rfl)).trans ?_
  let rb_ok := rb_bic.writeReg .W32 .x6 0#64
  let rb_fail := rb_bic.writeReg .W32 .x6 1#64
  refine wpOneStepModeStop_div_of_tot
    (A := iprop(codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ regsOwnAt tid rb_bic ∗ ptsTo64 ea (.own 1) (words_cur w) ∗
      exclMonAt tid (some (ea, leBytes64 w0)) ∗ erasedTrace))
    (R := iprop((∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
      setAuth γ (bitmapSet words_cur) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
      IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))
    (wpOneStep_stxr64 ha28 (by decide : Arm64.decode 0xc806fc45#32 = some (.stxr .W64 true .x6 .x2 .x5)) (by decide) (by rw [show rb_bic.readReg64 .x2 = rb_bic.x2 from rfl, hbic_x2]) hea_align)
    (mtEntails_of_eq (by dsimp only [ea]; ac_rfl)) fun tn => ?_
  refine (mtEntails_of_eq (by ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
      (⌜tn = .runnable (fnPc + 28#64 + 4#64)⌝ ∗ exclMonAt tid none ∗
        ((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5)) ∨
         (regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w)))) ∗
      (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
      setAuth γ (bitmapSet words_cur) ∗
      bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
      IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(⌜tn = .runnable (fnPc + 28#64 + 4#64)⌝ ∗
      (((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5)) ∨
        (regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w))) ∗
      (exclMonAt tid none ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
        setAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra)))))).trans ?_
  refine mtU_sep_pure_elim_l fun htn => ?_
  rw [htn, hp32, threadContOf_runnable]
  refine mtSep_or_l ?_ ?_
  · -- Commit branch (`words_cur w = w0`, `x6 = 0`)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((⌜words_cur w = w0⌝ ∗ regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5)) ∗
        (exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          setAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop(⌜words_cur w = w0⌝ ∗
        (regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5) ∗ exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          setAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          bitClearTok γ idx.toNat ∗ P idx.toNat ∗ Ctx ∗ K ∗ (IH ∗ (£ 1 : MtIPropFor Extra)))))).trans ?_
    refine mtU_sep_pure_elim_l fun hcur_eq => ?_
    let words' := updateWord words_cur w (words_cur w &&& ~~~(1#64 <<< (idx.toNat % 64)))
    have hrepack' : iprop(ptsTo64 (Extra := Extra) ea (.own 1) (rb_bic.readReg64 .x5) ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ⊢
        bitmapWords base nWords words' := by
      refine (sep_mono .rfl (forall_elim (rb_bic.readReg64 .x5))).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
      simp only [words', hbic_x5, hcur_eq, b]
    have hghost := (allocBitset_step_clear_ghost γ words_cur i P).trans (bupd_fupd (E := E \ N.mask))
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(regsOwnAt tid rb_ok ∗ ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5) ∗ exclMonAt tid none ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
        setAuth γ (bitmapSet words_cur) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗ Ctx ∗ K ∗ (IH ∗ (£ 1 : MtIPropFor Extra))) =
      iprop((setAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          bitClearTok γ idx.toNat ∗ P idx.toNat) ∗
        (ptsTo64 ea (.own 1) (rb_bic.readReg64 .x5) ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K) ∗ (IH ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine ((sep_mono hghost (sep_mono hrepack' sep_elim_left)).trans fupd_frame_r).trans (AtomSep.MtIris.fupd_mono ?_)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((⌜bitmapBit words_cur i = true⌝ ∗ setAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => P k.val)) ∗
        bitmapWords base nWords words' ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K)) =
      iprop(⌜bitmapBit words_cur i = true⌝ ∗
        ((bitmapWords base nWords words' ∗ setAuth γ (bitmapSet words') ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words' k) (fun k => P k.val)) ∗
        (Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K))))).trans ?_
    refine mtU_sep_pure_elim_l fun hbit => ?_
    refine sep_mono (exists_intro (Ψ := fun ws => iprop(bitmapWords base nWords ws ∗
        setAuth γ (bitmapSet ws) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit ws k) (fun k => P k.val))) words') ?_
    -- +32: CBNZ W6, #-12 (not taken since w6 = 0)
    rw [← wpModeStop_div]
    have hx6_ok : rb_ok.x6 = 0#64 := by
      simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    refine (sep_mono hCtx_br .rfl).trans ((mtEntails_of_eq (by ac_rfl :
      iprop((codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) ∗
        regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K) =
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_ok ∗ erasedTrace ∗
        (Ctx ∗ exclMonAt tid none ∗ K)))).trans ?_)
    refine step_pure_mode (m := .div) ha32 (eval_cbnz_w6_m12_zero (fnPc + 32#64) rb_ok hx6_ok) ?_
    rw [hp36]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_ok ∗ erasedTrace ∗
        (Ctx ∗ exclMonAt tid none ∗ K)) =
      iprop((Ctx ∗ regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K) ∗
        (codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace)))).trans ?_
    refine sep_elim_left.trans ((sep_mono hCtx_tail .rfl).trans ?_)
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗ erasedTrace) ∗
        regsOwnAt tid rb_ok ∗ exclMonAt tid none ∗ K) =
      iprop(codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
        regsOwnAt tid rb_ok ∗ erasedTrace ∗ (exclMonAt tid none ∗ K)))).trans ?_
    refine step_bit_suffix_before_ret (m := .div) ha36 fun rb4 hcal4 hx0_4 => ?_
    rw [hp44]
    have hx0_one : rb4.x0 = 1#64 := by
      have hrb_x0 : rb_ok.x0 = w0 := by
        simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.writeGpr, hbic_x0]
      have hrb_x3 : rb_ok.x3.toNat % 64 = b := by
        have : rb_ok.x3 = BitVec.ofNat 64 b := by
          simp [rb_ok, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
            AtomSep.MachineRegs.writeGpr, hbic_x3]
        rw [this]; simp [b]
      rw [hx0_4, hrb_x0, hrb_x3, ← hcur_eq, bit_extract_01 _ hb64]
      have : (words_cur w).getLsbD b = true := hbit
      simp [this]
    have hcal_all : PreservesCalleeRegs rb rb4 :=
      hbic_cal.trans ((preservesCalleeRegs_writeReg_caller rb_bic .W32 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _).trans hcal4)
    refine step_ret_mode (m := .div) ha44 ?_
    rw [hK]
    exact elim_ret_clear_cont (m := .div) hcal_all hx0_one
  · -- Fail branch (`x6 = 1`, jump back to `fnPc + 20#64` and apply `IH`)
    have hrepack_f : iprop(ptsTo64 (Extra := Extra) ea (.own 1) (words_cur w) ∗
        (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ⊢
        bitmapWords base nWords words_cur := by
      refine (sep_mono .rfl (forall_elim (words_cur w))).trans (wand_elim_right.trans (mtEntails_of_eq ?_))
      rw [updateWord_self]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop((regsOwnAt tid rb_fail ∗ ptsTo64 ea (.own 1) (words_cur w)) ∗
        (exclMonAt tid none ∗
          (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v')) ∗
          setAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val) ∗
          IH ∗ Ctx ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop(((ptsTo64 ea (.own 1) (words_cur w) ∗
            (∀ v', ptsTo64 ea (.own 1) v' -∗ bitmapWords base nWords (updateWord words_cur w v'))) ∗
          setAuth γ (bitmapSet words_cur) ∗
          bigSepSub (64 * nWords) (fun k => !bitmapBit words_cur k) (fun k => P k.val)) ∗
        (Ctx ∗ regsOwnAt tid rb_fail ∗ IH ∗ exclMonAt tid none ∗
          bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine (sep_mono ((sep_mono hrepack_f .rfl).trans
      (exists_intro (Ψ := fun ws => iprop(bitmapWords base nWords ws ∗
        setAuth γ (bitmapSet ws) ∗
        bigSepSub (64 * nWords) (fun k => !bitmapBit ws k) (fun k => P k.val))) words_cur)) ?_).trans AtomSep.MtIris.fupd_intro
    rw [← wpModeStop_div]
    have hx6_f : rb_fail.x6 = 1#64 := by
      simp [rb_fail, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]
    refine (sep_mono hCtx_br .rfl).trans ((mtEntails_of_eq (by ac_rfl :
      iprop((codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ Ctx) ∗
        regsOwnAt tid rb_fail ∗ IH ∗ exclMonAt tid none ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra)) =
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_fail ∗ erasedTrace ∗
        (IH ∗ Ctx ∗ exclMonAt tid none ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra))))).trans ?_)
    refine step_pure_mode (m := .div) ha32 (eval_cbnz_w6_m12_one (fnPc + 32#64) rb_fail hx6_f) ?_
    rw [hpBack, wpModeStop_div]
    have hf_cond : rb_fail.x2 = ea ∧ rb_fail.x3 = BitVec.ofNat 64 b ∧
        rb_fail.x4 = (1#64 <<< b) ∧ PreservesCalleeRegs rb rb_fail := by
      refine ⟨?_, ?_, ?_, hbic_cal.trans
        (preservesCalleeRegs_writeReg_caller rb_bic .W32 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _)⟩ <;>
        simp [rb_fail, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.writeGpr, hbic_x2, hbic_x3, hbic_x4]
    refine (mtEntails_of_eq (by ac_rfl :
      iprop(codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ regsOwnAt tid rb_fail ∗ erasedTrace ∗
        (IH ∗ Ctx ∗ exclMonAt tid none ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K ∗ (£ 1 : MtIPropFor Extra))) =
      iprop((IH ∗ (Ctx ∗ regsOwnAt tid rb_fail ∗ exclMonAt tid none ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)) ∗
        (codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra))))).trans ?_
    refine sep_elim_left.trans ((sep_mono (forall_elim (rb_fail, none))
      (emp_sep.2.trans (sep_mono (pure_intro hf_cond) .rfl))).trans wand_elim_left)

/-- 64-bit LL/SC atomic bit-clear (`LDAXR` + `BIC` + `STLXR` + `CBNZ`) in `.div` mode (`wpStop`),
    arbitrary `P` without `£ 1`: consumes exclusive `bitClearTok γ idx.toNat ∗ P idx.toNat`,
    clears bit `idx` back to `0`, and proves `rb'.x0 = 1#64`. -/
public theorem allocBitset_clear_llsc [InConstG Extra (AuthSetUR Nat)]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {base fnPc idx : BitVec 64} {nWords : Nat}
    {P : Nat → MtIPropFor Extra} {rb : AtomSep.MachineRegs} {r : ExclRes}
    (halign : fnPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = base) (hx1 : rb.x1 = idx) (hidx : idx.toNat < 64 * nWords) :
    iprop(codeWords (Extra := Extra) fnPc bitsetClearWordLlscWords ∗
        isAllocBitset N γ base nWords P ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗
        bitClearTok γ idx.toNat ∗ P idx.toNat ∗
        (∀ rb' : AtomSep.MachineRegs,
          ⌜PreservesCalleeRegs rb rb'⌝ -∗
          ⌜rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  rw [← wpModeStop_div]
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : AtomSep.MachineRegs,
      ⌜PreservesCalleeRegs rb rb'⌝ -∗ ⌜rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpModeStop .div prog stop tid E rb.x30)
  change iprop(codeWords fnPc bitsetClearWordLlscWords ∗ isAllocBitset N γ base nWords P ∗
    erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) ⊢ _
  unfold isAllocBitset
  refine (mtEntails_of_eq (by ac_rfl :
    iprop(codeWords fnPc bitsetClearWordLlscWords ∗
      (⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗ mtCpuLse ∗ inv N.mask (allocBitsetInv γ base nWords P)) ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(⌜base.toNat % 8 = 0 ∧ base.toNat + 8 * nWords < 2 ^ 64⌝ ∗
      (mtCpuLse ∗
        (codeWords fnPc bitsetClearWordLlscWords ∗ regsOwnAt tid rb ∗ erasedTrace ∗
          (inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K)))))).trans ?_
  refine mtU_sep_pure_elim_l fun ⟨hbase_align, hbound⟩ => sep_elim_right.trans ?_
  unfold bitsetClearWordLlscWords
  refine step_word_addr_prefix (m := .div) halign hx0 hx1 fun rb1 hcal1 hx2_1 hx3_1 => ?_
  have ha12 : (fnPc + 12#64).toNat % 4 = 0 := by bv_omega
  have hp20 : fnPc + 12#64 + 8#64 = fnPc + 20#64 := by bv_omega
  have hp24 : fnPc + 20#64 + 4#64 = fnPc + 24#64 := by bv_omega
  have hp28 : fnPc + 24#64 + 4#64 = fnPc + 28#64 := by bv_omega
  have hp32 : fnPc + 28#64 + 4#64 = fnPc + 32#64 := by bv_omega
  have hp36 : fnPc + 32#64 + 4#64 = fnPc + 36#64 := by bv_omega
  refine step_mask_prefix (m := .div) ha12 fun rb2 hcal2 hx2_2 hx3_2 hx4_2 => ?_
  rw [hp20, wpModeStop_div]
  rw [codeWords_cons, hp24, codeWords_cons, hp28, codeWords_cons, hp32, codeWords_cons, hp36]
  let w : Fin nWords := ⟨idx.toNat / 64, Nat.div_lt_of_lt_mul (by omega)⟩
  let b : Nat := idx.toNat % 64
  let ea : BitVec 64 := base + BitVec.ofNat 64 (8 * w.val)
  have hx2_init : rb2.x2 = ea := by rw [hx2_2, hx2_1]; exact word_addr_eq base idx hidx hbound
  have hx3_init : rb2.x3 = BitVec.ofNat 64 b := by
    rw [hx3_2, hx3_1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, b]
    omega
  have hx4_init : rb2.x4 = (1#64 <<< b) := by
    rw [hx4_2]
    have h3 : rb1.x3.toNat % 64 = b := by rw [← hx3_2, hx3_init]; simp [b]
    rw [h3]
  let Ctx : MtIPropFor Extra :=
    iprop(codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ codeWord (fnPc + 24#64) 0x8a240005#32 ∗
      codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗
      codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32] ∗
      inv N.mask (allocBitsetInv γ base nWords P) ∗ erasedTrace)
  refine (mtEntails_of_eq (by dsimp only [Ctx]; ac_rfl :
    iprop((codeWord (fnPc + 20#64) 0xc85ffc40#32 ∗ codeWord (fnPc + 24#64) 0x8a240005#32 ∗
        codeWord (fnPc + 28#64) 0xc806fc45#32 ∗ codeWord (fnPc + 32#64) 0x35ffffa6#32 ∗
        codeWords (fnPc + 36#64) [0x9ac32400#32, 0x92400000#32, 0xd65f03c0#32]) ∗
      regsOwnAt tid rb2 ∗ erasedTrace ∗ inv N.mask (allocBitsetInv γ base nWords P) ∗ exclMonAt tid r ∗
      bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K) =
    iprop(Ctx ∗ regsOwnAt tid rb2 ∗ exclMonAt tid r ∗ bitClearTok γ idx.toNat ∗ P idx.toNat ∗ K))).trans ?_
  refine (emp_sep.2.trans (sep_mono (pure_intro (And.intro hx2_init (And.intro hx3_init (And.intro hx4_init (hcal1.trans hcal2))))) .rfl)).trans ?_
  exact allocBitset_clear_llsc_loop (Ctx := Ctx) (K := K) halign hsub hidx hbase_align hbound
    sep_elim_left (sep_elim_right.trans sep_elim_left)
    (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))
    (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_right)))))
    rfl (rb2, r)

end AllocBitset

end ProofLib.Arm64.Concurrent.Lib

