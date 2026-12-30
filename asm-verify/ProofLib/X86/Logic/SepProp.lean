/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Sep.Tactics

/-!
# Derived x86-64 Separation-Logic Combinators & Tactic Registration (`ProofLib.X86.Logic.SepProp`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.X86:Proof`, zero `Iris` imports).
- **Purpose**: Re-exports `ProofLib.X86.Logic.Core` and `ProofLib.X86.Sep.Tactics` (activating
  `sep_perm`, `sep_cancel`, `sep_frame`, `sep_frame!`, `sep_rw`, and `sep_apply` on `X86.SepProp`)
  together with `sepBig` and ergonomic persistence, pure, wand, existential, and `bupd` combinators.
-/

set_option autoImplicit false

public section

namespace X86

open scoped X86.SepNotation

/-! ## Persistence Extraction Combinators -/

/-- Copy any persistent consequence `C` of `P` alongside `P` without consuming `P`. -/
theorem extract_pers {P C : SepProp} [SepPersistent C] (h : P ⊢ C) :
    P ⊢ (C ∗ P) := by
  have h1 : P ⊢ (C ∧ₛ P) := sepAnd_intro h Entails.rfl
  rwa [pers_and_eq_sepConj C P] at h1

/-- Propositional equality form of `extract_pers`. -/
theorem extract_pers_eq {P C : SepProp} [SepPersistent C] (h : P ⊢ C) :
    P = (C ∗ P) :=
  Entails.antisymm (extract_pers h) (sepConj_elim_right C P)

/-! ## Pure, Wand, Existential, & `bupd` Helpers -/

theorem sepConj_pure_swap (P : SepProp) (φ : Prop) : (P ∗ ⌜φ⌝) = (⌜φ⌝ ∗ P) :=
  sepConj_comm P ⌜φ⌝

theorem pure_sepConj_intro_right {P Q : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (Q ∗ ⌜φ⌝) := by
  rw [sepConj_comm]; exact pure_sepConj_intro_left hφ h

theorem pure_sepConj_elim_right {P Q : SepProp} {φ : Prop} (h : φ → (P ⊢ Q)) :
    (P ∗ ⌜φ⌝) ⊢ Q := by
  rw [sepConj_comm]; exact pure_sepConj_elim_left h

theorem pure_sepConj_right_iff {P Q : SepProp} {φ : Prop} :
    ((P ∗ ⌜φ⌝) ⊢ Q) ↔ (φ → (P ⊢ Q)) := by
  rw [sepConj_comm]; exact pure_sepConj_left_iff

theorem pure_eq_emp_of_true {φ : Prop} (h : φ) : (⌜φ⌝ : SepProp) = emp := by
  rw [propext ⟨fun _ => trivial, fun _ => h⟩, pure_true]

theorem sepExists_mono {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x ⊢ Ψ x) :
    (∃ₛ x, Φ x) ⊢ (∃ₛ x, Ψ x) :=
  sepExists_elim fun x => Entails.trans (h x) (sepExists_intro Ψ x)

theorem sepExists_congr {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x = Ψ x) :
    (∃ₛ x, Φ x) = (∃ₛ x, Ψ x) :=
  Entails.antisymm
    (sepExists_mono fun x => Entails.of_eq (h x))
    (sepExists_mono fun x => Entails.of_eq (h x).symm)

theorem sepForall_mono {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x ⊢ Ψ x) :
    (∀ₛ x, Φ x) ⊢ (∀ₛ x, Ψ x) :=
  sepForall_intro fun x => Entails.trans (sepForall_elim Φ x) (h x)

theorem sepImp_refl (P : SepProp) : emp ⊢ (P -∗ P) := by
  apply sepImp_intro
  rw [emp_sepConj]
  exact Entails.rfl

theorem sepImp_trans (P Q R : SepProp) : ((P -∗ Q) ∗ (Q -∗ R)) ⊢ (P -∗ R) := by
  apply sepImp_intro
  rw [sepConj_assoc, sepConj_comm (Q -∗ R) P, ← sepConj_assoc]
  exact Entails.trans
    (sepConj_mono_left (Q -∗ R) (sepImp_mp P Q))
    (sepImp_mp_symm Q R)

theorem bupd_bind {P Q : SepProp} (h : P ⊢ |==> Q) : (|==> P) ⊢ |==> Q := by
  have h1 := bupd_mono h
  rwa [bupd_trans] at h1

theorem bupd_frame_mid {L P Q R : SepProp} (h : P ⊢ |==> Q) :
    (L ∗ P ∗ R) ⊢ |==> (L ∗ Q ∗ R) := by
  have h1 : (P ∗ R) ⊢ |==> (Q ∗ R) :=
    Entails.trans (sepConj_mono_left R h) (bupd_frame_r Q R)
  exact Entails.trans (sepConj_mono_right L h1) (bupd_frame_l L (Q ∗ R))

/-! ## Big Separating Conjunction (`sepBig`) -/

/-- Right-associated separating conjunction over a list of `X86.SepProp` assertions. -/
@[expose] def sepBig : List SepProp → SepProp
  | [] => emp
  | P :: ps => P ∗ sepBig ps

@[simp] theorem sepBig_nil : sepBig [] = emp := rfl
@[simp] theorem sepBig_cons (P : SepProp) (ps : List SepProp) : sepBig (P :: ps) = (P ∗ sepBig ps) := rfl
@[simp] theorem sepBig_singleton (P : SepProp) : sepBig [P] = P := sepConj_emp P

theorem sepBig_append (ps qs : List SepProp) :
    sepBig (ps ++ qs) = (sepBig ps ∗ sepBig qs) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, sepConj_assoc]

theorem sepPersistent_sepBig : (ps : List SepProp) → (∀ p ∈ ps, SepPersistent p) →
    SepPersistent (sepBig ps)
  | [], _ => sepPersistent_emp
  | p :: ps, h =>
    haveI : SepPersistent p := h p (List.Mem.head ps)
    haveI : SepPersistent (sepBig ps) :=
      sepPersistent_sepBig ps fun q hq => h q (List.Mem.tail p hq)
    sepPersistent_sepConj p (sepBig ps)

/-! ## Typed Little-Endian Word Assertions & Byte-Slice Helpers -/

/-- Single byte at `addr`. -/
@[expose] def ptsToU8 (addr : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 8) : SepProp :=
  ptsTo addr q [v]

/-- 16-bit little-endian halfword at `[addr, addr + 2)`. -/
@[expose] def ptsToU16 (addr : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 16) : SepProp :=
  ptsTo addr q (AsmCore.leBytes16 v)

/-- 32-bit little-endian word at `[addr, addr + 4)`. -/
@[expose] def ptsToU32 (addr : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 32) : SepProp :=
  ptsTo addr q (AsmCore.leBytes32 v)

/-- 64-bit little-endian quadword at `[addr, addr + 8)`. -/
@[expose] def ptsToU64 (addr : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 64) : SepProp :=
  ptsTo addr q (AsmCore.leBytes64 v)

/-- 128-bit little-endian double-quadword at `[addr, addr + 16)`. -/
@[expose] def ptsToU128 (addr : BitVec 64) (q : AtomSep.Dfrac) (v : BitVec 128) : SepProp :=
  ptsTo addr q (AsmCore.leBytes128 v)

instance sepPersistent_ptsToU8_discarded (addr : BitVec 64) (v : BitVec 8) :
    SepPersistent (ptsToU8 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr [v]

instance sepPersistent_ptsToU16_discarded (addr : BitVec 64) (v : BitVec 16) :
    SepPersistent (ptsToU16 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (AsmCore.leBytes16 v)

instance sepPersistent_ptsToU32_discarded (addr : BitVec 64) (v : BitVec 32) :
    SepPersistent (ptsToU32 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (AsmCore.leBytes32 v)

instance sepPersistent_ptsToU64_discarded (addr : BitVec 64) (v : BitVec 64) :
    SepPersistent (ptsToU64 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (AsmCore.leBytes64 v)

instance sepPersistent_ptsToU128_discarded (addr : BitVec 64) (v : BitVec 128) :
    SepPersistent (ptsToU128 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (AsmCore.leBytes128 v)

/-- Split a zero-filled `ptsTo` byte array `List.replicate (n + m) 0#8` into two contiguous
    zero-filled slices. -/
theorem ptsTo_zero_replicate_split {addr : BitVec 64} {q : AtomSep.Dfrac} {n m : Nat}
    (hlen : n + m ≤ 2 ^ 64) :
    ptsTo addr q (List.replicate (n + m) 0#8) =
      (ptsTo addr q (List.replicate n 0#8) ∗
        ptsTo (addr + BitVec.ofNat 64 n) q (List.replicate m 0#8)) := by
  have hrep : List.replicate (n + m) (0#8 : BitVec 8) =
      List.replicate n 0#8 ++ List.replicate m 0#8 := by
    induction n with
    | zero => simp
    | succ k _ => simp [Nat.succ_add, List.replicate_succ]
  rw [hrep, ptsTo_append (by simp [hlen]), List.length_replicate]

/-- Extract a persistent `.discarded` subslice `[off, off + len)` from a larger `.discarded`
    `ptsTo` assertion. -/
theorem ptsTo_subslice_discarded {addr : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hoff : off + len ≤ bs.length) :
    ptsTo addr .discarded bs ⊢
      ptsTo (addr + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  refine Entails.trans (extract_pers (ptsTo_length_le addr .discarded bs)) ?_
  refine pure_sepConj_elim_left fun hle => ?_
  rw [ptsTo_split (k := off) (by omega) hle]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  have hdrop_le : (bs.drop off).length ≤ 2 ^ 64 := by simp; omega
  rw [ptsTo_split (k := len) (by simp; omega) hdrop_le]
  exact sepConj_elim_left _ _

/-! ## Cross-Module `SepOpsNames` Persistence Smoke Test -/

private example (A B C : SepProp) (hAB : A ⊢ |==> B) :
    (C ∗ A) ⊢ |==> (B ∗ C) := by
  sep_rw [hAB]
  sep_frame

end X86
