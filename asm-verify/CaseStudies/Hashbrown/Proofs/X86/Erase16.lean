/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Probe16
import CaseStudies.Hashbrown.Proofs.Pure.CliModel

/-!
# Pure 16-Byte SwissTable Erase Preservation & `rmwAtm` / `bsr16` Lemmas (`CaseStudies.Hashbrown.Proofs.X86.Erase16`)

Proves:
1. `wpOps_rmwAtm_u64_erased`: erased `MidProg` stepping rule for 64-bit `Op.rmwAtm` (`.add`/`.sub`).
2. `bvClz16_spec`, `ctz32_or_65536_spec`, `remove_empty_window_spec`: exact semantics of x86-64
   `bsr16 + xor 0xf + ctz32 (eMaskAt | 0x10000)` empty-window check in `hashbrown_remove`.
3. `SwissTableInv16_erase_deleted`, `SwissTableInv16_erase_empty`, and `refinesAssocMap_erase`:
   pure invariant and map-refinement preservation when replacing a full bucket with `.deleted`
   or `.empty`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Shared `MidProg` & Bit-Vector Stepping Helpers -/

theorem wpOps_isaRaw_eval {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rid : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {args : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P : Prop_} {vs : List Val} {out : Val}
    (hTab : A.rawTable rid = some (eff, timing, [retTy]))
    (hArgs : envGetList env args = vs)
    (hRelUniq : ∀ outs, A.rawRel cfg rid vs outs → outs.length = 1 → outs = [out])
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (out :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.isaRaw rid args :: rest) env k) :=
  wpOps_isaRaw_det_erased (A := A) hTab (fun outs hr hl => hRelUniq outs (hArgs ▸ hr) hl) hCont

theorem word64OfBytesLE_leBytes64 (w : BitVec 64) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 w) 0 = w := by
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    AsmCore.leBytes64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals
    rw [decide_eq_true (by omega)]
    simp only [Bool.true_and]
    exact congrArg w.getLsbD (by omega)

theorem val_decodeLE_w64_leBytes64_fst (k' v' : BitVec 64) :
    Val.decodeLE .w64 (((AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v').drop 0).take MemW.w64.bytes) =
      .int .w64 k' := by
  simp only [List.drop_zero, MemW.bytes, Val.decodeLE,
    List.take_left' (show (AsmCore.leBytes64 k').length = 8 by simp [AsmCore.leBytes64]),
    word64OfBytesLE_leBytes64]

theorem val_decodeLE_w64_leBytes64_snd (k' v' : BitVec 64) :
    Val.decodeLE .w64 (((AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v').drop 8).take MemW.w64.bytes) =
      .int .w64 v' := by
  have hkLen : (AsmCore.leBytes64 k').length = 8 := by simp [AsmCore.leBytes64]
  have hvLen : (AsmCore.leBytes64 v').length = 8 := by simp [AsmCore.leBytes64]
  simp only [MemW.bytes, Val.decodeLE, List.drop_append, hkLen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (Nat.le_of_eq hkLen), List.nil_append,
    List.take_of_length_le (Nat.le_of_eq hvLen), word64OfBytesLE_leBytes64]

/-- Erased `MidProg` stepping lemma for 64-bit `Op.rmwAtm` over `ptsTo a .full (leBytes64 oldVal)`. -/
theorem wpOps_rmwAtm_u64_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rop : RmwOp} {ord : AtomOrd} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {F : Prop_} {a oldVal argVal newVal : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 argVal)
    (hNext : evalRmwVal rop .w64 (.int .w64 oldVal) (.int .w64 argVal) = .int .w64 newVal)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full (AsmCore.leBytes64 newVal)) F)
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w64 oldVal :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full (AsmCore.leBytes64 oldVal)) F)
      (wpOps A .erased envCtx cfg ab onExit (.rmwAtm rop .w64 ord addrVar valVar :: rest) env k) := by
  rw [wpOps, wpOp_rmwAtm_erased_eq]
  simp only [hAddr, hVal]
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ (AsmCore.leBytes64 oldVal))
  have hLen : (AsmCore.leBytes64 oldVal).length = MemW.w64.bytes := by
    simp [MemW.bytes, AsmCore.leBytes64]
  have hDec : Val.decodeLE .w64 (AsmCore.leBytes64 oldVal) = .int .w64 oldVal := by
    simp [Val.decodeLE]
  have hEnc : Val.encodeLE .w64 (.int .w64 newVal) = AsmCore.leBytes64 newVal := rfl
  simp only [hDec, hNext, hEnc]
  refine A.logic.pure_sepConj_intro_left hLen ?_
  refine A.logic.sepConj_mono_right _ ?_
  refine A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont

theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  bv_omega

theorem blsr_x86_next_eq {mv : BitVec 64} (hne : mv ≠ 0#64) (hlt16 : mv.toNat < 2 ^ 16) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (bvInsertBits 0 16
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)))
          (BitVec.zeroExtend 64
            (BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) &&&
              BitVec.truncate 16 mv)))) =
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (BitVec.truncate 16 (mv + 0xffffffffffffffff#64) &&& BitVec.truncate 16 mv)) := by
  have h16 : (mv + 0xffffffffffffffff#64).toNat < 2 ^ 16 := by
    have hPos : 0 < mv.toNat := by
      rcases Nat.eq_zero_or_pos mv.toNat with h0 | hp
      · exact False.elim (hne (BitVec.eq_of_toNat_eq (by simpa using h0)))
      · exact hp
    have h64 : (mv + 0xffffffffffffffff#64).toNat = mv.toNat - 1 := by bv_omega
    omega
  have hEq16 : mv + 0xffffffffffffffff#64 = ((mv + 0xffffffffffffffff#64).truncate 16).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have h16_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (Nat.lt_trans h16 h16_64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvInsertBits, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, Nat.sub_zero]
  by_cases hi16 : i < 16
  · have hi32 : i < 32 := by omega
    have hMask : (65535#64).getLsbD i = true := by revert i hi16; decide
    simp [hi16, hi32, hMask]
  · have hHi0 : (mv + 0xffffffffffffffff#64).getLsbD i = false := by
      rw [hEq16]; simp [BitVec.getLsbD_setWidth, hi16]
    by_cases hi32 : i < 32
    · simp [hi16, hi32, hHi0]
    · simp [hi16, hi32]

theorem blsr_x86_cond_iff (mv : BitVec 64) :
    ((BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) &&&
        BitVec.truncate 16 mv) != 0#16) = true ↔
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (BitVec.truncate 16 (mv + 0xffffffffffffffff#64) &&& BitVec.truncate 16 mv)) ≠ 0#64 := by
  have hT : BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) =
      BitVec.truncate 16 (mv + 0xffffffffffffffff#64) := by bv_omega
  rw [hT, bne_iff_ne]
  constructor
  · intro hne h0; apply hne
    have := congrArg (BitVec.truncate 16) h0
    simpa [BitVec.truncate, BitVec.zeroExtend] using this
  · intro hne h0; apply hne
    rw [h0]; rfl

theorem sepExists2_intro_pure {α β : Type} {P R : X86.SepProp} {Q : α → β → Prop}
    (a : α) (b : β) (hQ : Q a b) (hR : P ⊢ R) : P ⊢ ∃ₛ x, ∃ₛ y, ⌜Q x y⌝ ∗ R :=
  X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR)
    (X86.Entails.trans (X86.sepExists_intro (fun y => ⌜Q a y⌝ ∗ R) b)
      (X86.sepExists_intro (fun x => ∃ₛ y, ⌜Q x y⌝ ∗ R) a))

theorem sepExists3_intro_pure {α β γ : Type} {P R : X86.SepProp} {Q : α → β → γ → Prop}
    (a : α) (b : β) (c : γ) (hQ : Q a b c) (hR : P ⊢ R) :
    P ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ⌜Q x y z⌝ ∗ R :=
  X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR)
    (X86.Entails.trans (X86.sepExists_intro (fun z => ⌜Q a b z⌝ ∗ R) c)
      (X86.Entails.trans (X86.sepExists_intro (fun y => ∃ₛ z, ⌜Q a y z⌝ ∗ R) b)
        (X86.sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ⌜Q x y z⌝ ∗ R) a)))

theorem mask16_trunc32_and_self_eq_zero_iff {m : BitVec 64} (hm16 : m.toNat < 2 ^ 16) :
    ((m.truncate 32 &&& m.truncate 32) == 0#32) = true ↔ m = 0#64 := by
  rw [BitVec.and_self, beq_iff_eq]
  constructor
  · intro h0
    apply BitVec.eq_of_toNat_eq
    have h32 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h32
    have h16_32 : 2 ^ 16 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hm16 h16_32)] at h32
    simpa using h32
  · intro h0; subst h0; rfl

theorem mask16_trunc32_ne_zero_iff {m : BitVec 64} (hm16 : m.toNat < 2 ^ 16) :
    ((m.truncate 32 &&& m.truncate 32) != 0#32) = true ↔ m ≠ 0#64 := by
  rw [bne_iff_ne, ne_eq, ← beq_iff_eq]
  constructor
  · intro hne h0; exact hne ((mask16_trunc32_and_self_eq_zero_iff hm16).mpr h0)
  · intro hne h0; exact hne ((mask16_trunc32_and_self_eq_zero_iff hm16).mp h0)

/-! ## 2. `bsr16` + `ctz32 (m | 0x10000)` Empty-Window Bit Spec -/

private theorem bvClz_go_spec {n : Nat} (v : BitVec n) :
    ∀ k ≤ n, (∃ j < k, v.getLsbD j = true) →
      let r := bvClz.go v k
      n - k ≤ r ∧ r < n ∧ v.getLsbD (n - 1 - r) = true := by
  intro k
  induction k with
  | zero => intro _ ⟨j, hj, _⟩; omega
  | succ k' ih =>
    intro hle ⟨j, hj, hvj⟩
    simp only [bvClz.go]
    by_cases hk : v.getLsbD k' = true
    · simp only [hk, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rwa [show n - 1 - (n - 1 - k') = k' by omega]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      have hj' : j < k' := by
        by_cases hjk : j = k'
        · subst hjk; exact False.elim (hk hvj)
        · omega
      obtain ⟨h1, h2, h3⟩ := ih (by omega) ⟨j, hj', hvj⟩
      exact ⟨by omega, h2, h3⟩

theorem bvClz16_spec {x : BitVec 16} (hne : x ≠ 0#16) :
    bvClz x < 16 ∧ x.getLsbD (15 - bvClz x) = true := by
  have hex : ∃ j < 16, x.getLsbD j = true :=
    Classical.byContradiction fun hNo => hne <| by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_zero]
      cases hb : x.getLsbD i
      · rfl
      · exact False.elim (hNo ⟨i, hi, hb⟩)
  obtain ⟨_, hlt, hbit⟩ := bvClz_go_spec x 16 (Nat.le_refl _) hex
  exact ⟨hlt, hbit⟩

private theorem bvCtz_go_spec_or {n : Nat} (v : BitVec n) :
    ∀ i k, i + k = n → (∃ j, i ≤ j ∧ j < n ∧ v.getLsbD j = true) →
      let r := bvCtz.go v i k
      i ≤ r ∧ r < n ∧ v.getLsbD r = true ∧ (∀ j, i ≤ j → j < r → v.getLsbD j = false) := by
  intro i k
  induction k generalizing i with
  | zero => intro hsum ⟨j, hj1, hj2, _⟩; omega
  | succ k' ih =>
    intro hsum ⟨j, hj1, hj2, hvj⟩
    simp only [bvCtz.go]
    by_cases hi : v.getLsbD i = true
    · simp only [hi, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, trivial, fun _ h1 h2 => by omega⟩
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      have hj' : i + 1 ≤ j := by
        by_cases hji : j = i
        · subst hji; exact False.elim (hi hvj)
        · omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) (by omega) ⟨j, hj', hj2, hvj⟩
      refine ⟨by omega, h2, h3, fun t ht1 ht2 => ?_⟩
      by_cases hti : t = i
      · subst hti; cases hb : v.getLsbD t <;> simp_all
      · exact h4 t (by omega) ht2

theorem ctz32_or_65536_spec {m : BitVec 64} (hm16 : m.toNat < 2 ^ 16) :
    let tz := bvCtz (m.truncate 32 ||| 0x10000#32)
    tz ≤ 16 ∧ (tz < 16 → m.getLsbD tz = true) := by
  have _ := hm16
  let v : BitVec 32 := m.truncate 32 ||| 0x10000#32
  have hv16 : v.getLsbD 16 = true := by
    simp [v]
  obtain ⟨_, hlt32, hbit, hbelow⟩ := bvCtz_go_spec_or v 0 32 (by omega) ⟨16, by omega, by omega, hv16⟩
  have hle16 : bvCtz v ≤ 16 := by
    by_cases hgt : 16 < bvCtz v
    · exfalso
      have h16f := hbelow 16 (by omega) hgt
      rw [hv16] at h16f; cases h16f
    · omega
  refine ⟨hle16, fun hlt16 => ?_⟩
  have h16false : (0x10000#32 : BitVec 32).getLsbD (bvCtz.go v 0 32) = false := by
    have : ∀ j < 16, (0x10000#32 : BitVec 32).getLsbD j = false := by decide
    exact this (bvCtz.go v 0 32) hlt16
  change m.getLsbD (bvCtz.go v 0 32) = true
  simp only [v, BitVec.getLsbD_or, h16false, Bool.or_false, BitVec.truncate,
    BitVec.getLsbD_setWidth, hlt32, decide_true, Bool.true_and] at hbit
  exact hbit

/-- Exact arithmetic of Block 7's `bsr16 + xor 0xf + ctz32 (eMaskAt | 0x10000) < 16` check:
    when the 16-bit comparison `0xf < sum16` is FALSE (i.e. `sum16 ≤ 15`), BOTH `eMaskBefore`
    and `eMaskAt` have set bits `15 - lz` and `tz` with `lz + tz < 16`. -/
theorem remove_empty_window_spec {eBefore eAt base : BitVec 64}
    (hBefore16 : eBefore.toNat < 2 ^ 16) (hAt16 : eAt.toNat < 2 ^ 16)
    (hBase16 : base.toNat < 2 ^ 16) :
    let d0 := bvInsertBits 0 16 base 0x1f#64
    let bsrRes :=
      if eBefore.truncate 16 == 0#16 then d0
      else bvInsertBits 0 16 d0 ((15#16 - BitVec.ofNat 16 (bvClz (eBefore.truncate 16))).zeroExtend 64)
    let lz32 : BitVec 32 := bsrRes.truncate 32 ^^^ 0xf#32
    let tz32 : BitVec 32 := BitVec.ofNat 32 (bvCtz (eAt.truncate 32 ||| 0x10000#32))
    let sum16 : BitVec 16 := (tz32 + lz32).truncate 16
    sum16.toNat ≤ 15 →
    ∃ lz tz : Nat,
      lz < 16 ∧ tz < 16 ∧ lz + tz < 16 ∧
      eBefore.getLsbD (15 - lz) = true ∧ eAt.getLsbD tz = true := by
  have _ := hBefore16
  intro d0 bsrRes lz32 tz32 sum16 hSumLe
  have hBaseEq : base = (base.truncate 16).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have h16_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hBase16, Nat.mod_eq_of_lt (Nat.lt_trans hBase16 h16_64)]
  have h65_t : ∀ j < 16, (65535#64 : BitVec 64).getLsbD j = true := by decide
  have h65_f : ∀ j, j < 32 → ¬j < 16 → (65535#64 : BitVec 64).getLsbD j = false := by decide
  have h31_f : ∀ j, j < 64 → ¬j < 16 → (0x1f#64 : BitVec 64).getLsbD j = false := by decide
  have hIns16 : ∀ (x : BitVec 64) (v : BitVec 16), x.toNat < 2 ^ 16 →
      (bvInsertBits 0 16 x (v.zeroExtend 64)).truncate 32 = v.zeroExtend 32 := by
    intro x v hx
    have hxEq : x = (x.truncate 16).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      have h16_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx h16_64)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bvInsertBits, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and, Nat.sub_zero]
    by_cases hi16 : i < 16
    · have hi64 : i < 64 := by omega
      have h65 : (65535#64 : BitVec 64)[i] = true := h65_t i hi16
      simp [hi16, hi64, h65]
    · have hHi0 : x.getLsbD i = false := by rw [hxEq]; simp [BitVec.getLsbD_setWidth, hi16]
      have hv0 : v.getLsbD i = false := BitVec.getLsbD_of_ge v i (by omega)
      simp [hHi0, hv0]
  have hd0_16 : d0.toNat < 2 ^ 16 := by
    have hd0Eq : d0 = 0x1f#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [d0, bvInsertBits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, Nat.sub_zero]
      by_cases hi16 : i < 16
      · simp [hi]
        have h65 : (65535#64 : BitVec 64)[i] = true := h65_t i hi16
        simp [h65]
      · have hHi0 : base.getLsbD i = false := by rw [hBaseEq]; simp [BitVec.getLsbD_setWidth, hi16]
        simp [hHi0, h31_f i hi hi16]
    rw [hd0Eq]; decide
  obtain ⟨htzLe16, htzBit⟩ := ctz32_or_65536_spec hAt16
  by_cases hB0 : eBefore.truncate 16 = 0#16
  · -- Impossible: `lz32 = 0x1f ^ 0xf = 16`, so `sum16 = tz + 16 ∈ [16, 32]`, contradicting `≤ 15`
    exfalso
    have hbsr : bsrRes = d0 := by simp [bsrRes, hB0]
    have hlz : lz32 = 16#32 := by
      dsimp only [lz32]; rw [hbsr]
      have h32 := hIns16 base 0x1f#16 hBase16
      have : d0.truncate 32 = 0x1f#32 := by simpa [d0] using h32
      rw [this]; decide
    have htzNat : tz32.toNat = bvCtz (eAt.truncate 32 ||| 0x10000#32) := by
      dsimp only [tz32]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSumNat : sum16.toNat = (tz32.toNat + 16) % 2 ^ 16 := by
      dsimp only [sum16]; rw [hlz, BitVec.toNat_setWidth, BitVec.toNat_add]
      have : (16#32 : BitVec 32).toNat = 16 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega : tz32.toNat + 16 < 2 ^ 32)]
    omega
  · obtain ⟨hclz16, hclzBit⟩ := bvClz16_spec hB0
    let lz := bvClz (eBefore.truncate 16)
    let tz := bvCtz (eAt.truncate 32 ||| 0x10000#32)
    have hlz32 : lz32 = BitVec.ofNat 32 lz := by
      have hbsr : bsrRes.truncate 32 = (15#16 - BitVec.ofNat 16 lz).zeroExtend 32 := by
        have hbNe : (eBefore.truncate 16 == 0#16) = false := beq_eq_false_iff_ne.mpr hB0
        dsimp only [bsrRes]; rw [hbNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hIns16 d0 (15#16 - BitVec.ofNat 16 lz) hd0_16
      dsimp only [lz32]; rw [hbsr]
      have hXor : ∀ n < 16, ((15#16 - BitVec.ofNat 16 n).zeroExtend 32 ^^^ 0xf#32) = BitVec.ofNat 32 n := by
        decide
      exact hXor lz hclz16
    have hSumEq : sum16.toNat = tz + lz := by
      dsimp only [sum16]; rw [hlz32, BitVec.toNat_setWidth, BitVec.toNat_add]
      have htzN : tz32.toNat = tz := by dsimp only [tz32]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlzN : (BitVec.ofNat 32 lz).toNat = lz := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htzN, hlzN, Nat.mod_eq_of_lt (by omega : tz + lz < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : tz + lz < 2 ^ 16)]
    have htzLt16 : tz < 16 := by omega
    have hBeforeBit : eBefore.getLsbD (15 - lz) = true := by
      simpa [lz, BitVec.truncate, BitVec.getLsbD_setWidth, show 15 - lz < 16 by omega] using hclzBit
    exact ⟨lz, tz, hclz16, htzLt16, by omega, hBeforeBit, htzBit htzLt16⟩

/-! ## 3. Pointer Wrap-Around & Pure `SwissTableInv16` / `RefinesAssocMap` Erase Preservation -/

private theorem cliMapErase_eq_assocErase (k : BitVec 64) : ∀ m : CliMap, cliMapErase k m = assocErase k m
  | [] => rfl
  | (k', v') :: rest => by
    simp only [cliMapErase, assocErase, cliMapErase_eq_assocErase k rest]

theorem prevGroupPos16_eq {kPow idx : Nat} (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hIdx : idx < 2 ^ kPow) :
    ((BitVec.ofNat 64 idx + 0xfffffffffffffff0#64) &&& BitVec.ofNat 64 (2 ^ kPow - 1)) =
      BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kPow) idx) := by
  have hPowPos : 0 < 2 ^ kPow := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hMod : ((BitVec.ofNat 64 idx + 0xfffffffffffffff0#64) &&& BitVec.ofNat 64 (2 ^ kPow - 1)).toNat =
      (BitVec.ofNat 64 idx + 0xfffffffffffffff0#64).toNat % 2 ^ kPow :=
    and_bucketMask16_toNat _ (by omega : kPow ≤ 63)
  apply BitVec.eq_of_toNat_eq
  unfold groupBeforeOffset16
  rw [hMod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hPowPos) (by omega))]
  have hAddNat : (BitVec.ofNat 64 idx + 0xfffffffffffffff0#64).toNat =
      if 16 ≤ idx then idx - 16 else 2 ^ 64 - 16 + idx := by
    have hIdx64 : (BitVec.ofNat 64 idx).toNat = idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    have hF0 : (0xfffffffffffffff0#64 : BitVec 64).toNat + 16 = 2 ^ 64 := by bv_omega
    rw [BitVec.toNat_add, hIdx64]
    by_cases h16 : 16 ≤ idx
    · simp only [h16, ↓reduceIte]
      have hEq : idx + (0xfffffffffffffff0#64 : BitVec 64).toNat = (idx - 16) + 2 ^ 64 := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [h16, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hAddNat]
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show kPow ≤ 64 by omega)
  have hqPos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · simp at hq
    · exact hp
  by_cases hgt16 : 16 < 2 ^ kPow
  · rw [Nat.mod_eq_of_lt hgt16]
    by_cases h16 : 16 ≤ idx
    · simp only [h16, ↓reduceIte]
      have hEq : idx + 2 ^ kPow - 16 = (idx - 16) + 2 ^ kPow := by omega
      rw [hEq, Nat.add_mod_right]
    · simp only [h16, ↓reduceIte]
      have hEq : 2 ^ 64 - 16 + idx = (idx + 2 ^ kPow - 16) + 2 ^ kPow * (q - 1) := by
        have hmul : 2 ^ kPow + 2 ^ kPow * (q - 1) = 2 ^ kPow * q := by
          have h1 : 2 ^ kPow * (1 + (q - 1)) = 2 ^ kPow * q := congrArg (2 ^ kPow * ·) (by omega)
          simpa [Nat.mul_add] using h1
        omega
      rw [hEq, Nat.add_mul_mod_self_left]
  · -- `2^k ∈ {4, 8, 16}`, so `2^k ∣ 16`, `16 % 2^k = 0`, and `idx < 16`
    have hPowLe16 : 2 ^ kPow ≤ 16 := by omega
    have hkLe4 : kPow ≤ 4 := by
      by_cases h : kPow ≤ 4
      · exact h
      · exfalso
        have : 2 ^ 5 ≤ 2 ^ kPow := Nat.pow_le_pow_right (by omega) (by omega)
        have h32 : 2 ^ 5 = 32 := by decide
        omega
    have h16Mod0 : 16 % 2 ^ kPow = 0 := by
      have hDiv16 : 2 ^ kPow ∣ 16 := by
        simpa [show (16 : Nat) = 2 ^ 4 by decide] using Nat.pow_dvd_pow 2 hkLe4
      exact Nat.mod_eq_zero_of_dvd hDiv16
    have hNot16 : ¬(16 ≤ idx) := by omega
    simp only [hNot16, ↓reduceIte, h16Mod0, Nat.sub_zero, Nat.add_mod_right]
    obtain ⟨r, hr⟩ : 2 ^ kPow ∣ 16 := by
      simpa [show (16 : Nat) = 2 ^ 4 by decide] using Nat.pow_dvd_pow 2 hkLe4
    have hqGe : r ≤ q := by
      have : 2 ^ kPow * r ≤ 2 ^ kPow * q := by rw [← hr, ← hq]; omega
      exact Nat.le_of_mul_le_mul_left this hPowPos
    have hEq : 2 ^ 64 - 16 + idx = idx + 2 ^ kPow * (q - r) := by
      have hmul : 2 ^ kPow * r + 2 ^ kPow * (q - r) = 2 ^ kPow * q := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hqGe]
      omega
    rw [hEq, Nat.add_mul_mod_self_left]

private theorem countP_set_replace {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (x : α) (hi : i < xs.length),
      (xs.set i x).countP p + (if p xs[i] then 1 else 0) =
        xs.countP p + (if p x then 1 else 0)
  | [], _, _, hi => by simp at hi
  | a :: rest, 0, x, _ => by
    simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]
    omega
  | a :: rest, i + 1, x, hi => by
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
    have ih := countP_set_replace p rest i x (by simp at hi; omega)
    omega

private theorem filterMap_set_none_sublist {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (i : Nat) (x : α), f x = none →
      List.Sublist ((xs.set i x).filterMap f) (xs.filterMap f)
  | [], _, _, _ => by simp
  | a :: rest, 0, x, hx => by
    simp only [List.set_cons_zero, List.filterMap_cons, hx]
    cases f a with
    | none => exact List.Sublist.refl _
    | some b => exact List.Sublist.cons b (List.Sublist.refl _)
  | a :: rest, i + 1, x, hx => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    have ih := filterMap_set_none_sublist f rest i x hx
    cases f a with
    | none => exact ih
    | some b => exact List.Sublist.cons_cons b ih

theorem unique_full_idx_of_nodup {entries : List Pure.BucketEntry}
    (hNodup : (entries.filterMap Pure.BucketEntry.key?).Nodup)
    {i j : Nat} {k v1 v2 : BitVec 64}
    (hi : entries[i]? = some (.full k v1)) (hj : entries[j]? = some (.full k v2)) :
    i = j := by
  induction entries generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        simp only [List.filterMap_cons, Pure.BucketEntry.key?, List.nodup_cons] at hNodup
        have hMem : k ∈ rest.filterMap Pure.BucketEntry.key? := by
          rw [List.mem_filterMap]
          exact ⟨.full k v2, List.mem_of_getElem? hj, rfl⟩
        exact False.elim (hNodup.1 hMem)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [List.getElem?_cons_succ] at hi
        subst hj
        simp only [List.filterMap_cons, Pure.BucketEntry.key?, List.nodup_cons] at hNodup
        have hMem : k ∈ rest.filterMap Pure.BucketEntry.key? := by
          rw [List.mem_filterMap]
          exact ⟨.full k v1, List.mem_of_getElem? hi, rfl⟩
        exact False.elim (hNodup.1 hMem)
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have hNodup' : (rest.filterMap Pure.BucketEntry.key?).Nodup := by
          simp only [List.filterMap_cons] at hNodup
          cases hka : Pure.BucketEntry.key? a with
          | none => simpa [hka] using hNodup
          | some _ => simp only [hka, List.nodup_cons] at hNodup; exact hNodup.2
        exact congrArg Nat.succ (ih hNodup' hi hj)

theorem SwissTableInv16_erase_deleted {entries : List Pure.BucketEntry}
    {growthLeft items idx : Nat} {key val : BitVec 64}
    (hInv : SwissTableInv16 entries growthLeft items)
    (hIdx : idx < entries.length)
    (hFull : entries[idx] = .full key val) :
    1 ≤ items ∧ SwissTableInv16 (entries.set idx .deleted) growthLeft (items - 1) := by
  rcases hInv with ⟨hNil, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hItems, hCap, hNodup, hProbe⟩
  · subst hNil; simp at hIdx
  have hFullCnt : (entries.set idx .deleted).countP Pure.BucketEntry.isFull + 1 =
      entries.countP Pure.BucketEntry.isFull := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries idx .deleted hIdx
    simp [hFull, Pure.BucketEntry.isFull] at h; omega
  have hDelCnt : (entries.set idx .deleted).countP Pure.BucketEntry.isDeleted =
      entries.countP Pure.BucketEntry.isDeleted + 1 := by
    have h := countP_set_replace Pure.BucketEntry.isDeleted entries idx .deleted hIdx
    simp [hFull, Pure.BucketEntry.isDeleted] at h; omega
  have hItemsPos : 1 ≤ items := by omega
  refine ⟨hItemsPos, Or.inr ⟨kPow, hk2, hk30, by simp [hLenK], by omega, by omega,
    hNodup.sublist (filterMap_set_none_sublist Pure.BucketEntry.key? entries idx .deleted rfl), ?_⟩⟩
  intro j k' v' hGet'
  have hjLt : j < entries.length := by
    by_cases h : j < (entries.set idx .deleted).length
    · simpa using h
    · rw [List.getElem?_eq_none (by omega)] at hGet'; cases hGet'
  have hNeIdx : j ≠ idx := by
    intro heq; subst heq
    rw [List.getElem?_set_self hIdx] at hGet'; cases hGet'
  have hGet : entries[j]? = some (.full k' v') := by
    rwa [List.getElem?_set_ne hNeIdx.symm] at hGet'
  obtain ⟨step, hStepLt, lane, hLane16, hNoPad, hHitIdx, hNoEmpty⟩ := hProbe j k' v' hGet
  refine ⟨step, by simpa using hStepLt, lane, hLane16, by simpa using hNoPad, by simpa using hHitIdx, ?_⟩
  intro s hs l hl
  have hOrig := hNoEmpty s hs l hl
  intro hEmp'
  apply hOrig
  unfold groupLaneByte16 at hEmp' ⊢
  simp only [List.length_set] at hEmp'
  by_cases hPad : entries.length < 16 ∧ entries.length ≤ probeGroupPos16 (fxHash k') entries.length s + l ∧
      probeGroupPos16 (fxHash k') entries.length s + l < 16
  · simp [hPad]
  · simp only [hPad, ↓reduceIte] at hEmp' ⊢
    by_cases hHitI : (probeGroupPos16 (fxHash k') entries.length s + l) % entries.length = idx
    · rw [hHitI, List.getElem?_set_self hIdx] at hEmp'
      simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED, Pure.TAG_EMPTY] at hEmp'
    · rwa [List.getElem?_set_ne (Ne.symm hHitI)] at hEmp'

theorem SwissTableInv16_erase_empty {entries : List Pure.BucketEntry}
    {growthLeft items idx lz tz : Nat} {key val : BitVec 64}
    (hInv : SwissTableInv16 entries growthLeft items)
    (hIdx : idx < entries.length)
    (hFull : entries[idx] = .full key val)
    (hlz : lz < 16) (htz : tz < 16) (hSum : lz + tz < 16)
    (hBeforeEmp : groupLaneByte16 entries (groupBeforeOffset16 entries.length idx) (15 - lz) = Pure.TAG_EMPTY)
    (hAtEmp : groupLaneByte16 entries idx tz = Pure.TAG_EMPTY) :
    1 ≤ items ∧ growthLeft + 1 < 2 ^ 30 ∧
      SwissTableInv16 (entries.set idx .empty) (growthLeft + 1) (items - 1) := by
  rcases hInv with ⟨hNil, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hItems, hCap, hNodup, hProbe⟩
  · subst hNil; simp at hIdx
  have hFullCnt : (entries.set idx .empty).countP Pure.BucketEntry.isFull + 1 =
      entries.countP Pure.BucketEntry.isFull := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries idx .empty hIdx
    simp [hFull, Pure.BucketEntry.isFull] at h; omega
  have hDelCnt : (entries.set idx .empty).countP Pure.BucketEntry.isDeleted =
      entries.countP Pure.BucketEntry.isDeleted := by
    have h := countP_set_replace Pure.BucketEntry.isDeleted entries idx .empty hIdx
    simp [hFull, Pure.BucketEntry.isDeleted] at h; omega
  have hItemsPos : 1 ≤ items := by omega
  have hCapLt : fullCapacity (2 ^ kPow) < 2 ^ kPow := fullCapacity_lt_pow2_16 hk2
  have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hGrowLt : growthLeft + 1 < 2 ^ 30 := by omega
  refine ⟨hItemsPos, hGrowLt, Or.inr ⟨kPow, hk2, hk30, by simp [hLenK], by omega, by omega,
    hNodup.sublist (filterMap_set_none_sublist Pure.BucketEntry.key? entries idx .empty rfl), ?_⟩⟩
  intro j k' v' hGet'
  have hNeIdx : j ≠ idx := by
    intro heq; subst heq
    rw [List.getElem?_set_self hIdx] at hGet'; cases hGet'
  have hGet : entries[j]? = some (.full k' v') := by
    rwa [List.getElem?_set_ne hNeIdx.symm] at hGet'
  obtain ⟨step, hStepLt, lane, hLane16, hNoPad, hHitIdx, hNoEmpty⟩ := hProbe j k' v' hGet
  refine ⟨step, by simpa using hStepLt, lane, hLane16, by simpa using hNoPad, by simpa using hHitIdx, ?_⟩
  intro s hs l hl
  have hOrig := hNoEmpty s hs
  by_cases hSmall : entries.length < 16
  · -- When `buckets < 16`, every group `g < buckets` has a padding `TAG_EMPTY` lane `buckets - g < 16`,
    -- contradicting `hOrig`!
    exfalso
    let g := probeGroupPos16 (fxHash k') entries.length s
    have hPosB : 0 < entries.length := by omega
    have hgLt : g < entries.length := probeGroupPos16_lt (fxHash k') hPosB s
    let lPad := entries.length - g
    have hlPad : lPad < 16 := by omega
    have hPadEmp : groupLaneByte16 entries g lPad = Pure.TAG_EMPTY := by
      unfold groupLaneByte16
      have hCond : entries.length < 16 ∧ entries.length ≤ g + lPad ∧ g + lPad < 16 := by omega
      simp [hCond]
    exact hOrig lPad hlPad hPadEmp
  · -- `16 ≤ entries.length`: no padding lanes anywhere; `hBeforeEmp` and `hAtEmp` bracket `idx` within 16 slots!
    intro hEmp'
    let B := entries.length
    let g := probeGroupPos16 (fxHash k') B s
    have hNoPadAll : ∀ p t, ¬(B < 16 ∧ B ≤ p + t ∧ p + t < 16) := fun _ _ h => hSmall h.1
    have hAtG : (g + l) % B = idx := by
      by_cases heq : (g + l) % B = idx
      · exact heq
      · exfalso
        apply hOrig l hl
        unfold groupLaneByte16 at hEmp' ⊢
        simp only [List.length_set] at hEmp'
        simp only [show ¬(entries.length < 16 ∧ entries.length ≤ probeGroupPos16 (fxHash k') entries.length s + l ∧
            probeGroupPos16 (fxHash k') entries.length s + l < 16) from fun h => hSmall h.1, ↓reduceIte] at hEmp' ⊢
        rwa [List.getElem?_set_ne (Ne.symm heq)] at hEmp'
    -- Either `l ≥ lz + 1` (covers `idx - (lz + 1)`) or `l ≤ lz` (covers `idx + tz`)!
    have hBPos : 0 < B := by omega
    by_cases hGe : lz + 1 ≤ l
    · let l' := l - (lz + 1)
      have hl'16 : l' < 16 := by omega
      apply hOrig l' hl'16
      have hModEq : (g + l') % B = (groupBeforeOffset16 B idx + (15 - lz)) % B := by
        have h16Mod : 16 % B = if B = 16 then 0 else 16 := by
          by_cases h16 : B = 16
          · simp [h16]
          · simp [h16, Nat.mod_eq_of_lt (by omega : 16 < B)]
        have hStep1 : (g + l' + (lz + 1)) % B = idx % B := by
          rw [show g + l' + (lz + 1) = g + l by omega, hAtG, Nat.mod_eq_of_lt hIdx]
        have hStep2 : ((groupBeforeOffset16 B idx + (15 - lz)) % B + (lz + 1)) % B = idx % B := by
          unfold groupBeforeOffset16
          rw [Nat.mod_add_mod, Nat.add_assoc, show (15 - lz) + (lz + 1) = 16 by omega]
          rw [Nat.mod_add_mod, h16Mod]
          by_cases h16 : B = 16
          · simp only [h16, ↓reduceIte, Nat.sub_zero, Nat.add_assoc]
            rw [show 16 + 16 = 16 * 2 by rfl, Nat.add_mul_mod_self_left]
          · simp only [h16, ↓reduceIte]
            rw [show idx + B - 16 + 16 = idx + B by omega, Nat.add_mod_right]
        have hEq1 : ((g + l') % B + (lz + 1)) % B = ((groupBeforeOffset16 B idx + (15 - lz)) % B + (lz + 1)) % B := by
          rw [Nat.mod_add_mod, hStep1, hStep2]
        have hModCancel : ∀ (a b d m : Nat), a < m → b < m → d ≤ m → (a + d) % m = (b + d) % m → a = b := by
          intro a b d m ha hb hd hm
          by_cases h1 : a + d < m <;> by_cases h2 : b + d < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at hm; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt h2] at hm; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
        exact hModCancel _ _ (lz + 1) B (Nat.mod_lt _ hBPos) (Nat.mod_lt _ hBPos) (by omega) hEq1
      unfold groupLaneByte16 at hBeforeEmp ⊢
      simp only [show ¬(entries.length < 16 ∧ entries.length ≤ probeGroupPos16 (fxHash k') entries.length s + l' ∧
          probeGroupPos16 (fxHash k') entries.length s + l' < 16) from fun h => hSmall h.1,
        show ¬(entries.length < 16 ∧ entries.length ≤ groupBeforeOffset16 entries.length idx + (15 - lz) ∧
          groupBeforeOffset16 entries.length idx + (15 - lz) < 16) from fun h => hSmall h.1,
        ↓reduceIte] at hBeforeEmp ⊢
      rwa [show (probeGroupPos16 (fxHash k') entries.length s + l') % entries.length =
          (groupBeforeOffset16 entries.length idx + (15 - lz)) % entries.length from hModEq]
    · let l' := l + tz
      have hl'16 : l' < 16 := by omega
      apply hOrig l' hl'16
      have hModEq : (g + l') % B = (idx + tz) % B := by
        rw [show g + l' = (g + l) + tz by omega, ← Nat.mod_add_mod, hAtG]
      unfold groupLaneByte16 at hAtEmp ⊢
      simp only [show ¬(entries.length < 16 ∧ entries.length ≤ probeGroupPos16 (fxHash k') entries.length s + l' ∧
          probeGroupPos16 (fxHash k') entries.length s + l' < 16) from fun h => hSmall h.1,
        show ¬(entries.length < 16 ∧ entries.length ≤ idx + tz ∧ idx + tz < 16) from fun h => hSmall h.1,
        ↓reduceIte] at hAtEmp ⊢
      rwa [show (probeGroupPos16 (fxHash k') entries.length s + l') % entries.length =
          (idx + tz) % entries.length from hModEq]

theorem refinesAssocMap_erase {entries : List Pure.BucketEntry} {m : CliMap}
    {growthLeft items idx : Nat} {key val : BitVec 64} {repl : Pure.BucketEntry}
    (hInv : SwissTableInv16 entries growthLeft items)
    (hRef : Pure.RefinesAssocMap entries m)
    (hIdx : idx < entries.length)
    (hFull : entries[idx] = .full key val)
    (hRepl : repl = .empty ∨ repl = .deleted) :
    Pure.RefinesAssocMap (entries.set idx repl) (cliMapErase key m) := by
  rw [cliMapErase_eq_assocErase]
  obtain ⟨hNodupM, hLenM, hLk⟩ := hRef
  have hNodupE : (entries.filterMap Pure.BucketEntry.key?).Nodup := by
    rcases hInv with ⟨hNil, _, _⟩ | ⟨_, _, _, _, _, _, hN, _⟩
    · subst hNil; simp at hIdx
    · exact hN
  have hKeySome : assocLookup key m = some val :=
    (hLk key val).mpr ⟨idx, by rw [List.getElem?_eq_getElem hIdx, hFull]⟩
  have hFullCnt : (entries.set idx repl).countP Pure.BucketEntry.isFull + 1 =
      entries.countP Pure.BucketEntry.isFull := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries idx repl hIdx
    rcases hRepl with rfl | rfl <;> (simp [hFull, Pure.BucketEntry.isFull] at h; omega)
  have hLenErase : (assocErase key m).length + 1 = m.length :=
    length_assocErase_of_isSome hNodupM (by simp [hKeySome])
  refine ⟨nodup_keys_assocErase hNodupM, by omega, fun k' v' => ?_⟩
  by_cases hEq : k' = key
  · subst hEq
    rw [assocLookup_assocErase_self]
    constructor
    · intro h; cases h
    · intro ⟨j, hj⟩
      have hNeIdx : j ≠ idx := by
        intro heq; subst heq
        rw [List.getElem?_set_self hIdx] at hj
        rcases hRepl with rfl | rfl <;> cases hj
      rw [List.getElem?_set_ne hNeIdx.symm] at hj
      have hEqIdx := unique_full_idx_of_nodup hNodupE hj (by rw [List.getElem?_eq_getElem hIdx, hFull])
      exact False.elim (hNeIdx hEqIdx)
  · rw [assocLookup_assocErase_ne hEq, hLk k' v']
    constructor
    · intro ⟨j, hj⟩
      have hNeIdx : j ≠ idx := by
        intro heq; subst heq
        rw [List.getElem?_eq_getElem hIdx, hFull] at hj
        cases hj; exact hEq rfl
      exact ⟨j, by rwa [List.getElem?_set_ne hNeIdx.symm]⟩
    · intro ⟨j, hj⟩
      have hNeIdx : j ≠ idx := by
        intro heq; subst heq
        rw [List.getElem?_set_self hIdx] at hj
        rcases hRepl with rfl | rfl <;> cases hj
      exact ⟨j, by rwa [List.getElem?_set_ne hNeIdx.symm] at hj⟩

theorem cliMapErase_of_lookup_none {k : BitVec 64} {m : CliMap}
    (hNone : assocLookup k m = none) : cliMapErase k m = m := by
  rw [cliMapErase_eq_assocErase]
  exact assocErase_of_lookup_none hNone

end CaseStudies.Hashbrown.X86

