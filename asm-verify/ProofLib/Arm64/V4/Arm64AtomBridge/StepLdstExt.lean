/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.Defs
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.StepLdstExt`

Internal step soundness lemmas for `LdstLo12Ext` and standalone SIMD relocation lowering.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

private theorem ldstLo12DecodeTemplate_pairInfo {k : _root_.Arm64.Obj.RelocKind} {w0 : BitVec 32} {lo12 : BitVec 64}
    {tmpl insnReal : Instr}
    (hTmpl : ldstLo12DecodeTemplate k w0 0#64 = some tmpl)
    (hTmplReal : ldstLo12DecodeTemplate k w0 lo12 = some insnReal) :
    let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
    insnReal ≠ .system false 0#16 ∧
      ((∃ w sz signed rt, tmpl = .ldr w sz signed rt (.Offset rn 0#64) ∧
          insnReal = .ldr w sz signed rt (.Offset rn lo12)) ∨
       (∃ sz rt, tmpl = .str sz rt (.Offset rn 0#64) ∧
          insnReal = .str sz rt (.Offset rn lo12)) ∨
       (∃ sz vt, tmpl = .ldrSimd sz vt (.Offset rn 0#64) ∧
          insnReal = .ldrSimd sz vt (.Offset rn lo12)) ∨
       (∃ sz vt, tmpl = .strSimd sz vt (.Offset rn 0#64) ∧
          insnReal = .strSimd sz vt (.Offset rn lo12))) := by
  dsimp only
  cases k <;> simp only [ldstLo12DecodeTemplate] at hTmpl hTmplReal <;> try cases hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0x39400000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x39000000#32
    · simp [h2] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0x39800000#32
    · simp [h3] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0x39c00000#32
    · simp [h4] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0x3d400000#32
    · simp [h5] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
    by_cases h6 : w0 &&& 0xffc00000#32 = 0x3d000000#32
    · simp [h6] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩
    simp [h1, h2, h3, h4, h5, h6] at hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0x79400000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x79000000#32
    · simp [h2] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0x79800000#32
    · simp [h3] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0x79c00000#32
    · simp [h4] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0x7d400000#32
    · simp [h5] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
    by_cases h6 : w0 &&& 0xffc00000#32 = 0x7d000000#32
    · simp [h6] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩
    simp [h1, h2, h3, h4, h5, h6] at hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0xb9400000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0xb9000000#32
    · simp [h2] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0xb9800000#32
    · simp [h3] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0xbd400000#32
    · simp [h4] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
    by_cases h5 : w0 &&& 0xffc00000#32 = 0xbd000000#32
    · simp [h5] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩
    simp [h1, h2, h3, h4, h5] at hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0xf9400000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0xf9000000#32
    · simp [h2] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)⟩
    by_cases h3 : w0 &&& 0xffc00000#32 = 0xfd400000#32
    · simp [h3] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
    by_cases h4 : w0 &&& 0xffc00000#32 = 0xfd000000#32
    · simp [h4] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩
    simp [h1, h2, h3, h4] at hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0x3dc00000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
    by_cases h2 : w0 &&& 0xffc00000#32 = 0x3d800000#32
    · simp [h2] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))⟩
    simp [h1, h2] at hTmpl
  · by_cases h1 : w0 &&& 0xffc00000#32 = 0xf9400000#32
    · simp [h1] at hTmpl hTmplReal; subst hTmpl; subst hTmplReal
      exact ⟨(by intro h; cases h), Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩
    simp [h1] at hTmpl

private theorem arm64OpsEq_refl (xs : List Op) : arm64OpsEq xs xs = true :=
  (arm64OpsEq_iff xs xs).mpr rfl

private theorem val_asInt_w64 (v : BitVec 64) : (Val.int .w64 v).asInt .w64 = v := rfl

private theorem argAt_cons0 (a : Val) (xs : List Val) : argAt (a :: xs) 0 = a := rfl

private theorem wpOp_load_retarget
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {cfg1 cfg2 : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {mw : MemW} {a1 a2 : VarId} {env1 env2 : List Val} {k1 k2 : List Val → SepProp}
    (hAddr : (envGet env1 a1).as64 = (envGet env2 a2).as64)
    (hK : ∀ bs : List (BitVec 8), bs.length = mw.bytes →
      k1 (Val.decodeLE mw bs :: env1) ⊢ k2 (Val.decodeLE mw bs :: env2)) :
    wpOp arm64V4Arch .erased envCtx cfg1 ab onExit (.load mw a1) env1 k1 ⊢
    wpOp arm64V4Arch .erased envCtx cfg2 ab onExit (.load mw a2) env2 k2 := by
  simp only [wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_sepExistsT, v4_sepForallT,
    v4_pure, v4_ptsTo, v4_ptsToUninit, v4_sepOr, v4_sepImp, emp_sepConj, hAddr]
  refine uninitBupd_mono arm64V4Arch.logic (sepOr_elim ?_ ?_)
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    apply sepExists_elim; intro dq; apply sepExists_elim; intro bs
    refine Entails.trans ?_ (sepExists_intro _ dq)
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_elim_left fun hLen => pure_sepConj_intro_left hLen ?_
    exact sepConj_mono Entails.rfl (sepImp_mono Entails.rfl (hK bs hLen))
  · refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine sepConj_mono Entails.rfl ?_
    refine sepForall_intro fun bs => Entails.trans (sepForall_elim _ bs) ?_
    refine sepImp_intro (pure_sepConj_elim_right fun hLen => ?_)
    refine Entails.trans (sepImp_elim_pure hLen) ?_
    exact sepImp_mono Entails.rfl (hK bs hLen)

private def isBitcastRawId (r : RawId) : Bool :=
  decide (0x100 ≤ r ∧ r ≤ 0x107)

private def evalBitcastRaw? (r : RawId) (v : Val) : Option Val :=
  match r, v with
  | 0x100, .int .w8 x => some (.v128 (x.zeroExtend 128))
  | 0x101, .int .w16 x => some (.v128 (x.zeroExtend 128))
  | 0x102, .int .w32 x => some (.v128 (x.zeroExtend 128))
  | 0x103, .int .w64 x => some (.v128 (x.zeroExtend 128))
  | 0x104, .v128 x => some (.int .w8 (x.truncate 8))
  | 0x105, .v128 x => some (.int .w16 (x.truncate 16))
  | 0x106, .v128 x => some (.int .w32 (x.truncate 32))
  | 0x107, .v128 x => some (.int .w64 (x.truncate 64))
  | _, _ => none

private theorem bitcastRaw_spec (r : RawId) (hr : isBitcastRawId r = true) (v : Val) :
    (arm64RawTable r = some (.pureDet, .ditSafe, [match r with
      | 0x100 | 0x101 | 0x102 | 0x103 => .v128
      | 0x104 => .int .w8 | 0x105 => .int .w16 | 0x106 => .int .w32 | _ => .int .w64])) ∧
    (∀ cfg outs, arm64RawRel cfg r [v] outs ↔
      match evalBitcastRaw? r v with | some o => outs = [o] | none => False) := by
  simp only [isBitcastRawId, decide_eq_true_eq] at hr
  have hCases : r = 0x100 ∨ r = 0x101 ∨ r = 0x102 ∨ r = 0x103 ∨
      r = 0x104 ∨ r = 0x105 ∨ r = 0x106 ∨ r = 0x107 := by
    have hNat : ∀ n : Nat, 256 ≤ n ∧ n ≤ 263 →
        n = 256 ∨ n = 257 ∨ n = 258 ∨ n = 259 ∨ n = 260 ∨ n = 261 ∨ n = 262 ∨ n = 263 := by
      intro n h; omega
    exact hNat r hr
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_scalarToV128_iff .w8 [v] outs
    cases v with
    | int w x =>
        cases w with
        | w8 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; constructor
            · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
            · intro hEq; exact ⟨x, rfl, hEq⟩
        | w16 | w32 | w64 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
    | v128 _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_scalarToV128_iff .w16 [v] outs
    cases v with
    | int w x =>
        cases w with
        | w16 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; constructor
            · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
            · intro hEq; exact ⟨x, rfl, hEq⟩
        | w8 | w32 | w64 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
    | v128 _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_scalarToV128_iff .w32 [v] outs
    cases v with
    | int w x =>
        cases w with
        | w32 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; constructor
            · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
            · intro hEq; exact ⟨x, rfl, hEq⟩
        | w8 | w16 | w64 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
    | v128 _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_scalarToV128_iff .w64 [v] outs
    cases v with
    | int w x =>
        cases w with
        | w64 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; constructor
            · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
            · intro hEq; exact ⟨x, rfl, hEq⟩
        | w8 | w16 | w32 =>
            simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
            rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
    | v128 _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_v128ToScalar_iff .w8 [v] outs
    cases v with
    | v128 x =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; constructor
        · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
        · intro hEq; exact ⟨x, rfl, hEq⟩
    | int _ _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_v128ToScalar_iff .w16 [v] outs
    cases v with
    | v128 x =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; constructor
        · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
        · intro hEq; exact ⟨x, rfl, hEq⟩
    | int _ _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_v128ToScalar_iff .w32 [v] outs
    cases v with
    | v128 x =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; constructor
        · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
        · intro hEq; exact ⟨x, rfl, hEq⟩
    | int _ _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩
  · refine ⟨rfl, fun cfg outs => ?_⟩
    rw [arm64RawRel_of_ge_0x100 cfg (by decide)]
    have hIff := arm64RawSimdRel_v128ToScalar_iff .w64 [v] outs
    cases v with
    | v128 x =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; constructor
        · rintro ⟨x', hx, hEq⟩; injection hx with hx'; cases hx'; exact hEq
        · intro hEq; exact ⟨x, rfl, hEq⟩
    | int _ _ | bool _ =>
        simp only [evalBitcastRaw?, SimdRawKey.toRawId] at hIff ⊢
        rw [hIff]; exact ⟨fun ⟨_, hx, _⟩ => (by cases hx), False.elim⟩

private theorem checkAddrOps_offset_gpr {st : Arm64StepState} {rn : Reg} {rnLoc : Arm64Loc}
    {rnVar : VarId} (imm : BitVec 64) (mw : MemW) (rOps : List Op)
    (hGpr : arm64GprLoc? rn = some rnLoc)
    (hLu : arm64Lookup st.locMap rnLoc = some rnVar) :
    let addrOps : List Op := if imm == 0#64 then [] else [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [rnVar + 1, 0]]
    let pushed : Nat := if imm == 0#64 then 0 else 2
    let eaVar : VarId := if imm == 0#64 then rnVar else 0
    checkAddrOps st (.Offset rn imm) mw (addrOps ++ rOps) =
      some { pushed := pushed, eaVar := eaVar, wbVar? := none, restOps := rOps } := by
  have hGprCases : ∃ idx : BitVec 5, ∃ hlt : idx.toNat < 31, rn = .gpr idx ∧ rnLoc = .x ⟨idx.toNat, hlt⟩ := by
    cases rn with
    | sp | xzr => simp [arm64GprLoc?] at hGpr
    | gpr idx =>
        simp only [arm64GprLoc?] at hGpr; split at hGpr
        · rename_i hlt; cases hGpr; exact ⟨idx, hlt, rfl, rfl⟩
        · cases hGpr
  rcases hGprCases with ⟨idx, hlt, rfl, rfl⟩
  have hLuReg : lookupRegOps st.locMap (.gpr idx) = some ([], 0, rnVar) := by
    have h1 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (.x ⟨idx.toNat, hlt⟩) = some rnVar := hLu
    simp only [lookupRegOps, arm64RegOrSpLoc?, hlt, ↓reduceDIte, h1]
  simp only [checkAddrOps, hLuReg, baseSpOps, List.nil_append]
  cases hZ : (imm == 0#64) with
  | true => simp [ProofLib.Arm64.V4.matchOpsPrefix, stripPrefixOps?]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        ProofLib.Arm64.V4.matchOpsPrefix, stripPrefixOps?,
        (arm64OpEq_iff _ _).mpr rfl]

private theorem checkGprWriteUpdate_shift_eq {cc : CallConv Arm64Loc} {st : Arm64StepState}
    {rt : Reg} {sh1 sh2 : Nat} {lm1 : LocMap Arm64Loc}
    (h : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap sh1) 0 = some lm1) :
    ∃ lm2, checkGprWriteUpdate cc st rt (LocMap.shift st.locMap sh2) 0 = some lm2 ∧
      (∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm1 l =
        match arm64GprLoc? rt with
        | some rtLoc => if l = rtLoc then some 0 else (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh1)
        | none => (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh1)) ∧
      (∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm2 l =
        match arm64GprLoc? rt with
        | some rtLoc => if l = rtLoc then some 0 else (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh2)
        | none => (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh2)) := by
  unfold checkGprWriteUpdate at h ⊢
  cases hRt : rt with
  | sp => rw [hRt] at h; simp at h
  | xzr =>
      rw [hRt] at h; simp only [Option.some.injEq] at h; subst h
      refine ⟨LocMap.shift st.locMap sh2, rfl, fun l => ?_, fun l => ?_⟩ <;>
        simp [arm64GprLoc?, @LocMap.lookup_shift Arm64Loc arm64LocDecEq]
  | gpr idx =>
      rw [hRt] at h; dsimp only at h
      cases hG : arm64GprLoc? (.gpr idx) with
      | none =>
          rw [hG] at h; simp only [Option.some.injEq] at h; subst h
          refine ⟨LocMap.shift st.locMap sh2, by simp [hG], fun l => ?_, fun l => ?_⟩ <;>
            simp [@LocMap.lookup_shift Arm64Loc arm64LocDecEq]
      | some rtLoc =>
          rw [hG] at h; dsimp only at h
          cases hCl : canClobberLoc cc st rtLoc with
          | false => rw [hCl] at h; simp at h
          | true =>
              rw [hCl] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
              refine ⟨@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap sh2) rtLoc 0, by simp [hG, hCl],
                fun l => ?_, fun l => ?_⟩
              · by_cases heq : l = rtLoc
                · subst heq; simp [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq]
                · simp [heq, @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ heq,
                    @LocMap.lookup_shift Arm64Loc arm64LocDecEq]
              · by_cases heq : l = rtLoc
                · subst heq; simp [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq]
                · simp [heq, @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ heq,
                    @LocMap.lookup_shift Arm64Loc arm64LocDecEq]

private theorem checkVRegWriteUpdate_shift_eq {cc : CallConv Arm64Loc} {st : Arm64StepState}
    {vt : VReg} {sh1 sh2 : Nat} {lm1 : LocMap Arm64Loc}
    (h : checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap sh1) 0 = some lm1) :
    ∃ lm2, checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap sh2) 0 = some lm2 ∧
      (∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm1 l =
        if l = Arm64Loc.ofVReg vt then some 0 else (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh1)) ∧
      (∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm2 l =
        if l = Arm64Loc.ofVReg vt then some 0 else (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).map (· + sh2)) := by
  unfold checkVRegWriteUpdate at h ⊢
  dsimp only at h ⊢
  cases hCl : canClobberLoc cc st (Arm64Loc.ofVReg vt) with
  | false => rw [hCl] at h; simp at h
  | true =>
      rw [hCl] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap sh2) (Arm64Loc.ofVReg vt) 0,
        by simp [], fun l => ?_, fun l => ?_⟩
      · by_cases heq : l = Arm64Loc.ofVReg vt
        · subst heq; simp [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq]
        · simp [heq, @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ heq,
            @LocMap.lookup_shift Arm64Loc arm64LocDecEq]
      · by_cases heq : l = Arm64Loc.ofVReg vt
        · subst heq; simp [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq]
        · simp [heq, @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ heq,
            @LocMap.lookup_shift Arm64Loc arm64LocDecEq]

private theorem envGet_append_drop {xs env : List Val} {v : Nat} :
    envGet (xs ++ env) (v + xs.length) = envGet env v := by
  simp only [envGet, List.getD]
  have h1 : v + xs.length = xs.length + v := Nat.add_comm _ _
  rw [h1, List.getElem?_append_right (Nat.le_add_right _ _)]
  have h2 : xs.length + v - xs.length = v := by omega
  rw [h2]

private theorem l1Ctx_dup_mode_erased_false {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ arm64ModeCtx .erased) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have h1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ arm64ModeCtx .erased := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_left _ _) effErased_to_channels))
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)

private theorem checkArm64Insn_stepFalse_withMem
    {tp pc : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {insn : Instr} {st stInsn : Arm64StepState}
    {opsInsn : List Op} {envCtx : Arm64EnvCtx} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {P_mem : SepProp} {Q_mem : List Val → SepProp} {F : SepProp}
    {cont : BitVec 64 → SepProp}
    (hNoTp : insnUsesTpidr insn = false)
    (hInsn : checkArm64Insn .erased cc pc insn st opsInsn = some stInsn)
    (hMemWp : ∀ cfg : Arm64CallCfg,
      P_mem ⊢ wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) opsInsn env Q_mem)
    (hCont : ∀ (s' : _root_.Arm64.State) (envInsn : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset stInsn.spOffset)
          stInsn.locMap stInsn.savedMap stInsn.retState envInsn tr' s' ∗
        Q_mem envInsn ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      P_mem ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hCtxDup : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ arm64ModeCtx .erased) :=
    Entails.trans (Entails.of_eq (pers_dup _))
      (sepConj_mono_right _ (l1Ctx_dup_mode_erased_false (ctx := ctx)))
  have hSim := checkArm64Insn_soundOpt false .erased (effErased ∗ ctx) cc pc insn st stInsn opsInsn
    hInsn (fun _ => hNoTp) (fun h => by rw [hcpu] at h; cases h) envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s Q_mem
  have hInner :
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗ P_mem) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        ∃ₛ s' : _root_.Arm64.State, ∃ₛ envInsn : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset stInsn.spOffset)
            stInsn.locMap stInsn.savedMap stInsn.retState envInsn tr' s' ∗ Q_mem envInsn) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (hMemWp { tlsBase := tp }))))) hSim
  let FrameOuter := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ F
  refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
  refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗ P_mem) ∗ FrameOuter)
    (by dsimp only [FrameOuter]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left FrameOuter hInner) ?_
  refine Entails.trans (wpAtEff_frame FrameOuter) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
  simp only [sepExists_sepConj_left]
  apply sepExists_elim; intro s'; apply sepExists_elim; intro envInsn; apply sepExists_elim; intro tr'
  exact Entails.trans (by dsimp only [FrameOuter]; sep_perm) (hCont s' envInsn tr')

public section

theorem checkArm64AtomLdstLo12Ext_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomLdstLo12Ext atom cc hints off st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  cases remOps with
  | nil => simp [checkArm64AtomLdstLo12Ext] at hChk
  | cons op0 rest0 =>
    cases op0 with
    | pure pop args =>
      cases pop with
      | symAddr sym symAddend =>
        cases args with
        | cons _ _ => simp [checkArm64AtomLdstLo12Ext] at hChk
        | nil =>
          simp only [checkArm64AtomLdstLo12Ext] at hChk
          cases hRel : relocSiteAt atom.relocs off with
          | none => simp only [hRel] at hChk; cases hChk
          | some r =>
            simp only [hRel] at hChk
            split at hChk
            · rename_i hCond1
              simp only [Bool.and_eq_true] at hCond1
              rcases hCond1 with ⟨hKindOk, hStand⟩
              generalize hMatchedDef :
                  (if r.kind == .ld64GotLo12Nc then
                     hints.gotPairs.any fun g =>
                       (g.sym == sym) && (g.symAddend == symAddend) &&
                       (g.target == r.target) && (g.addend == r.addend)
                   else
                     matchAtomDataOrSymRef hints sym symAddend r.target r.addend) = matched at hChk
              cases hMatched : matched with
              | false => simp only [hMatched, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
              | true =>
                simp only [hMatched, ↓reduceIte] at hChk
                rw [hMatched] at hMatchedDef
                let w0 := word32OfBytesLE atom.bytes off
                cases hTmpl : ldstLo12DecodeTemplate r.kind w0 0#64 with
                | none => simp only [w0, hTmpl] at hChk; cases hChk
                | some tmpl =>
                  simp only [w0, hTmpl] at hChk
                  let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
                  cases hRnGpr : arm64GprLoc? rn with
                  | none => simp only [rn, w0, hRnGpr] at hChk; cases hChk
                  | some rnLoc =>
                    simp only [rn, w0, hRnGpr] at hChk
                    cases hLu : arm64Lookup st.locMap rnLoc with
                    | none => simp only [hLu] at hChk; cases hChk
                    | some rnVar =>
                      simp only [hLu] at hChk
                      cases hTail : ldstLo12TailCheck cc st tmpl with
                      | none => simp only [hTail] at hChk; cases hChk
                      | some pTail =>
                        rcases pTail with ⟨tailOps, stT⟩
                        simp only [hTail, Option.map_eq_some_iff, Prod.mk.injEq] at hChk
                        rcases hChk with ⟨opsR, hPref, hSt'Eq, hRestEq⟩
                        subst hSt'Eq; subst hRestEq
                        have hRestEq2 := atomMatchOpsPrefix_sound hPref
                        subst hRestEq2
                        let target : BitVec 64 :=
                          if r.kind == .ld64GotLo12Nc then pl.gotSlot r.target
                          else pl.resolveTarget r.target r.addend
                        have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend = target := by
                          dsimp only [target]
                          cases hGotK : (r.kind == .ld64GotLo12Nc) with
                          | true =>
                              simp only [hGotK, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatchedDef ⊢
                              rcases hMatchedDef with ⟨g, hgMem, ⟨⟨⟨hs, hsa⟩, ht⟩, _⟩⟩
                              rw [← hs, ← hsa, ← ht]; exact (hGotPairs g hgMem).1
                          | false =>
                              simp only [hGotK, Bool.false_eq_true, ↓reduceIte] at hMatchedDef ⊢
                              exact matchAtomDataOrSymRef_sound hDataRefs hSyms hMatchedDef
                        have hCodeFromL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                            (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ CodeAtomLoaded atom pl) := by
                          haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                            l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
                          have hC : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ CodeAtomLoaded atom pl := by
                            simp only [l1Ctx, v4_sepConj, v4_pers]
                            exact Entails.trans (sepConj_elim_left _ _)
                              (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) hCode))
                          exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hC)
                        refine Entails.trans (sepConj_mono_left _ hCodeFromL1) ?_
                        refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
                        rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
                        have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
                        rcases ldstLo12DecodeTemplate_sound hSingleComp hTmpl with ⟨insnReal, hTmplReal, hDecReal⟩
                        let lo12 : BitVec 64 := target &&& 0xfff#64
                        have ⟨hNeSys, hPairForm⟩ := ldstLo12DecodeTemplate_pairInfo hTmpl hTmplReal
                        have hDecoded : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc insnReal := by
                          unfold arm64DecodedAt
                          refine Entails.trans ?_ (sepExists_intro _ wElf)
                          exact pure_sepConj_intro_left ⟨hPcAl, hDecReal, fun h => False.elim (hNeSys h)⟩ Entails.rfl
                        have hPeek := l1StepRelFalse_peek_gpr tp cc fs st env tr s rn rnLoc rnVar hRnGpr hLu
                        refine Entails.trans (Q := codeAt pc (leBytes32 wElf) ∗
                            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                              st.locMap st.savedMap st.retState env tr s ∗ _)
                          (by sep_perm) ?_
                        refine Entails.trans (sepConj_mono hDecoded (sepConj_mono_right _ (sepConj_mono_left _ hPeek))) ?_
                        refine Entails.trans (Q := ⌜(MachineRegs.ofState s).readReg64 rn = (envGet env rnVar).as64⌝ ∗ _)
                          (by sep_perm) (pure_sepConj_elim_left fun hRnEq => ?_)
                        let rnVal := (MachineRegs.ofState s).readReg64 rn
                        let ea := rnVal + lo12
                        let env4 := Val.int .w64 ea :: Val.int .w64 lo12 :: Val.int .w64 0xfff#64 :: Val.int .w64 target :: env
                        have hPref4 :
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              (.pure (.symAddr sym symAddend) [] ::
                                .pure (.const .w64 0xfff#64) [] :: .pure (.bin .and .w64) [1, 0] ::
                                .pure (.bin .add .w64) [rnVar + 3, 0] :: (tailOps ++ opsR)) env k =
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              tailOps env4 (fun env' =>
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  opsR env' k) := by
                          have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                          simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, BinOp.isDiv, Bool.false_eq_true,
                            ↓reduceIte, envGetList, argAt, List.map, envGet_cons_zero, envGet_cons_succ,
                            val_asInt_w64, hSymArch, hAddrEq]
                          have hEqEnv :
                              (Val.int .w64 (Val.asInt .w64 (envGet env rnVar) + (target &&& 0xfff#64)) ::
                                Val.int .w64 (target &&& 0xfff#64) ::
                                Val.int .w64 0xfff#64 :: Val.int .w64 target :: env) = env4 := by
                            dsimp only [env4, ea, lo12]; rw [val_asInt_w64_eq_as64, ← hRnEq]
                          rw [hEqEnv]
                          exact wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                            (fun out _ => onExit out) tailOps opsR env4 k
                        let addrOps : List Op :=
                          if lo12 == 0#64 then []
                          else [.pure (.const .w64 lo12) [], .pure (.bin .add .w64) [rnVar + 1, 0]]
                        let addrPushed : Nat := if lo12 == 0#64 then 0 else 2
                        let eaVar : VarId := if lo12 == 0#64 then rnVar else 0
                        let envAddr : List Val :=
                          if lo12 == 0#64 then env else Val.int .w64 ea :: Val.int .w64 lo12 :: env
                        have hEnvAddrLen : envAddr = (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env := by
                          dsimp only [envAddr]; cases (lo12 == 0#64) <;> rfl
                        have hAddrPrefLen : (if lo12 == 0#64 then ([] : List Val) else [Val.int .w64 ea, Val.int .w64 lo12]).length = addrPushed := by
                          dsimp only [addrPushed]; cases (lo12 == 0#64) <;> rfl
                        have hEaAddr : (envGet envAddr eaVar).as64 = ea := by
                          cases hZ : (lo12 == 0#64) with
                          | true =>
                              have hLo0 : lo12 = 0#64 := eq_of_beq hZ
                              simp only [envAddr, eaVar, ea, hLo0, BitVec.add_zero]
                              exact hRnEq.symm
                          | false =>
                              simp only [envAddr, eaVar, hZ, Bool.false_eq_true, ↓reduceIte, envGet,
                                List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
                        have hWpAddrOps : ∀ (cfg : Arm64CallCfg) (rOps : List Op) (k' : List Val → SepProp),
                            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                              (addrOps ++ rOps) env k' =
                            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                              rOps envAddr k' := by
                          intro cfg rOps k'
                          cases hZ : (lo12 == 0#64) with
                          | true => simp [addrOps, envAddr, hZ]
                          | false =>
                              simp only [addrOps, envAddr, hZ, Bool.false_eq_true, reduceIte,
                                List.cons_append, List.nil_append, wpOps, wpOp, evalCorePureOp, evalBinOp,
                                BinOp.isDiv, envGetList, List.map, argAt_cons0, envGet_cons_succ, val_asInt_w64]
                              have hEaEq : Val.asInt .w64 (envGet env rnVar) + lo12 = ea := by
                                dsimp only [ea, rnVal]; rw [val_asInt_w64_eq_as64, hRnEq]
                              rw [hEaEq]
                        simp only [List.cons_append, List.nil_append]
                        rw [hPref4]
                        rcases hPairForm with
                          ⟨w, sz, signed, rt, rfl, rfl⟩ |
                          ⟨sz, rt, rfl, rfl⟩ |
                          ⟨sz, vt, rfl, rfl⟩ |
                          ⟨sz, vt, rfl, rfl⟩
                        · -- Case 1: GPR `LDR`
                          simp only [ldstLo12TailCheck, Option.map_eq_some_iff, Prod.mk.injEq] at hTail
                          rcases hTail with ⟨lmT, hGprW, hTailOpsEq, hStTEq⟩
                          subst hTailOpsEq; subst hStTEq
                          let extOps := loadExtOps w sz signed
                          let mw := arm64MemWidthToMemW sz
                          rcases checkGprWriteUpdate_shift_eq (sh2 := addrPushed + 1 + extOps.length) hGprW with
                            ⟨lmInsn, hGprWInsn, hLuT, hLuInsn⟩
                          let opsInsn := addrOps ++ ([.load mw eaVar] ++ extOps)
                          let stInsn : Arm64StepState := { st with locMap := lmInsn }
                          have hInsnChk : checkArm64Insn .erased cc pc (.ldr w sz signed rt (.Offset rn lo12)) st opsInsn =
                              some stInsn := by
                            have hAlu : checkArm64AluInsn .erased cc (.ldr w sz signed rt (.Offset rn lo12)) st opsInsn = none := by
                              unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                            have hAO := checkAddrOps_offset_gpr lo12 mw ([.load mw eaVar] ++ extOps) hRnGpr hLu
                            dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, extOps, stInsn] at hAlu hAO hGprWInsn ⊢
                            simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                              checkArm64MemInsn, checkLdrInsn, hAO]
                            simp only [arm64OpsEq_refl, ↓reduceIte, Option.map_none, checkAddrWbUpdate, hGprWInsn]
                          have hHeadAux : ∀ (opsE : List Op) (v0 : Val) (e1 e2 : List Val),
                              opsE.all (fun
                                | .pure (.trunc _ _) [0] | .pure (.zext _ _) [0] | .pure (.sext _ _) [0] => true
                                | _ => false) = true →
                              ∃ res : List Val, res.length = opsE.length ∧
                                (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                  opsE (v0 :: e1) k0 = k0 (res ++ v0 :: e1)) ∧
                                (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                  opsE (v0 :: e2) k0 = k0 (res ++ v0 :: e2)) := by
                            intro opsE
                            induction opsE with
                            | nil => intro _ _ _ _; exact ⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl⟩
                            | cons op os ih =>
                                intro v0 e1 e2 hAll
                                cases op with
                                | pure pop args =>
                                    cases args with
                                    | nil => simp at hAll
                                    | cons a rest =>
                                        cases a with
                                        | succ _ => simp at hAll
                                        | zero =>
                                            cases rest with
                                            | cons _ _ => simp at hAll
                                            | nil =>
                                                have hUnary : ∀ (p : CorePureOp),
                                                    (∀ cfg (e : List Val) k0,
                                                      wpOp arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                                        (.pure p [0]) (v0 :: e) k0 =
                                                      k0 (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p [v0] :: v0 :: e)) →
                                                    os.all (fun o => match o with
                                                      | .pure (.trunc _ _) [0] | .pure (.zext _ _) [0] | .pure (.sext _ _) [0] => true
                                                      | _ => false) = true →
                                                    ∃ res : List Val, res.length = (Op.pure p [0] :: os).length ∧
                                                      (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                                        (.pure p [0] :: os) (v0 :: e1) k0 = k0 (res ++ v0 :: e1)) ∧
                                                      (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                                        (.pure p [0] :: os) (v0 :: e2) k0 = k0 (res ++ v0 :: e2)) := by
                                                  intro p hStepOp hOsAll
                                                  let v' := evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p [v0]
                                                  have hStepE : ∀ cfg (e : List Val) k0,
                                                      wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                                        (.pure p [0] :: os) (v0 :: e) k0 =
                                                      wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                                        os (v' :: v0 :: e) k0 := fun cfg e k0 => hStepOp cfg e _
                                                  obtain ⟨res', hLen', h1', h2'⟩ := ih v' (v0 :: e1) (v0 :: e2) hOsAll
                                                  refine ⟨res' ++ [v'], by simp [hLen'], fun cfg k0 => ?_, fun cfg k0 => ?_⟩
                                                  · rw [hStepE, h1']; simp [List.append_assoc]
                                                  · rw [hStepE, h2']; simp [List.append_assoc]
                                                cases pop with
                                                | trunc w1 w2 =>
                                                    simp only [List.all_cons, Bool.and_eq_true] at hAll
                                                    exact hUnary (.trunc w1 w2) (fun _ _ _ => rfl) hAll.2
                                                | zext w1 w2 =>
                                                    simp only [List.all_cons, Bool.and_eq_true] at hAll
                                                    exact hUnary (.zext w1 w2) (fun _ _ _ => rfl) hAll.2
                                                | sext w1 w2 =>
                                                    simp only [List.all_cons, Bool.and_eq_true] at hAll
                                                    exact hUnary (.sext w1 w2) (fun _ _ _ => rfl) hAll.2
                                                | _ => simp at hAll
                                | _ => simp at hAll
                          have hExtOk : extOps.all (fun
                              | .pure (.trunc _ _) [0] | .pure (.zext _ _) [0] | .pure (.sext _ _) [0] => true
                              | _ => false) = true := by
                            dsimp only [extOps]; cases w <;> cases sz <;> cases signed <;> rfl
                          have hHeadEq : ∀ (v0 : Val) (e1 e2 : List Val),
                              ∃ res : List Val, res.length = extOps.length ∧
                                (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                  extOps (v0 :: e1) k0 = k0 (res ++ v0 :: e1)) ∧
                                (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                  extOps (v0 :: e2) k0 = k0 (res ++ v0 :: e2)) :=
                            fun v0 e1 e2 => hHeadAux extOps v0 e1 e2 hExtOk
                          refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                              arm64DecodedAt pc (.ldr w sz signed rt (.Offset rn lo12)) ∗
                              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                st.locMap st.savedMap st.retState env tr s ∗
                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                (.load mw 0 :: extOps) env4 (fun env' =>
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    opsR env' k) ∗
                              emp) (by sep_perm) ?_
                          refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                            (P_mem := wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              (.load mw 0 :: extOps) env4 (fun env' =>
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  opsR env' k))
                            (Q_mem := fun e => ∃ₛ bs : List (BitVec 8), ∃ₛ extRes : List Val,
                              ⌜extRes.length = extOps.length ∧ e = extRes ++ Val.decodeLE mw bs :: envAddr⌝ ∗
                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                opsR (extRes ++ Val.decodeLE mw bs :: env4) k)
                            (F := emp)
                            (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                          · rw [hWpAddrOps cfg _ _]
                            simp only [List.cons_append, List.nil_append, wpOps]
                            refine wpOp_load_retarget (by rw [hEaAddr]; rfl) fun bs _ => ?_
                            rcases hHeadEq (Val.decodeLE mw bs) env4 envAddr with ⟨extRes, hExtResLen, hWpExt4, hWpExtA⟩
                            rw [hWpExt4 { tlsBase := tp } _, hWpExtA cfg _]
                            refine Entails.trans ?_ (sepExists_intro _ bs)
                            refine Entails.trans ?_ (sepExists_intro _ extRes)
                            exact pure_sepConj_intro_left ⟨hExtResLen, rfl⟩ Entails.rfl
                          · refine Entails.trans (Q := (∃ₛ bs : List (BitVec 8), ∃ₛ extRes : List Val,
                                ⌜extRes.length = extOps.length ∧ envInsn = extRes ++ Val.decodeLE mw bs :: envAddr⌝ ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  opsR (extRes ++ Val.decodeLE mw bs :: env4) k) ∗
                                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                    lmInsn st.savedMap st.retState envInsn tr' s'))
                              (by sep_perm) ?_
                            rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
                            rw [sepExists_sepConj_left]; apply sepExists_elim; intro extRes
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨hExtResLen, hEqE⟩ => ?_
                            subst hEqE
                            let envOut := extRes ++ Val.decodeLE mw bs :: env4
                            let envInsnExp := extRes ++ Val.decodeLE mw bs :: envAddr
                            refine Entails.trans ?_ (hCont s' envOut tr')
                            refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  lmInsn st.savedMap st.retState envInsnExp tr' s' ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  opsR envOut k) (by sep_perm) ?_
                            refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                            have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                lmInsn envInsnExp s' →
                                @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmT envOut s' := by
                              intro hM l v hL
                              rw [hLuT l] at hL; have hMI := hLuInsn l
                              cases hRtG : arm64GprLoc? rt with
                              | none =>
                                  rw [hRtG] at hL hMI
                                  cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                  | none => simp [hOrig] at hL
                                  | some v0 =>
                                      simp only [hOrig, Option.map_some, Option.some.injEq] at hL hMI; subst hL
                                      have h1 := hM l (v0 + (addrPushed + 1 + extOps.length)) hMI
                                      have hE1 : envGet envInsnExp (v0 + (addrPushed + 1 + extOps.length)) = envGet env v0 := by
                                        dsimp only [envInsnExp]; rw [hEnvAddrLen]
                                        have hA : extRes ++ Val.decodeLE mw bs :: ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                            (extRes ++ Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                          simp [List.append_assoc]
                                        rw [hA]
                                        have hLenA : (extRes ++ Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length =
                                            addrPushed + 1 + extOps.length := by
                                          simp only [List.length_append, List.length_cons, hExtResLen, hAddrPrefLen]; omega
                                        rw [← hLenA]; exact envGet_append_drop
                                      have hE2 : envGet envOut (v0 + (4 + 1 + extOps.length)) = envGet env v0 := by
                                        dsimp only [envOut, env4]
                                        have hA : extRes ++ Val.decodeLE mw bs :: Val.int .w64 ea :: Val.int .w64 lo12 ::
                                            Val.int .w64 0xfff#64 :: Val.int .w64 target :: env =
                                            (extRes ++ [Val.decodeLE mw bs, Val.int .w64 ea, Val.int .w64 lo12,
                                              Val.int .w64 0xfff#64, Val.int .w64 target]) ++ env := by
                                          simp [List.append_assoc]
                                        rw [hA]
                                        have hLen4 : (extRes ++ [Val.decodeLE mw bs, Val.int .w64 ea, Val.int .w64 lo12,
                                            Val.int .w64 0xfff#64, Val.int .w64 target]).length = 4 + 1 + extOps.length := by
                                          simp [hExtResLen]; omega
                                        rw [← hLen4]; exact envGet_append_drop
                                      rw [h1, hE1, ← hE2]
                              | some rtLoc =>
                                  rw [hRtG] at hL hMI
                                  by_cases hEqL : l = rtLoc
                                  · subst hEqL; simp only [↓reduceIte, Option.some.injEq] at hL hMI; subst hL
                                    have h1 := hM l 0 hMI
                                    have h0Eq : envGet envInsnExp 0 = envGet envOut 0 := by cases extRes <;> rfl
                                    rw [h1, h0Eq]
                                  · simp only [hEqL, ↓reduceIte] at hL hMI
                                    cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                    | none => simp [hOrig] at hL
                                    | some v0 =>
                                        simp only [hOrig, Option.map_some, Option.some.injEq] at hL hMI; subst hL
                                        have h1 := hM l (v0 + (addrPushed + 1 + extOps.length)) hMI
                                        have hE1 : envGet envInsnExp (v0 + (addrPushed + 1 + extOps.length)) = envGet env v0 := by
                                          dsimp only [envInsnExp]; rw [hEnvAddrLen]
                                          have hA : extRes ++ Val.decodeLE mw bs :: ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                              (extRes ++ Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                            simp [List.append_assoc]
                                          rw [hA]
                                          have hLenA : (extRes ++ Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length =
                                              addrPushed + 1 + extOps.length := by
                                            simp only [List.length_append, List.length_cons, hExtResLen, hAddrPrefLen]; omega
                                          rw [← hLenA]; exact envGet_append_drop
                                        have hE2 : envGet envOut (v0 + (4 + 1 + extOps.length)) = envGet env v0 := by
                                          dsimp only [envOut, env4]
                                          have hA : extRes ++ Val.decodeLE mw bs :: Val.int .w64 ea :: Val.int .w64 lo12 ::
                                              Val.int .w64 0xfff#64 :: Val.int .w64 target :: env =
                                              (extRes ++ [Val.decodeLE mw bs, Val.int .w64 ea, Val.int .w64 lo12,
                                                Val.int .w64 0xfff#64, Val.int .w64 target]) ++ env := by
                                            simp [List.append_assoc]
                                          rw [hA]
                                          have hLen4 : (extRes ++ [Val.decodeLE mw bs, Val.int .w64 ea, Val.int .w64 lo12,
                                              Val.int .w64 0xfff#64, Val.int .w64 target]).length = 4 + 1 + extOps.length := by
                                            simp [hExtResLen]; omega
                                          rw [← hLen4]; exact envGet_append_drop
                                        rw [h1, hE1, ← hE2]
                            exact l1StepRelFalse_envMatches_mono hTransfer
                        · -- Case 2: GPR `STR`
                          simp only [ldstLo12TailCheck] at hTail
                          cases hLuV4 : lookupRegOps (LocMap.shift st.locMap 4) rt with
                          | none => simp only [hLuV4] at hTail; cases hTail
                          | some vInfo4 =>
                            rcases vInfo4 with ⟨vOps4, kv4, vVar4⟩
                            simp only [hLuV4, Option.some.injEq, Prod.mk.injEq] at hTail
                            rcases hTail with ⟨hTailOpsEq, hStTEq⟩
                            subst hTailOpsEq; subst hStTEq
                            let mw := arm64MemWidthToMemW sz
                            let ti4 := strTruncInfo sz 0 vVar4 kv4
                            have hLuVA : ∃ vVarA,
                                lookupRegOps (LocMap.shift st.locMap addrPushed) rt = some (vOps4, kv4, vVarA) ∧
                                (∀ (e1 e2 : List Val),
                                  e1 = (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env →
                                  e2 = [Val.int .w64 ea, Val.int .w64 lo12, Val.int .w64 0xfff#64, Val.int .w64 target] ++ env →
                                  ∃ vPref : List Val, vPref.length = kv4 ∧
                                    (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                      vOps4 e1 k0 = k0 (vPref ++ e1)) ∧
                                    (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                      vOps4 e2 k0 = k0 (vPref ++ e2)) ∧
                                    envGet (vPref ++ e1) vVarA = envGet (vPref ++ e2) vVar4) := by
                              cases rt with
                              | xzr =>
                                  simp only [lookupRegOps, Option.some.injEq, Prod.mk.injEq] at hLuV4
                                  rcases hLuV4 with ⟨rfl, rfl, rfl⟩
                                  exact ⟨0, rfl, fun _ _ _ _ => ⟨[Val.int .w64 0#64], rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩⟩
                              | sp =>
                                  simp only [lookupRegOps, arm64RegOrSpLoc?, @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLuV4 ⊢
                                  cases hL0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
                                  | none => simp [hL0] at hLuV4
                                  | some v0 =>
                                      simp only [hL0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hLuV4
                                      rcases hLuV4 with ⟨rfl, rfl, rfl⟩
                                      refine ⟨v0 + addrPushed, by simp, fun e1 e2 h1 h2 =>
                                        ⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
                                      simp only [List.nil_append, h1, h2]
                                      rw [← hAddrPrefLen, envGet_append_drop]
                                      exact (envGet_append_drop (xs := [Val.int .w64 ea, Val.int .w64 lo12, Val.int .w64 0xfff#64, Val.int .w64 target])).symm
                              | gpr idx =>
                                  simp only [lookupRegOps] at hLuV4 ⊢
                                  cases hG : arm64RegOrSpLoc? (.gpr idx) with
                                  | none => simp [hG] at hLuV4
                                  | some loc =>
                                      simp only [hG, @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLuV4 ⊢
                                      cases hL0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap loc with
                                      | none => simp [hL0] at hLuV4
                                      | some v0 =>
                                          simp only [hL0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hLuV4
                                          rcases hLuV4 with ⟨rfl, rfl, rfl⟩
                                          refine ⟨v0 + addrPushed, by simp, fun e1 e2 h1 h2 =>
                                            ⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
                                          simp only [List.nil_append, h1, h2]
                                          rw [← hAddrPrefLen, envGet_append_drop]
                                          exact (envGet_append_drop (xs := [Val.int .w64 ea, Val.int .w64 lo12, Val.int .w64 0xfff#64, Val.int .w64 target])).symm
                            rcases hLuVA with ⟨vVarA, hLuRegA, hVPref⟩
                            rcases hVPref envAddr env4 hEnvAddrLen rfl with ⟨vPref, hVPrefLen, hWpVA, hWpV4, hVValEq⟩
                            let tiA := strTruncInfo sz eaVar vVarA kv4
                            let opsInsn := addrOps ++ (vOps4 ++ tiA.1 ++ [.store mw tiA.2.2.2 tiA.2.2.1])
                            let stInsn : Arm64StepState := { st with locMap := LocMap.shift st.locMap (addrPushed + kv4 + tiA.2.1) }
                            have hTiLenEq : tiA.2.1 = ti4.2.1 := by cases sz <;> rfl
                            have hInsnChk : checkArm64Insn .erased cc pc (.str sz rt (.Offset rn lo12)) st opsInsn =
                                some stInsn := by
                              have hAlu : checkArm64AluInsn .erased cc (.str sz rt (.Offset rn lo12)) st opsInsn = none := by
                                unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                              have hAO := checkAddrOps_offset_gpr lo12 mw (vOps4 ++ tiA.1 ++ [.store mw tiA.2.2.2 tiA.2.2.1]) hRnGpr hLu
                              dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, tiA, stInsn] at hAlu hAO hLuRegA ⊢
                              simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                                checkArm64MemInsn, checkStrInsn, hAO]
                              simp only [hLuRegA, arm64OpsEq_refl, ↓reduceIte, Option.map_none, checkAddrWbUpdate]
                            have hTruncStep : ∀ (vVal : Val) (e1 e2 : List Val),
                                envGet e1 vVarA = vVal → envGet e2 vVar4 = vVal →
                                ∃ tPref : List Val, tPref.length = ti4.2.1 ∧
                                  (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                    tiA.1 e1 k0 = k0 (tPref ++ e1)) ∧
                                  (∀ cfg k0, wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                    ti4.1 e2 k0 = k0 (tPref ++ e2)) ∧
                                  envGet (tPref ++ e1) tiA.2.2.1 = envGet (tPref ++ e2) ti4.2.2.1 := by
                              intro vVal e1 e2 hv1 hv2
                              cases sz with
                              | X64 => exact ⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl, by simp only [List.nil_append, tiA, ti4, strTruncInfo]; rw [hv1, hv2]⟩
                              | B8 =>
                                  refine ⟨[Val.int .w8 ((vVal.asInt .w64).truncate 8)], rfl, ?_, ?_, rfl⟩
                                  · intro cfg k0
                                    change k0 (Val.int .w8 (((envGet e1 vVarA).asInt .w64).truncate 8) :: e1) = _
                                    rw [hv1]; rfl
                                  · intro cfg k0
                                    change k0 (Val.int .w8 (((envGet e2 vVar4).asInt .w64).truncate 8) :: e2) = _
                                    rw [hv2]; rfl
                              | H16 =>
                                  refine ⟨[Val.int .w16 ((vVal.asInt .w64).truncate 16)], rfl, ?_, ?_, rfl⟩
                                  · intro cfg k0
                                    change k0 (Val.int .w16 (((envGet e1 vVarA).asInt .w64).truncate 16) :: e1) = _
                                    rw [hv1]; rfl
                                  · intro cfg k0
                                    change k0 (Val.int .w16 (((envGet e2 vVar4).asInt .w64).truncate 16) :: e2) = _
                                    rw [hv2]; rfl
                              | W32 =>
                                  refine ⟨[Val.int .w32 ((vVal.asInt .w64).truncate 32)], rfl, ?_, ?_, rfl⟩
                                  · intro cfg k0
                                    change k0 (Val.int .w32 (((envGet e1 vVarA).asInt .w64).truncate 32) :: e1) = _
                                    rw [hv1]; rfl
                                  · intro cfg k0
                                    change k0 (Val.int .w32 (((envGet e2 vVar4).asInt .w64).truncate 32) :: e2) = _
                                    rw [hv2]; rfl
                            rcases hTruncStep (envGet (vPref ++ env4) vVar4) (vPref ++ envAddr) (vPref ++ env4) hVValEq rfl with
                              ⟨tPref, hTPrefLen, hWpTA, hWpT4, hStoreValEq⟩
                            let envPre4 := tPref ++ vPref ++ env4
                            let envPreA := tPref ++ vPref ++ envAddr
                            have hEa4 : (envGet envPre4 ti4.2.2.2).as64 = ea := by
                              have hIdx : ti4.2.2.2 = 0 + (tPref ++ vPref).length := by
                                cases sz with
                                | X64 =>
                                    simp only [List.length_append, hTPrefLen, hVPrefLen]
                                    change 0 + kv4 = 0 + (0 + kv4); omega
                                | B8 | H16 | W32 =>
                                    simp only [List.length_append, hTPrefLen, hVPrefLen]
                                    change 0 + kv4 + 1 = 0 + (1 + kv4); omega
                              rw [hIdx, envGet_append_drop]; rfl
                            have hEaA : (envGet envPreA tiA.2.2.2).as64 = ea := by
                              have hIdx : tiA.2.2.2 = eaVar + (tPref ++ vPref).length := by
                                cases sz with
                                | X64 =>
                                    simp only [List.length_append, hTPrefLen, hVPrefLen]
                                    change eaVar + kv4 = eaVar + (0 + kv4); rw [Nat.zero_add]
                                | B8 | H16 | W32 =>
                                    simp only [List.length_append, hTPrefLen, hVPrefLen]
                                    change eaVar + kv4 + 1 = eaVar + (1 + kv4)
                                    rw [Nat.add_comm 1 kv4, Nat.add_assoc]
                              rw [hIdx, envGet_append_drop]; exact hEaAddr
                            let newBs := Val.encodeLE mw (envGet envPre4 ti4.2.2.1)
                            have hBsEq : Val.encodeLE mw (envGet envPreA tiA.2.2.1) = newBs := by
                              dsimp only [newBs, envPreA, envPre4]
                              rw [List.append_assoc, List.append_assoc, hStoreValEq]
                            have hStep4 :
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  (vOps4 ++ ti4.1 ++ [.store mw ti4.2.2.2 ti4.2.2.1]) env4
                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsR env' k) =
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  [.store mw ti4.2.2.2 ti4.2.2.1] envPre4
                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsR env' k) := by
                              have hPre4Eq : tPref ++ (vPref ++ env4) = envPre4 := (List.append_assoc _ _ _).symm
                              calc
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    (vOps4 ++ ti4.1 ++ [.store mw ti4.2.2.2 ti4.2.2.1]) env4
                                    (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR env' k)
                                  = wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      (vOps4 ++ ti4.1) env4
                                      (fun e1 => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        [.store mw ti4.2.2.2 ti4.2.2.1] e1
                                        (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsR env' k)) :=
                                    wpOps_append _ _ _ _ _ _ _ _ _ _
                                _ = wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      vOps4 env4
                                      (fun e0 => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        ti4.1 e0
                                        (fun e1 => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                          [.store mw ti4.2.2.2 ti4.2.2.1] e1
                                          (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsR env' k))) :=
                                    wpOps_append _ _ _ _ _ _ _ _ _ _
                                _ = wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      ti4.1 (vPref ++ env4)
                                      (fun e1 => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        [.store mw ti4.2.2.2 ti4.2.2.1] e1
                                        (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsR env' k)) :=
                                    hWpV4 { tlsBase := tp } _
                                _ = wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      [.store mw ti4.2.2.2 ti4.2.2.1] (tPref ++ (vPref ++ env4))
                                      (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsR env' k) :=
                                    hWpT4 { tlsBase := tp } _
                                _ = _ := by rw [hPre4Eq]
                            refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                arm64DecodedAt pc (.str sz rt (.Offset rn lo12)) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  st.locMap st.savedMap st.retState env tr s ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  [.store mw ti4.2.2.2 ti4.2.2.1] envPre4
                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsR env' k))
                              (by rw [← hStep4]; sep_perm) ?_
                            simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_ptsTo, v4_sepImp, v4_bupd, emp_sepConj]
                            rw [hEa4]
                            refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false) (P' :=
                                l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                arm64DecodedAt pc (.str sz rt (.Offset rn lo12)) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  st.locMap st.savedMap st.retState env tr s ∗
                                wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) opsR envPre4 k)) ?_ ?_
                            · refine Entails.trans (Q :=
                                  (|==> (wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                    (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR envPre4 k))) ∗
                                  (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    arm64DecodedAt pc (.str sz rt (.Offset rn lo12)) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      st.locMap st.savedMap st.retState env tr s))
                                (by dsimp only [newBs]; sep_perm)
                                (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
                            · refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                                (P_mem := wpWritable arm64V4Arch.logic ea mw.bytes)
                                (Q_mem := fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝)
                                (F := ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) opsR envPre4 k)
                                (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                              · have hStepA :
                                    wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                      (vOps4 ++ tiA.1 ++ [.store mw tiA.2.2.2 tiA.2.2.1]) envAddr
                                      (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝) =
                                    wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                      [.store mw tiA.2.2.2 tiA.2.2.1] envPreA
                                      (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝) := by
                                  have hPreAEq : tPref ++ (vPref ++ envAddr) = envPreA := (List.append_assoc _ _ _).symm
                                  calc
                                    wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                        (vOps4 ++ tiA.1 ++ [.store mw tiA.2.2.2 tiA.2.2.1]) envAddr
                                        (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝)
                                      = wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                          (vOps4 ++ tiA.1) envAddr
                                          (fun e1 => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                            [.store mw tiA.2.2.2 tiA.2.2.1] e1
                                            (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝)) :=
                                        wpOps_append _ _ _ _ _ _ _ _ _ _
                                    _ = wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                          vOps4 envAddr
                                          (fun e0 => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                            tiA.1 e0
                                            (fun e1 => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                              [.store mw tiA.2.2.2 tiA.2.2.1] e1
                                              (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝))) :=
                                        wpOps_append _ _ _ _ _ _ _ _ _ _
                                    _ = wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                          tiA.1 (vPref ++ envAddr)
                                          (fun e1 => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                            [.store mw tiA.2.2.2 tiA.2.2.1] e1
                                            (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝)) :=
                                        hWpVA cfg _
                                    _ = wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                          [.store mw tiA.2.2.2 tiA.2.2.1] (tPref ++ (vPref ++ envAddr))
                                          (fun e => ptsTo ea .full newBs ∗ ⌜e = envPreA⌝) :=
                                        hWpTA cfg _
                                    _ = _ := by rw [hPreAEq]
                                rw [hWpAddrOps cfg _ _, hStepA]
                                simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_ptsTo, v4_sepImp, v4_bupd, emp_sepConj]
                                rw [hEaA, hBsEq]
                                refine Entails.trans ?_ (bupd_intro _)
                                refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono Entails.rfl ?_)
                                exact sepImp_intro (Entails.trans (by sep_perm) (pure_sepConj_intro_right trivial Entails.rfl))
                              · refine Entails.trans (Q := ⌜envInsn = envPreA⌝ ∗
                                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                        (LocMap.shift st.locMap (addrPushed + kv4 + tiA.2.1)) st.savedMap st.retState envInsn tr' s' ∗
                                      ((ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsR envPre4 k) ∗
                                        ptsTo ea .full newBs)))
                                  (by sep_perm) (pure_sepConj_elim_left fun hEqE => ?_)
                                subst hEqE
                                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
                                refine Entails.trans ?_ (hCont s' envPre4 tr')
                                refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                                have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                    (LocMap.shift st.locMap (addrPushed + kv4 + tiA.2.1)) envPreA s' →
                                    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                      (LocMap.shift st.locMap (4 + kv4 + ti4.2.1)) envPre4 s' := by
                                  intro hM l v hL
                                  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hL
                                  cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                  | none => simp [hOrig] at hL
                                  | some v0 =>
                                      simp only [hOrig, Option.map_some, Option.some.injEq] at hL; subst hL
                                      have h1 := hM l (v0 + (addrPushed + kv4 + tiA.2.1))
                                        (by rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hOrig]; rfl)
                                      have hE1 : envGet envPreA (v0 + (addrPushed + kv4 + tiA.2.1)) = envGet env v0 := by
                                        dsimp only [envPreA]; rw [hEnvAddrLen]
                                        have hA : tPref ++ vPref ++ ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                            (tPref ++ vPref ++ (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                          simp [List.append_assoc]
                                        rw [hA]
                                        have hLenA : (tPref ++ vPref ++ (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length =
                                            addrPushed + kv4 + tiA.2.1 := by
                                          simp only [List.length_append, hTPrefLen, hVPrefLen, hAddrPrefLen, hTiLenEq]; omega
                                        rw [← hLenA]; exact envGet_append_drop
                                      have hE2 : envGet envPre4 (v0 + (4 + kv4 + ti4.2.1)) = envGet env v0 := by
                                        dsimp only [envPre4, env4]
                                        have hA : tPref ++ vPref ++ Val.int .w64 ea :: Val.int .w64 lo12 ::
                                            Val.int .w64 0xfff#64 :: Val.int .w64 target :: env =
                                            (tPref ++ vPref ++ [Val.int .w64 ea, Val.int .w64 lo12,
                                              Val.int .w64 0xfff#64, Val.int .w64 target]) ++ env := by
                                          simp [List.append_assoc]
                                        rw [hA]
                                        have hLen4 : (tPref ++ vPref ++ [Val.int .w64 ea, Val.int .w64 lo12,
                                            Val.int .w64 0xfff#64, Val.int .w64 target]).length = 4 + kv4 + ti4.2.1 := by
                                          simp [hTPrefLen, hVPrefLen]; omega
                                        rw [← hLen4]; exact envGet_append_drop
                                      rw [h1, hE1, ← hE2]
                                exact l1StepRelFalse_envMatches_mono hTransfer
                        · -- Case 3: SIMD `LDR`
                          simp only [ldstLo12TailCheck] at hTail
                          let mw := simdMemW sz
                          cases hRid : v128FromRawId? sz with
                          | none =>
                              simp only [hRid, Option.map_eq_some_iff, Prod.mk.injEq] at hTail
                              rcases hTail with ⟨lmT, hVW, hTailOpsEq, hStTEq⟩
                              subst hTailOpsEq; subst hStTEq
                              rcases checkVRegWriteUpdate_shift_eq (sh2 := addrPushed + 1) hVW with
                                ⟨lmInsn, hVWInsn, hLuT, hLuInsn⟩
                              let opsInsn := addrOps ++ [.load mw eaVar]
                              let stInsn : Arm64StepState := { st with locMap := lmInsn }
                              have hInsnChk : checkArm64Insn .erased cc pc (.ldrSimd sz vt (.Offset rn lo12)) st opsInsn =
                                  some stInsn := by
                                have hAlu : checkArm64AluInsn .erased cc (.ldrSimd sz vt (.Offset rn lo12)) st opsInsn = none := by
                                  unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                                have hAO := checkAddrOps_offset_gpr lo12 mw [.load mw eaVar] hRnGpr hLu
                                dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, stInsn] at hAlu hAO hVWInsn ⊢
                                simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                                  checkArm64MemInsn, checkArm64SimdMemInsn, checkLdrSimdInsn, hAO]
                                simp only [hRid, arm64OpsEq_refl, ↓reduceIte, Option.map_none, checkAddrWbUpdate, hVWInsn]
                              refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                  arm64DecodedAt pc (.ldrSimd sz vt (.Offset rn lo12)) ∗
                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                    st.locMap st.savedMap st.retState env tr s ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    [.load mw 0] env4 (fun env' =>
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        opsR env' k) ∗
                                  emp) (by sep_perm) ?_
                              refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                                (P_mem := wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  [.load mw 0] env4 (fun env' =>
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR env' k))
                                (Q_mem := fun e => ∃ₛ bs : List (BitVec 8),
                                  ⌜e = Val.decodeLE mw bs :: envAddr⌝ ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    opsR (Val.decodeLE mw bs :: env4) k)
                                (F := emp)
                                (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                              · rw [hWpAddrOps cfg _ _]
                                simp only [wpOps]
                                refine wpOp_load_retarget (by rw [hEaAddr]; rfl) fun bs _ => ?_
                                refine Entails.trans ?_ (sepExists_intro _ bs)
                                exact pure_sepConj_intro_left rfl Entails.rfl
                              · refine Entails.trans (Q := (∃ₛ bs : List (BitVec 8),
                                    ⌜envInsn = Val.decodeLE mw bs :: envAddr⌝ ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR (Val.decodeLE mw bs :: env4) k) ∗
                                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                        lmInsn st.savedMap st.retState envInsn tr' s'))
                                  (by sep_perm) ?_
                                rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun hEqE => ?_
                                subst hEqE
                                refine Entails.trans ?_ (hCont s' (Val.decodeLE mw bs :: env4) tr')
                                refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      lmInsn st.savedMap st.retState (Val.decodeLE mw bs :: envAddr) tr' s' ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR (Val.decodeLE mw bs :: env4) k) (by sep_perm) ?_
                                refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                                have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                    lmInsn (Val.decodeLE mw bs :: envAddr) s' →
                                    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                      lmT (Val.decodeLE mw bs :: env4) s' := by
                                  intro hM l v hL
                                  rw [hLuT l] at hL; have hMI := hLuInsn l
                                  by_cases hEqL : l = Arm64Loc.ofVReg vt
                                  · subst hEqL; simp only [↓reduceIte, Option.some.injEq] at hL hMI; subst hL
                                    exact hM _ 0 hMI
                                  · simp only [hEqL, ↓reduceIte] at hL hMI
                                    cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                    | none => simp [hOrig] at hL
                                    | some v0 =>
                                        simp only [hOrig, Option.map_some, Option.some.injEq] at hL hMI; subst hL
                                        have h1 := hM l (v0 + (addrPushed + 1)) hMI
                                        have hE1 : envGet (Val.decodeLE mw bs :: envAddr) (v0 + (addrPushed + 1)) = envGet env v0 := by
                                          rw [hEnvAddrLen]
                                          have hA : Val.decodeLE mw bs :: ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                              (Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                            simp [List.cons_append]
                                          rw [hA]
                                          have hLenA : (Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length = addrPushed + 1 := by
                                            simp only [List.length_cons, hAddrPrefLen]
                                          rw [← hLenA]; exact envGet_append_drop
                                        have hE2 : envGet (Val.decodeLE mw bs :: env4) (v0 + 5) = envGet env v0 := rfl
                                        rw [h1, hE1, ← hE2]
                                exact l1StepRelFalse_envMatches_mono hTransfer
                          | some rid =>
                              simp only [hRid, Option.map_eq_some_iff, Prod.mk.injEq] at hTail
                              rcases hTail with ⟨lmT, hVW, hTailOpsEq, hStTEq⟩
                              subst hTailOpsEq; subst hStTEq
                              rcases checkVRegWriteUpdate_shift_eq (sh2 := addrPushed + 2) hVW with
                                ⟨lmInsn, hVWInsn, hLuT, hLuInsn⟩
                              let opsInsn := addrOps ++ [.load mw eaVar, .isaRaw rid [0]]
                              let stInsn : Arm64StepState := { st with locMap := lmInsn }
                              have hInsnChk : checkArm64Insn .erased cc pc (.ldrSimd sz vt (.Offset rn lo12)) st opsInsn =
                                  some stInsn := by
                                have hAlu : checkArm64AluInsn .erased cc (.ldrSimd sz vt (.Offset rn lo12)) st opsInsn = none := by
                                  unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                                have hAO := checkAddrOps_offset_gpr lo12 mw [.load mw eaVar, .isaRaw rid [0]] hRnGpr hLu
                                dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, stInsn] at hAlu hAO hVWInsn ⊢
                                simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                                  checkArm64MemInsn, checkArm64SimdMemInsn, checkLdrSimdInsn, hAO]
                                simp only [hRid, arm64OpsEq_refl, ↓reduceIte, Option.map_none, checkAddrWbUpdate, hVWInsn]
                              have hRidBc : isBitcastRawId rid = true := by
                                cases sz <;> simp [v128FromRawId?] at hRid <;> subst hRid <;> decide
                              refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                  arm64DecodedAt pc (.ldrSimd sz vt (.Offset rn lo12)) ∗
                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                    st.locMap st.savedMap st.retState env tr s ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    [.load mw 0, .isaRaw rid [0]] env4 (fun env' =>
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        opsR env' k) ∗
                                  emp) (by sep_perm) ?_
                              refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                                (P_mem := wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  [.load mw 0, .isaRaw rid [0]] env4 (fun env' =>
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR env' k))
                                (Q_mem := fun e => ∃ₛ bs : List (BitVec 8), ∃ₛ out : Val,
                                  ⌜e = out :: Val.decodeLE mw bs :: envAddr⌝ ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    opsR (out :: Val.decodeLE mw bs :: env4) k)
                                (F := emp)
                                (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                              · rw [hWpAddrOps cfg _ _]
                                simp only [wpOps]
                                refine wpOp_load_retarget (by rw [hEaAddr]; rfl) fun bs _ => ?_
                                have hBitSome : ∃ out : Val, evalBitcastRaw? rid (Val.decodeLE mw bs) = some out := by
                                  cases sz <;> simp [v128FromRawId?] at hRid <;> subst hRid <;> exact ⟨_, rfl⟩
                                rcases hBitSome with ⟨out, hOut⟩
                                have ⟨hTbl, hRelIff⟩ := bitcastRaw_spec rid hRidBc (Val.decodeLE mw bs)
                                have hRawEq := (congrFun arm64V4Arch_rawTable rid).trans hTbl
                                simp only [wpOp, envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                                  List.getElem?_cons_zero, Option.getD_some, v4_sepConj, v4_sepForallT,
                                  v4_sepImp, v4_pure, v4_emp, hRawEq, arm64V4Arch_rawRel, emp_sepConj]
                                refine sepForall_intro fun outs => sepImp_intro (pure_sepConj_elim_right fun ⟨hRel, _⟩ => ?_)
                                have hEqO : outs = [out] := by
                                  have h1 := (hRelIff cfg outs).mp hRel; rw [hOut] at h1; exact h1
                                subst hEqO
                                refine Entails.trans (sepForall_elim _ [out]) ?_
                                refine Entails.trans (sepImp_elim_pure ⟨(hRelIff { tlsBase := tp } [out]).mpr (by rw [hOut]), rfl⟩) ?_
                                refine Entails.trans ?_ (sepExists_intro _ bs)
                                refine Entails.trans ?_ (sepExists_intro _ out)
                                exact pure_sepConj_intro_left rfl Entails.rfl
                              · refine Entails.trans (Q := (∃ₛ bs : List (BitVec 8), ∃ₛ out : Val,
                                    ⌜envInsn = out :: Val.decodeLE mw bs :: envAddr⌝ ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR (out :: Val.decodeLE mw bs :: env4) k) ∗
                                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                        lmInsn st.savedMap st.retState envInsn tr' s'))
                                  (by sep_perm) ?_
                                rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
                                rw [sepExists_sepConj_left]; apply sepExists_elim; intro out
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun hEqE => ?_
                                subst hEqE
                                refine Entails.trans ?_ (hCont s' (out :: Val.decodeLE mw bs :: env4) tr')
                                refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      lmInsn st.savedMap st.retState (out :: Val.decodeLE mw bs :: envAddr) tr' s' ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      opsR (out :: Val.decodeLE mw bs :: env4) k) (by sep_perm) ?_
                                refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                                have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                    lmInsn (out :: Val.decodeLE mw bs :: envAddr) s' →
                                    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                      lmT (out :: Val.decodeLE mw bs :: env4) s' := by
                                  intro hM l v hL
                                  rw [hLuT l] at hL; have hMI := hLuInsn l
                                  by_cases hEqL : l = Arm64Loc.ofVReg vt
                                  · subst hEqL; simp only [↓reduceIte, Option.some.injEq] at hL hMI; subst hL
                                    exact hM _ 0 hMI
                                  · simp only [hEqL, ↓reduceIte] at hL hMI
                                    cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                    | none => simp [hOrig] at hL
                                    | some v0 =>
                                        simp only [hOrig, Option.map_some, Option.some.injEq] at hL hMI; subst hL
                                        have h1 := hM l (v0 + (addrPushed + 2)) hMI
                                        have hE1 : envGet (out :: Val.decodeLE mw bs :: envAddr) (v0 + (addrPushed + 2)) = envGet env v0 := by
                                          rw [hEnvAddrLen]
                                          have hA : out :: Val.decodeLE mw bs :: ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                              (out :: Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                            simp [List.cons_append]
                                          rw [hA]
                                          have hLenA : (out :: Val.decodeLE mw bs :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length = addrPushed + 2 := by
                                            simp only [List.length_cons, hAddrPrefLen]
                                          rw [← hLenA]; exact envGet_append_drop
                                        have hE2 : envGet (out :: Val.decodeLE mw bs :: env4) (v0 + 6) = envGet env v0 := rfl
                                        rw [h1, hE1, ← hE2]
                                exact l1StepRelFalse_envMatches_mono hTransfer
                        · -- Case 4: SIMD `STR`
                          simp only [ldstLo12TailCheck, @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hTail
                          let mw := simdMemW sz
                          cases hVtLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg vt) with
                          | none => simp only [hVtLu, Option.map_none] at hTail; cases hTail
                          | some v0 =>
                            simp only [hVtLu, Option.map_some] at hTail
                            have hPeekVt :
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  st.locMap st.savedMap st.retState env tr s ⊢
                                (⌜∃ x : BitVec 128, envGet env v0 = .v128 x⌝ ∗
                                 L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                   st.locMap st.savedMap st.retState env tr s) := by
                              have hEx : ∀ hM : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s,
                                  ∃ x : BitVec 128, envGet env v0 = .v128 x := fun hM => by
                                have h1 := hM (Arm64Loc.ofVReg vt) v0 hVtLu
                                exact ⟨_, by rw [← h1]; rfl⟩
                              exact l1StepRelFalse_peek_envMatches hEx
                            refine Entails.trans (Q := L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                st.locMap st.savedMap st.retState env tr s ∗
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                arm64DecodedAt pc (.strSimd sz vt (.Offset rn lo12)) ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  tailOps env4 (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsR env' k)))
                              (by sep_perm) ?_
                            refine Entails.trans (sepConj_mono_left _ hPeekVt) ?_
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨vBits, hV0Eq⟩ => ?_
                            cases hRid : v128ToRawId? sz with
                            | none =>
                                simp only [hRid, Option.some.injEq, Prod.mk.injEq] at hTail
                                rcases hTail with ⟨hTailOpsEq, hStTEq⟩
                                subst hTailOpsEq; subst hStTEq
                                let opsInsn := addrOps ++ [.store mw eaVar (v0 + addrPushed)]
                                let stInsn : Arm64StepState := { st with locMap := LocMap.shift st.locMap addrPushed }
                                have hInsnChk : checkArm64Insn .erased cc pc (.strSimd sz vt (.Offset rn lo12)) st opsInsn =
                                    some stInsn := by
                                  have hAlu : checkArm64AluInsn .erased cc (.strSimd sz vt (.Offset rn lo12)) st opsInsn = none := by
                                    unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                                  have hAO := checkAddrOps_offset_gpr lo12 mw [.store mw eaVar (v0 + addrPushed)] hRnGpr hLu
                                  dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, stInsn] at hAlu hAO ⊢
                                  simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                                    checkArm64MemInsn, checkArm64SimdMemInsn, checkStrSimdInsn, hAO]
                                  simp only [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hVtLu, Option.map_some, hRid,
                                    arm64OpsEq_refl, ↓reduceIte, checkAddrWbUpdate]
                                let newBs := Val.encodeLE mw (.v128 vBits)
                                have hGetV4 : envGet env4 (v0 + 4) = .v128 vBits := hV0Eq
                                have hGetVA : envGet envAddr (v0 + addrPushed) = .v128 vBits := by
                                  rw [hEnvAddrLen, ← hAddrPrefLen, envGet_append_drop]; exact hV0Eq
                                simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_ptsTo,
                                  v4_sepImp, v4_bupd, emp_sepConj, hGetV4]
                                have hEa4 : (envGet env4 0).as64 = ea := rfl
                                rw [hEa4]
                                refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false) (P' :=
                                    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    arm64DecodedAt pc (.strSimd sz vt (.Offset rn lo12)) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      st.locMap st.savedMap st.retState env tr s ∗
                                    wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                    (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR env4 k)) ?_ ?_
                                · refine Entails.trans (Q :=
                                      (|==> (wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                        (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsR env4 k))) ∗
                                      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                        arm64DecodedAt pc (.strSimd sz vt (.Offset rn lo12)) ∗
                                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                          st.locMap st.savedMap st.retState env tr s))
                                    (by dsimp only [newBs]; sep_perm)
                                    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
                                · refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                                    (P_mem := wpWritable arm64V4Arch.logic ea mw.bytes)
                                    (Q_mem := fun e => ptsTo ea .full newBs ∗ ⌜e = envAddr⌝)
                                    (F := ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR env4 k)
                                    (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                                  · rw [hWpAddrOps cfg _ _]
                                    simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_ptsTo,
                                      v4_sepImp, emp_sepConj, hEaAddr, hGetVA]
                                    refine Entails.trans ?_ (bupd_intro _)
                                    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono Entails.rfl ?_)
                                    exact sepImp_intro (Entails.trans (by sep_perm) (pure_sepConj_intro_right trivial Entails.rfl))
                                  · refine Entails.trans (Q := ⌜envInsn = envAddr⌝ ∗
                                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                            (LocMap.shift st.locMap addrPushed) st.savedMap st.retState envInsn tr' s' ∗
                                          ((ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsR env4 k) ∗
                                            ptsTo ea .full newBs)))
                                      (by sep_perm) (pure_sepConj_elim_left fun hEqE => ?_)
                                    subst hEqE
                                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
                                    refine Entails.trans ?_ (hCont s' env4 tr')
                                    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                                    have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                        (LocMap.shift st.locMap addrPushed) envAddr s' →
                                        @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                          (LocMap.shift st.locMap 4) env4 s' := by
                                      intro hM l v hL
                                      rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hL
                                      cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                      | none => simp [hOrig] at hL
                                      | some v1 =>
                                          simp only [hOrig, Option.map_some, Option.some.injEq] at hL; subst hL
                                          have h1 := hM l (v1 + addrPushed)
                                            (by rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hOrig]; rfl)
                                          rw [hEnvAddrLen, ← hAddrPrefLen, envGet_append_drop] at h1
                                          exact h1
                                    exact l1StepRelFalse_envMatches_mono hTransfer
                            | some rid =>
                                simp only [hRid, Option.some.injEq, Prod.mk.injEq] at hTail
                                rcases hTail with ⟨hTailOpsEq, hStTEq⟩
                                subst hTailOpsEq; subst hStTEq
                                let opsInsn := addrOps ++ [.isaRaw rid [v0 + addrPushed], .store mw (eaVar + 1) 0]
                                let stInsn : Arm64StepState := { st with locMap := LocMap.shift st.locMap (addrPushed + 1) }
                                have hInsnChk : checkArm64Insn .erased cc pc (.strSimd sz vt (.Offset rn lo12)) st opsInsn =
                                    some stInsn := by
                                  have hAlu : checkArm64AluInsn .erased cc (.strSimd sz vt (.Offset rn lo12)) st opsInsn = none := by
                                    unfold checkArm64AluInsn; cases opsInsn with | nil => rfl | cons a b => cases b <;> rfl
                                  have hAO := checkAddrOps_offset_gpr lo12 mw [.isaRaw rid [v0 + addrPushed], .store mw (eaVar + 1) 0] hRnGpr hLu
                                  dsimp only [opsInsn, addrOps, addrPushed, eaVar, mw, stInsn] at hAlu hAO ⊢
                                  simp only [checkArm64Insn, hAlu, checkArm64FlagsInsn,
                                    checkArm64MemInsn, checkArm64SimdMemInsn, checkStrSimdInsn, hAO]
                                  simp only [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hVtLu, Option.map_some, hRid,
                                    arm64OpsEq_refl, ↓reduceIte, Option.map_none, checkAddrWbUpdate]
                                have hRidBc : isBitcastRawId rid = true := by
                                  cases sz <;> simp [v128ToRawId?] at hRid <;> subst hRid <;> decide
                                have hBitSome : ∃ out : Val, evalBitcastRaw? rid (.v128 vBits) = some out := by
                                  cases sz <;> simp [v128ToRawId?] at hRid <;> subst hRid <;> exact ⟨_, rfl⟩
                                rcases hBitSome with ⟨out, hOut⟩
                                have ⟨hTbl, hRelIff⟩ := bitcastRaw_spec rid hRidBc (.v128 vBits)
                                have hRawEq := (congrFun arm64V4Arch_rawTable rid).trans hTbl
                                have hGetV4 : envGet env4 (v0 + 4) = .v128 vBits := hV0Eq
                                have hGetVA : envGet envAddr (v0 + addrPushed) = .v128 vBits := by
                                  rw [hEnvAddrLen, ← hAddrPrefLen, envGet_append_drop]; exact hV0Eq
                                let newBs := Val.encodeLE mw out
                                simp only [wpOps, wpOp, envGetList, List.map_cons, List.map_nil, hGetV4,
                                  v4_sepConj, v4_sepForallT, v4_sepImp, v4_pure, v4_ptsTo, v4_bupd, v4_emp,
                                  hRawEq, arm64V4Arch_rawRel, arm64V4Arch_emitLeak_erased, emp_sepConj]
                                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                  (Entails.trans (sepForall_elim _ [out])
                                    (sepImp_elim_pure ⟨(hRelIff { tlsBase := tp } [out]).mpr (by rw [hOut]), rfl⟩))))) ?_
                                simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
                                have hEa4 : (envGet (out :: env4) 1).as64 = ea := rfl
                                have hOut0 : envGet (out :: env4) 0 = out := rfl
                                rw [hEa4, hOut0]
                                refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false) (P' :=
                                    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    arm64DecodedAt pc (.strSimd sz vt (.Offset rn lo12)) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      st.locMap st.savedMap st.retState env tr s ∗
                                    wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                    (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR (out :: env4) k)) ?_ ?_
                                · refine Entails.trans (Q :=
                                      (|==> (wpWritable arm64V4Arch.logic ea mw.bytes ∗
                                        (ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsR (out :: env4) k))) ∗
                                      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                        arm64DecodedAt pc (.strSimd sz vt (.Offset rn lo12)) ∗
                                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                          st.locMap st.savedMap st.retState env tr s))
                                    (by dsimp only [newBs]; sep_perm)
                                    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
                                · refine checkArm64Insn_stepFalse_withMem (envCtx := envCtx) rfl hInsnChk
                                    (P_mem := wpWritable arm64V4Arch.logic ea mw.bytes)
                                    (Q_mem := fun e => ptsTo ea .full newBs ∗ ⌜e = out :: envAddr⌝)
                                    (F := ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsR (out :: env4) k)
                                    (fun cfg => ?_) (fun s' envInsn tr' => ?_)
                                  · rw [hWpAddrOps cfg _ _]
                                    simp only [wpOps, wpOp, envGetList, List.map_cons, List.map_nil, hGetVA,
                                      v4_sepConj, v4_sepForallT, v4_sepImp, v4_pure, v4_ptsTo, v4_bupd, v4_emp,
                                      hRawEq, arm64V4Arch_rawRel, arm64V4Arch_emitLeak_erased, emp_sepConj]
                                    refine sepForall_intro fun outs => sepImp_intro (pure_sepConj_elim_right fun ⟨hRel, _⟩ => ?_)
                                    have hEqO : outs = [out] := by
                                      have h1 := (hRelIff cfg outs).mp hRel; rw [hOut] at h1; exact h1
                                    subst hEqO
                                    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
                                    have hEaA' : (envGet (out :: envAddr) (eaVar + 1)).as64 = ea := hEaAddr
                                    have hOut0' : envGet (out :: envAddr) 0 = out := rfl
                                    rw [hEaA', hOut0']
                                    refine Entails.trans ?_ (bupd_intro _)
                                    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono Entails.rfl ?_)
                                    exact sepImp_intro (Entails.trans (by sep_perm) (pure_sepConj_intro_right trivial Entails.rfl))
                                  · refine Entails.trans (Q := ⌜envInsn = out :: envAddr⌝ ∗
                                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                            (LocMap.shift st.locMap (addrPushed + 1)) st.savedMap st.retState envInsn tr' s' ∗
                                          ((ptsTo ea .full newBs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsR (out :: env4) k) ∗
                                            ptsTo ea .full newBs)))
                                      (by sep_perm) (pure_sepConj_elim_left fun hEqE => ?_)
                                    subst hEqE
                                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
                                    refine Entails.trans ?_ (hCont s' (out :: env4) tr')
                                    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                                    have hTransfer : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                        (LocMap.shift st.locMap (addrPushed + 1)) (out :: envAddr) s' →
                                        @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                          (LocMap.shift st.locMap 5) (out :: env4) s' := by
                                      intro hM l v hL
                                      rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hL
                                      cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                      | none => simp [hOrig] at hL
                                      | some v1 =>
                                          simp only [hOrig, Option.map_some, Option.some.injEq] at hL; subst hL
                                          have h1 := hM l (v1 + (addrPushed + 1))
                                            (by rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hOrig]; rfl)
                                          have hE1 : envGet (out :: envAddr) (v1 + (addrPushed + 1)) = envGet env v1 := by
                                            rw [hEnvAddrLen]
                                            have hA : out :: ((if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12]) ++ env) =
                                                (out :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])) ++ env := by
                                              simp [List.cons_append]
                                            rw [hA]
                                            have hLenA : (out :: (if lo12 == 0#64 then [] else [Val.int .w64 ea, Val.int .w64 lo12])).length = addrPushed + 1 := by
                                              simp only [List.length_cons, hAddrPrefLen]
                                            rw [← hLenA]; exact envGet_append_drop
                                          rw [h1, hE1]; rfl
                                    exact l1StepRelFalse_envMatches_mono hTransfer
            · cases hChk
      | _ => simp [checkArm64AtomLdstLo12Ext] at hChk
    | _ => simp [checkArm64AtomLdstLo12Ext] at hChk

end -- public section

private theorem atomMatchOpsPrefix_append_self : ∀ (xs ys : List Op),
    atomMatchOpsPrefix xs (xs ++ ys) = some ys
  | [], _ => rfl
  | x :: xs, ys => by
      simp [atomMatchOpsPrefix, arm64OpEq_iff, atomMatchOpsPrefix_append_self xs ys]

public section

theorem checkArm64AtomStandaloneReloc_simd_to_ext
    {atom : CodeAtom} {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {r : RelocSite} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (hRel : relocSiteAt atom.relocs off = some r)
    (hSimd : isStandaloneSimdLdst r.kind (word32OfBytesLE atom.bytes off) = true)
    (hChk : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest)) :
    checkArm64AtomLdstLo12Ext atom cc { hints with syms := [], gotPairs := [] } off st remOps =
      some (st', opsRest) := by
  unfold checkArm64AtomStandaloneReloc at hChk
  cases remOps with
  | nil => simp at hChk
  | cons op0 opsTail =>
      cases op0 with
      | pure pop0 args0 =>
          cases pop0 with
          | symAddr sym symAddend =>
              cases args0 with
              | cons _ _ => simp at hChk
              | nil =>
                  dsimp only at hChk
                  cases hFind : hints.dataRefs.find? (fun d =>
                      (d.sym == sym) && (d.symAddend == symAddend) &&
                      (d.target == r.target) && (d.addend == r.addend)) with
                  | none => simp only [hFind] at hChk; cases hChk
                  | some desc =>
                      simp only [hFind] at hChk
                      cases hOps : standaloneRelocOps? atom cc off r sym symAddend st with
                      | none => simp only [hOps] at hChk; cases hChk
                      | some pOps =>
                          rcases pOps with ⟨expected, st1⟩
                          simp only [hOps] at hChk
                          cases hStrip : stripArm64OpsPrefix expected
                              (.pure (.symAddr sym symAddend) [] :: opsTail) with
                          | none => simp only [hStrip] at hChk; cases hChk
                          | some rest1 =>
                              simp only [hStrip, Option.some.injEq, Prod.mk.injEq] at hChk
                              rcases hChk with ⟨rfl, rfl⟩
                              have hRemEq := stripArm64OpsPrefix_sound hStrip
                              have hMatched : matchAtomDataOrSymRef
                                  { hints with syms := [], gotPairs := [] }
                                  sym symAddend r.target r.addend = true := by
                                have hMem := List.mem_of_find?_eq_some hFind
                                have hPred := List.find?_some hFind
                                have hAny : (hints.dataRefs.any fun d =>
                                    (d.sym == sym) && (d.symAddend == symAddend) &&
                                    (d.target == r.target) && (d.addend == r.addend)) = true :=
                                  List.any_eq_true.mpr ⟨desc, hMem, hPred⟩
                                simp only [matchAtomDataOrSymRef, hAny, Bool.true_or]
                              unfold standaloneRelocOps? at hOps
                              have hNotAdd : (r.kind == .addLo12) = false := by
                                cases hK : r.kind <;> simp [isStandaloneSimdLdst, hK] at hSimd ⊢
                              cases hStand : isStandaloneRelocOffset atom off with
                              | false => simp [hStand, hNotAdd] at hOps
                              | true =>
                                  simp only [hStand, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOps
                                  have hKindCases : r.kind = .ldst64Lo12 ∨ r.kind = .ldst128Lo12 := by
                                    cases hK : r.kind <;> simp [isStandaloneSimdLdst, hK] at hSimd ⊢
                                  generalize hw0 : word32OfBytesLE atom.bytes off = w0 at hSimd hOps
                                  rcases hKindCases with hK | hK
                                  · simp only [isStandaloneSimdLdst, hK, Bool.or_eq_true, beq_iff_eq] at hSimd
                                    simp only [hK] at hOps
                                    cases hGprRn : arm64GprLoc? (Reg.fromSPBits (w0.extractLsb' 5 5)) with
                                    | none => simp only [hGprRn] at hOps; cases hOps
                                    | some rnLoc =>
                                        simp only [hGprRn] at hOps
                                        cases hLuRn : arm64Lookup st.locMap rnLoc with
                                        | none => simp only [hLuRn] at hOps; cases hOps
                                        | some rnVar =>
                                            simp only [hLuRn] at hOps
                                            rcases hSimd with hwD | hwD
                                            · have hNe1 : (w0 &&& 0xffc00000#32 == 0xf9400000#32) = false := by
                                                rw [hwD]; decide
                                              have hNe2 : (w0 &&& 0xffc00000#32 == 0xf9000000#32) = false := by
                                                rw [hwD]; decide
                                              have hEqD : (w0 &&& 0xffc00000#32 == 0xfd400000#32) = true :=
                                                beq_iff_eq.mpr hwD
                                              simp only [hNe1, hNe2, hEqD, Bool.false_eq_true, ↓reduceIte] at hOps
                                              cases hVW : checkVRegWriteUpdate cc st (w0.extractLsb' 0 5)
                                                  (LocMap.shift st.locMap 6) 0 with
                                              | none => simp only [hVW] at hOps; cases hOps
                                              | some lm' =>
                                                  simp only [hVW, Option.some.injEq, Prod.mk.injEq] at hOps
                                                  rcases hOps with ⟨rfl, rfl⟩
                                                  have hTailEq : opsTail =
                                                      ([.pure (.const .w64 0xfff#64) [],
                                                        .pure (.bin .and .w64) [1, 0],
                                                        .pure (.bin .add .w64) [rnVar + 3, 0]] ++
                                                       [.load .w64 0, .isaRaw 0x103 [0]]) ++ rest1 := by
                                                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hRemEq
                                                    exact hRemEq.2
                                                  unfold checkArm64AtomLdstLo12Ext
                                                  simp only [hRel, hK, isLdstLo12RelocKind, hStand,
                                                    Bool.and_self, ↓reduceIte, Bool.false_eq_true,
                                                    hMatched, hw0, ldstLo12DecodeTemplate, hNe1, hNe2, hEqD,
                                                    hGprRn, hLuRn, ldstLo12TailCheck, simdMemW, v128FromRawId?,
                                                    hVW, Option.map_some, hTailEq, atomMatchOpsPrefix_append_self]
                                                  rfl
                                            · have hNe1 : (w0 &&& 0xffc00000#32 == 0xf9400000#32) = false := by
                                                rw [hwD]; decide
                                              have hNe2 : (w0 &&& 0xffc00000#32 == 0xf9000000#32) = false := by
                                                rw [hwD]; decide
                                              have hNe3 : (w0 &&& 0xffc00000#32 == 0xfd400000#32) = false := by
                                                rw [hwD]; decide
                                              have hEqD : (w0 &&& 0xffc00000#32 == 0xfd000000#32) = true :=
                                                beq_iff_eq.mpr hwD
                                              simp only [hNe1, hNe2, hNe3, hEqD, Bool.false_eq_true, ↓reduceIte] at hOps
                                              cases hLuV : @LocMap.lookup Arm64Loc arm64LocDecEq
                                                  (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg (w0.extractLsb' 0 5)) with
                                              | none => simp only [hLuV] at hOps; cases hOps
                                              | some vVar =>
                                                  simp only [hLuV, Option.some.injEq, Prod.mk.injEq] at hOps
                                                  rcases hOps with ⟨rfl, rfl⟩
                                                  have hTailEq : opsTail =
                                                      ([.pure (.const .w64 0xfff#64) [],
                                                        .pure (.bin .and .w64) [1, 0],
                                                        .pure (.bin .add .w64) [rnVar + 3, 0]] ++
                                                       [.isaRaw 0x107 [vVar], .store .w64 1 0]) ++ rest1 := by
                                                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hRemEq
                                                    exact hRemEq.2
                                                  unfold checkArm64AtomLdstLo12Ext
                                                  simp only [hRel, hK, isLdstLo12RelocKind, hStand,
                                                    Bool.and_self, ↓reduceIte, Bool.false_eq_true,
                                                    hMatched, hw0, ldstLo12DecodeTemplate, hNe1, hNe2, hNe3, hEqD,
                                                    hGprRn, hLuRn, ldstLo12TailCheck, simdMemW, v128ToRawId?,
                                                    hLuV, hTailEq, atomMatchOpsPrefix_append_self, Option.map_some]
                                                  rfl
                                  · simp only [isStandaloneSimdLdst, hK, Bool.or_eq_true, beq_iff_eq] at hSimd
                                    simp only [hK] at hOps
                                    cases hGprRn : arm64GprLoc? (Reg.fromSPBits (w0.extractLsb' 5 5)) with
                                    | none => simp only [hGprRn] at hOps; cases hOps
                                    | some rnLoc =>
                                        simp only [hGprRn] at hOps
                                        cases hLuRn : arm64Lookup st.locMap rnLoc with
                                        | none => simp only [hLuRn] at hOps; cases hOps
                                        | some rnVar =>
                                            simp only [hLuRn] at hOps
                                            rcases hSimd with hwQ | hwQ
                                            · have hEqQ : (w0 &&& 0xffc00000#32 == 0x3dc00000#32) = true :=
                                                beq_iff_eq.mpr hwQ
                                              simp only [hEqQ, ↓reduceIte] at hOps
                                              cases hVW : checkVRegWriteUpdate cc st (w0.extractLsb' 0 5)
                                                  (LocMap.shift st.locMap 5) 0 with
                                              | none => simp only [hVW] at hOps; cases hOps
                                              | some lm' =>
                                                  simp only [hVW, Option.some.injEq, Prod.mk.injEq] at hOps
                                                  rcases hOps with ⟨rfl, rfl⟩
                                                  have hTailEq : opsTail =
                                                      ([.pure (.const .w64 0xfff#64) [],
                                                        .pure (.bin .and .w64) [1, 0],
                                                        .pure (.bin .add .w64) [rnVar + 3, 0]] ++
                                                       [.load .w128 0]) ++ rest1 := by
                                                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hRemEq
                                                    exact hRemEq.2
                                                  unfold checkArm64AtomLdstLo12Ext
                                                  simp only [hRel, hK, isLdstLo12RelocKind, hStand,
                                                    Bool.and_self, ↓reduceIte,
                                                    hMatched, hw0, ldstLo12DecodeTemplate, hEqQ,
                                                    hGprRn, hLuRn, ldstLo12TailCheck, simdMemW, v128FromRawId?,
                                                    hVW, Option.map_some, hTailEq, atomMatchOpsPrefix_append_self]
                                                  rfl
                                            · have hNeQ : (w0 &&& 0xffc00000#32 == 0x3dc00000#32) = false := by
                                                rw [hwQ]; decide
                                              have hEqQ : (w0 &&& 0xffc00000#32 == 0x3d800000#32) = true :=
                                                beq_iff_eq.mpr hwQ
                                              simp only [hNeQ, hEqQ, Bool.false_eq_true, ↓reduceIte] at hOps
                                              cases hLuV : @LocMap.lookup Arm64Loc arm64LocDecEq
                                                  (LocMap.shift st.locMap 4) (Arm64Loc.ofVReg (w0.extractLsb' 0 5)) with
                                              | none => simp only [hLuV] at hOps; cases hOps
                                              | some vVar =>
                                                  simp only [hLuV, Option.some.injEq, Prod.mk.injEq] at hOps
                                                  rcases hOps with ⟨rfl, rfl⟩
                                                  have hTailEq : opsTail =
                                                      ([.pure (.const .w64 0xfff#64) [],
                                                        .pure (.bin .and .w64) [1, 0],
                                                        .pure (.bin .add .w64) [rnVar + 3, 0]] ++
                                                       [.store .w128 0 vVar]) ++ rest1 := by
                                                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hRemEq
                                                    exact hRemEq.2
                                                  unfold checkArm64AtomLdstLo12Ext
                                                  simp only [hRel, hK, isLdstLo12RelocKind, hStand,
                                                    Bool.and_self, ↓reduceIte, Bool.false_eq_true,
                                                    hMatched, hw0, ldstLo12DecodeTemplate, hNeQ, hEqQ,
                                                    hGprRn, hLuRn, ldstLo12TailCheck, simdMemW, v128ToRawId?,
                                                    hLuV, hTailEq, atomMatchOpsPrefix_append_self, Option.map_some]
                                                  rfl
          | _ => simp at hChk
      | _ => simp at hChk


end -- public section

end ProofLib.Arm64.V4
