/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.F128.Extend
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigDefs

import ProofLib.Arm64.ABI.RodataReloc
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.ZigSnprintfPopArgV4

/-!
# Verified `pop_arg` Leaf for Zig 0.17.1 / Musl 1.2.5 `snprintf`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigPopArg`)

ProofLib V5 (`MidProg`) machine-code verification of Zig 0.17.1 / musl 1.2.5 `pop_arg(arg, st, ap)`
(`zigPopArgAtom`, `146` insns, `32` B frame + `32` B `__extenddftf2` on `double`) across:
- all 16 integer/pointer state codes `st ∈ [9..24]` on both integer-only `VaListOwn`
  (`zig_pop_arg_ok`) and FP-capable `VaFpOwn` (`zig_pop_arg_fp_int_ok`);
- `double` (`st = 25`, calling `__extenddftf2`, `zig_pop_arg_dbl_ok`);
- `long double` (`st = 26`, 16-byte load from VR save area or 16B-aligned stack,
  `zig_pop_arg_ldbl_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure (f64ToF128)
open VerifiedLibraries.Musl.F128 (extenddftf2Spec)
open VerifiedLibraries.Musl.Generated.ZigSnprintfPopArgV4

/-! ## Private Bit-Width Split & `va_list` Arithmetic Helpers -/

private theorem veneers_of_none {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {atom : CodeAtom} (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hven)

private theorem extractLsb'_trunc {w k m : Nat} (v : BitVec w) (s : Nat) (h : s + m ≤ k) :
    BitVec.extractLsb' s m (v.truncate k) = BitVec.extractLsb' s m v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    (by omega : s + i < k)]

private theorem extractLsb'_shr_trunc {w k m : Nat} (v : BitVec w) (sh s : Nat) (h : s + m ≤ k) :
    BitVec.extractLsb' s m ((v >>> sh).truncate k) = BitVec.extractLsb' (sh + s) m v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, (by omega : s + i < k)]
  congr 1; omega

private theorem leBytes64_split_w32 (v : BitVec 64) :
    leBytes64 v = leBytes32 (v.truncate 32) ++ leBytes32 ((v >>> 32).truncate 32) := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨(extractLsb'_trunc v 0 (by omega)).symm, (extractLsb'_trunc v 8 (by omega)).symm,
    (extractLsb'_trunc v 16 (by omega)).symm, (extractLsb'_trunc v 24 (by omega)).symm,
    (extractLsb'_shr_trunc v 32 0 (by omega)).symm, (extractLsb'_shr_trunc v 32 8 (by omega)).symm,
    (extractLsb'_shr_trunc v 32 16 (by omega)).symm, (extractLsb'_shr_trunc v 32 24 (by omega)).symm⟩

private theorem leBytes64_split_w16 (v : BitVec 64) :
    leBytes64 v = leBytes16 (v.truncate 16) ++ (leBytes64 v).drop 2 := by
  simp only [leBytes64, leBytes16, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨(extractLsb'_trunc v 0 (by omega)).symm, (extractLsb'_trunc v 8 (by omega)).symm⟩

private theorem leBytes64_split_w8 (v : BitVec 64) :
    leBytes64 v = [v.truncate 8] ++ (leBytes64 v).drop 1 := by
  simp only [leBytes64, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Nat.zero_add]

private theorem ptsToU64_expose_w32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v ⊢
      ptsToU32 addr dq (v.truncate 32) ∗
      (ptsToU32 addr dq (v.truncate 32) -∗ ptsToU64 addr dq v) := by
  unfold ptsToU64 ptsToU32
  rw [leBytes64_split_w32 v, ptsTo_append (by simp [leBytes32])]
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

private theorem ptsToU64_expose_w16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v ⊢
      ptsToU16 addr dq (v.truncate 16) ∗
      (ptsToU16 addr dq (v.truncate 16) -∗ ptsToU64 addr dq v) := by
  unfold ptsToU64 ptsToU16
  rw [leBytes64_split_w16 v, ptsTo_append (by simp [leBytes64, leBytes16])]
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

private theorem ptsToU64_expose_w8 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v ⊢
      ptsTo addr dq [v.truncate 8] ∗
      (ptsTo addr dq [v.truncate 8] -∗ ptsToU64 addr dq v) := by
  unfold ptsToU64
  rw [leBytes64_split_w8 v, ptsTo_append (by simp [leBytes64])]
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

private theorem grOffs_tbz31_false {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (((-BitVec.ofNat 32 (8 * k)).signExtend 64 &&& 2147483648#64) == 0#64) = false := by
  have : ∀ j : Fin 8,
      (((-BitVec.ofNat 32 (8 * (j.1 + 1))).signExtend 64 &&& 2147483648#64) == 0#64) = false := by
    decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem grOffs_add8_eq {k : Nat} (hk1 : 1 ≤ k) :
    -BitVec.ofNat 32 (8 * k) + 8#32 = -BitVec.ofNat 32 (8 * (k - 1)) := by
  have hk : 8 * k = 8 * (k - 1) + 8 := by omega
  rw [hk, BitVec.ofNat_add]
  bv_omega

private theorem grOffs_sext_trunc32 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ((-BitVec.ofNat 32 (8 * k)).signExtend 64).truncate 32 = -BitVec.ofNat 32 (8 * k) := by
  have : ∀ j : Fin 8,
      ((-BitVec.ofNat 32 (8 * (j.1 + 1))).signExtend 64).truncate 32 =
        -BitVec.ofNat 32 (8 * (j.1 + 1)) := by decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem grOffs_cmn8_hi_false {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    let g := -BitVec.ofNat 32 (8 * k)
    (evalOvfPred OvfPred.addU W.w32 g 8#32 && (g + 8#32 != 0#32)) = false := by
  have : ∀ j : Fin 8,
      let g := -BitVec.ofNat 32 (8 * (j.1 + 1))
      (evalOvfPred OvfPred.addU W.w32 g 8#32 && (g + 8#32 != 0#32)) = false := by decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem grTop_add_sext_grOffs (grTop : BitVec 64) {gprLen idx : Nat}
    (hLen : gprLen ≤ 8) (hIdx : idx < gprLen) :
    grTop + (-BitVec.ofNat 32 (8 * (gprLen - idx))).signExtend 64 =
      grTop - BitVec.ofNat 64 (8 * gprLen) + BitVec.ofNat 64 (8 * idx) := by
  have hk1 : 1 ≤ gprLen - idx := by omega
  have hSext : (-BitVec.ofNat 32 (8 * (gprLen - idx))).signExtend 64 =
      -BitVec.ofNat 64 (8 * (gprLen - idx)) := by
    have : ∀ j : Fin 8, (-BitVec.ofNat 32 (8 * (j.1 + 1))).signExtend 64 =
        -BitVec.ofNat 64 (8 * (j.1 + 1)) := by decide
    have h := this ⟨gprLen - idx - 1, by omega⟩
    rwa [Nat.sub_add_cancel hk1] at h
  rw [hSext]
  have hMul : 8 * gprLen = 8 * idx + 8 * (gprLen - idx) := by omega
  rw [hMul, BitVec.ofNat_add]
  bv_omega

private theorem stackPtr_add8_eq (stackBase : BitVec 64) {gprLen idx : Nat} (hGe : gprLen ≤ idx) :
    (if idx ≤ gprLen then stackBase else stackBase + BitVec.ofNat 64 (8 * (idx - gprLen))) + 8#64 =
      stackBase + BitVec.ofNat 64 (8 * (idx + 1 - gprLen)) := by
  have hSub : 8 * (idx + 1 - gprLen) = 8 * (idx - gprLen) + 8 := by omega
  by_cases hEq : idx = gprLen
  · subst hEq
    simp only [Nat.le_refl, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_one]
  · have hNotLe : ¬ idx ≤ gprLen := by omega
    simp only [hNotLe, ↓reduceIte]
    rw [hSub, BitVec.ofNat_add, BitVec.add_assoc]

private theorem popArgTab_slice :
    ∀ j : Fin 18,
      AtomSep.Pure.readSlice zigPopArgTabAtom.bytes j.1 1 =
      [zigPopArgTabAtom.bytes[j.1]'(by
        have : zigPopArgTabAtom.bytes.length = 18 := rfl
        omega)] := by
  decide

private theorem popArg_tab_byte (pl : LinkPlacement) (off : Nat) (hOff : off < 18) :
    RODataAtomLoaded zigPopArgTabAtom pl ⊢
      ptsTo (pl.atomAddr zigPopArgTabAtom.id + BitVec.ofNat 64 off) .discarded
        [zigPopArgTabAtom.bytes[off]'(by
          have : zigPopArgTabAtom.bytes.length = 18 := rfl
          omega)] := by
  have hBnd : off + 1 ≤ zigPopArgTabAtom.size := by
    change off + 1 ≤ 18; omega
  have h := roDataAtomLoaded_extract_subslice zigPopArgTabAtom pl off 1 (by decide) hBnd
  have hReal : realizeRODataBytes zigPopArgTabAtom pl = zigPopArgTabAtom.bytes := by
    change AtomSep.ObjLink.concatByteChunks
      (AtomSep.ObjLink.roDataChunks zigPopArgTabAtom pl 0 []) = zigPopArgTabAtom.bytes
    rfl
  rw [hReal, popArgTab_slice ⟨off, hOff⟩] at h
  exact h

private theorem vrOffs_tbz31_false {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (((-BitVec.ofNat 32 (16 * k)).signExtend 64 &&& 2147483648#64) == 0#64) = false := by
  have : ∀ j : Fin 8,
      (((-BitVec.ofNat 32 (16 * (j.1 + 1))).signExtend 64 &&& 2147483648#64) == 0#64) = false := by
    decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem vrOffs_add16_eq {k : Nat} (hk1 : 1 ≤ k) :
    -BitVec.ofNat 32 (16 * k) + 16#32 = -BitVec.ofNat 32 (16 * (k - 1)) := by
  have hk : 16 * k = 16 * (k - 1) + 16 := by omega
  rw [hk, BitVec.ofNat_add]
  bv_omega

private theorem vrOffs_sext_trunc32 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ((-BitVec.ofNat 32 (16 * k)).signExtend 64).truncate 32 = -BitVec.ofNat 32 (16 * k) := by
  have : ∀ j : Fin 8,
      ((-BitVec.ofNat 32 (16 * (j.1 + 1))).signExtend 64).truncate 32 =
        -BitVec.ofNat 32 (16 * (j.1 + 1)) := by decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem vrOffs_cmn16_hi_false {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    let g := -BitVec.ofNat 32 (16 * k)
    (evalOvfPred OvfPred.addU W.w32 g 16#32 && (g + 16#32 != 0#32)) = false := by
  have : ∀ j : Fin 8,
      let g := -BitVec.ofNat 32 (16 * (j.1 + 1))
      (evalOvfPred OvfPred.addU W.w32 g 16#32 && (g + 16#32 != 0#32)) = false := by decide
  have h := this ⟨k - 1, by omega⟩
  rwa [Nat.sub_add_cancel hk1] at h

private theorem vrTop_add_sext_vrOffs (vrTop : BitVec 64) {vrLen idx : Nat}
    (hLen : vrLen ≤ 8) (hIdx : idx < vrLen) :
    vrTop + (-BitVec.ofNat 32 (16 * (vrLen - idx))).signExtend 64 =
      vrTop - BitVec.ofNat 64 (16 * vrLen) + BitVec.ofNat 64 (16 * idx) := by
  have hk1 : 1 ≤ vrLen - idx := by omega
  have hSext : (-BitVec.ofNat 32 (16 * (vrLen - idx))).signExtend 64 =
      -BitVec.ofNat 64 (16 * (vrLen - idx)) := by
    have : ∀ j : Fin 8, (-BitVec.ofNat 32 (16 * (j.1 + 1))).signExtend 64 =
        -BitVec.ofNat 64 (16 * (j.1 + 1)) := by decide
    have h := this ⟨vrLen - idx - 1, by omega⟩
    rwa [Nat.sub_add_cancel hk1] at h
  rw [hSext]
  have hMul : 16 * vrLen = 16 * idx + 16 * (vrLen - idx) := by omega
  rw [hMul, BitVec.ofNat_add]
  bv_omega

private theorem stackPtr_align16_eq {addr : BitVec 64} (hAlign : addr &&& 15#64 = 0#64) :
    (addr + 15#64) &&& 0xfffffffffffffff0#64 = addr := by
  have hMod : addr.toNat % 16 = 0 := by
    have h := congrArg BitVec.toNat hAlign
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h
    have h4 : 15 % 2 ^ 64 = 2 ^ 4 - 1 := by decide
    rw [h4, Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  have hNoOvf : addr.toNat + 15 < 2 ^ 64 := by
    have hLt := addr.isLt
    omega
  have hDiv16 : (addr.toNat + 15) / 16 = addr.toNat / 16 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  simp only [BitVec.getLsbD]
  have hAddNat : (addr + 15#64).toNat = addr.toNat + 15 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hAddNat]
  by_cases hi4 : i < 4
  · have hMask0 : (0xfffffffffffffff0#64).toNat.testBit i = false := by
      have : ∀ j : Fin 4, (0xfffffffffffffff0#64).toNat.testBit j.1 = false := by decide
      exact this ⟨i, hi4⟩
    have hAddr0 : addr.toNat.testBit i = false := by
      have hMul : addr.toNat = (addr.toNat / 16) * 2 ^ 4 := by omega
      rw [hMul, Nat.testBit_mul_two_pow]
      simp [show ¬ (4 ≤ i) by omega]
    rw [hMask0, Bool.and_false, hAddr0]
  · have hMask1 : (0xfffffffffffffff0#64).toNat.testBit i = true := by
      have : ∀ j : Fin 60, (0xfffffffffffffff0#64).toNat.testBit (j.1 + 4) = true := by decide
      have h := this ⟨i - 4, by omega⟩
      rwa [Nat.sub_add_cancel (by omega : 4 ≤ i)] at h
    rw [hMask1, Bool.and_true]
    have h1 : (addr.toNat + 15).testBit i = ((addr.toNat + 15) / 2 ^ 4).testBit (i - 4) := by
      rw [Nat.testBit_div_two_pow, show i - 4 + 4 = i by omega]
    have h2 : addr.toNat.testBit i = (addr.toNat / 2 ^ 4).testBit (i - 4) := by
      rw [Nat.testBit_div_two_pow, show i - 4 + 4 = i by omega]
    rw [h1, h2]
    change ((addr.toNat + 15) / 16).testBit (i - 4) = (addr.toNat / 16).testBit (i - 4)
    rw [hDiv16]

private theorem stackBase_add8_add8 (stackBase : BitVec 64) (stkIdx : Nat) :
    stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64 =
      stackBase + BitVec.ofNat 64 (8 * (stkIdx + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h8 : 8 * stkIdx + 8 = 8 * (stkIdx + 1) := by omega
  rw [← Nat.add_mod, h8]

private theorem stackBase_add8_add16 (stackBase : BitVec 64) (stkIdx : Nat) :
    stackBase + BitVec.ofNat 64 (8 * stkIdx) + 16#64 =
      stackBase + BitVec.ofNat 64 (8 * (stkIdx + 2)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h16 : 8 * stkIdx + 16 = 8 * (stkIdx + 2) := by omega
  rw [← Nat.add_mod, h16]

private theorem zext64_trunc64_v128 (d : BitVec 64) :
    (d.zeroExtend 128).truncate 64 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, (by omega : i < 128)]

/-! ## Shared Arm Dispatcher & Per-Width Arm Lemmas -/

/-- Uniform post-switch WP shape shared by all 7 integer/pointer arms of `zigPopArg_l2`. -/
private def popArgArmWp (prog : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (fnPost : List Val → SepProp)
    (a ap : BitVec 64) (armBlk stkBlk gprBlk : BlockId) : SepProp :=
  wpOps (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
    [Op.load MemW.w32 0, Op.pure (CorePureOp.sext W.w32 W.w64) [0],
     Op.pure (CorePureOp.const W.w64 2147483648#64) [],
     Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0],
     Op.pure (CorePureOp.const W.w64 0#64) [],
     Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [1, 0]]
    [Val.int W.w64 (ap + 24#64), Val.int W.w64 24#64, Val.int W.w64 a, Val.int W.w64 ap]
    fun env' =>
    wpTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext armBlk
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } zigPopArg_l2 ab fnPost fnPost (fun o _ => onExit o))
      fnPost fnPost (Term.condBr 0 stkBlk [9, 8] gprBlk [9, 4, 8]) env'

/-- Uniform GPR-or-stack `va_list` dispatcher interface shared between `VaListOwn` and `VaFpOwn`. -/
private abbrev PopArgIntDispatcher (prog : MidProg) (ext : Arm64EnvCtx)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (fnPost : List Val → SepProp) (a ap grTop : BitVec 64) (dq : Dfrac)
    (v : BitVec 64) (vaPre vaPost : SepProp) : Prop :=
  ∀ (res : BitVec 64) (armBlk stkBlk gprBlk : BlockId),
    ((ptsToU64 a .full res ∗ vaPost) ⊢ fnPost []) →
    (∀ (k : Nat) (slotAddr : BitVec 64) (R : SepProp),
      1 ≤ k → k ≤ 8 →
      grTop + (-BitVec.ofNat 32 (8 * k)).signExtend 64 = slotAddr →
      ((ptsToU64 a .full res ∗ ptsToU64 (ap + 8#64) .full grTop ∗
        ptsToU32 (ap + 24#64) .full (-BitVec.ofNat 32 (8 * k) + 8#32) ∗
        ptsToU64 slotAddr dq v ∗ R) ⊢ fnPost []) →
      (ptsToUninit a 8 ∗ ptsToU64 (ap + 8#64) .full grTop ∗
       ptsToU32 (ap + 24#64) .full (-BitVec.ofNat 32 (8 * k)) ∗
       ptsToU64 slotAddr dq v ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } zigPopArg_l2 ab fnPost fnPost (fun o _ => onExit o) gprBlk
        [Val.int .w64 ap, Val.int .w64 ((-BitVec.ofNat 32 (8 * k)).signExtend 64), Val.int .w64 a]) →
    (∀ (slotAddr : BitVec 64) (R : SepProp),
      ((ptsToU64 a .full res ∗ ptsToU64 ap .full (slotAddr + 8#64) ∗
        ptsToU64 slotAddr dq v ∗ R) ⊢ fnPost []) →
      (ptsToUninit a 8 ∗ ptsToU64 ap .full slotAddr ∗
       ptsToU64 slotAddr dq v ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } zigPopArg_l2 ab fnPost fnPost (fun o _ => onExit o) stkBlk
        [Val.int .w64 ap, Val.int .w64 a]) →
    (ptsToUninit a 8 ∗ vaPre) ⊢ popArgArmWp prog ext onExit ab fnPost a ap armBlk stkBlk gprBlk

/-- Clean shared dispatcher parameterized by two small GPR/stack block-continuation obligations. -/
private theorem popArg_arm_core {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {fnPost : List Val → SepProp}
    {a ap grTop stackBase : BitVec 64} {dq : Dfrac}
    {gprSlots stackSlots : List (BitVec 64)} {idx : Nat}
    (hIdx : idx < (gprSlots ++ stackSlots).length) :
    PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq
      ((gprSlots ++ stackSlots)[idx])
      (VaListOwn ap dq grTop stackBase gprSlots stackSlots idx)
      (VaListOwn ap dq grTop stackBase gprSlots stackSlots (idx + 1)) := by
  intro res armBlk stkBlk gprBlk hPost hGprArm hStkArm
  dsimp only [popArgArmWp]
  unfold VaListOwn VaListCursor VaListBacking
  ipm enter as [hArg, ⟨vrTop, ⟨vrOffs, [[pure hGprLe, hApStk, hApGr, hApVr, hApGrOffs, hApVrOffs],
    [pure _, hGprList, hStkList]]⟩⟩]
  ipm exit
  let v := (gprSlots ++ stackSlots)[idx]
  by_cases hGpr : idx < gprSlots.length
  · have hIdxLe : idx ≤ gprSlots.length := Nat.le_of_lt hGpr
    have hIdx1Le : idx + 1 ≤ gprSlots.length := hGpr
    simp only [hIdxLe, ↓reduceIte]
    have hRem1 : 1 ≤ gprSlots.length - idx := by omega
    have hRem8 : gprSlots.length - idx ≤ 8 := by omega
    prog_steps
    simp only [grOffs_tbz31_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
    have hV : gprSlots[idx]'hGpr = v := (List.getElem_append_left hGpr).symm
    have hFocus := ptsToU64List_focus (base := grTop - BitVec.ofNat 64 (8 * gprSlots.length))
      (dq := dq) gprSlots idx hGpr
    rw [hV] at hFocus
    let slotAddr := grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * idx)
    have hSlotEq := grTop_add_sext_grOffs grTop hGprLe hGpr
    have hAdd8 : -BitVec.ofNat 32 (8 * (gprSlots.length - idx)) + 8#32 =
        -BitVec.ofNat 32 (8 * (gprSlots.length - (idx + 1))) := by
      have h := grOffs_add8_eq hRem1
      rwa [Nat.sub_sub] at h
    let R := ptsToU64 ap .full stackBase ∗ ptsToU64 (ap + 16#64) .full vrTop ∗
      ptsToU32 (ap + 28#64) .full vrOffs ∗
      (ptsToU64 slotAddr dq v -∗ ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots) ∗
      ptsToU64List stackBase dq stackSlots
    refine Entails.trans ?_ (hGprArm (gprSlots.length - idx) slotAddr R hRem1 hRem8 hSlotEq ?_)
    · refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by dsimp only [R]; sep_perm))
    · dsimp only [R]
      rw [hAdd8]
      refine Entails.trans ?_ hPost
      unfold VaListOwn VaListCursor VaListBacking
      simp only [hIdx1Le, ↓reduceIte]
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ vrTop))
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ vrOffs))
      have hRest : (ptsToU64 slotAddr dq v ∗
          (ptsToU64 slotAddr dq v -∗ ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots)) ⊢
          ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots := by
        rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _))
          (Entails.trans (by sep_perm)
            (sepConj_mono (Entails.refl _)
              (sepConj_mono (pure_sepConj_intro_left hGprLe (Entails.refl _))
                (pure_sepConj_intro_left hGprLe (Entails.refl _))))))
  · have hGe : gprSlots.length ≤ idx := Nat.le_of_not_lt hGpr
    have hNotIdx1Le : ¬ idx + 1 ≤ gprSlots.length := by omega
    have hGrOffs0 : (if idx ≤ gprSlots.length then -BitVec.ofNat 32 (8 * (gprSlots.length - idx))
        else 0#32) = 0#32 := by
      by_cases hEq : idx = gprSlots.length
      · subst hEq; simp
      · have hNot : ¬ idx ≤ gprSlots.length := by omega
        simp [hNot]
    rw [hGrOffs0]
    prog_steps
    have hStkIdx : idx - gprSlots.length < stackSlots.length := by
      rw [List.length_append] at hIdx; omega
    have hV : stackSlots[idx - gprSlots.length]'hStkIdx = v := (List.getElem_append_right hGe).symm
    have hFocus := ptsToU64List_focus (base := stackBase) (dq := dq) stackSlots
      (idx - gprSlots.length) hStkIdx
    rw [hV] at hFocus
    let slotAddr :=
      if idx ≤ gprSlots.length then stackBase
      else stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length))
    have hSlotEq : stackBase + BitVec.ofNat 64 (8 * (idx - gprSlots.length)) = slotAddr := by
      dsimp only [slotAddr]
      by_cases hEq : idx = gprSlots.length
      · subst hEq; simp
      · have hNot : ¬ idx ≤ gprSlots.length := by omega
        simp [hNot]
    rw [hSlotEq] at hFocus
    let R := ptsToU64 (ap + 8#64) .full grTop ∗ ptsToU64 (ap + 16#64) .full vrTop ∗
      ptsToU32 (ap + 24#64) .full 0#32 ∗ ptsToU32 (ap + 28#64) .full vrOffs ∗
      ptsToU64List (grTop - BitVec.ofNat 64 (8 * gprSlots.length)) dq gprSlots ∗
      (ptsToU64 slotAddr dq v -∗ ptsToU64List stackBase dq stackSlots)
    refine Entails.trans ?_ (hStkArm slotAddr R ?_)
    · refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hFocus (Entails.refl _)) (by dsimp only [R]; sep_perm))
    · dsimp only [R]
      rw [stackPtr_add8_eq stackBase hGe]
      refine Entails.trans ?_ hPost
      unfold VaListOwn VaListCursor VaListBacking
      simp only [hNotIdx1Le, ↓reduceIte]
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ vrTop))
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepExists_intro _ vrOffs))
      have hRest : (ptsToU64 slotAddr dq v ∗
          (ptsToU64 slotAddr dq v -∗ ptsToU64List stackBase dq stackSlots)) ⊢
          ptsToU64List stackBase dq stackSlots := by
        rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _))
          (Entails.trans (by sep_perm)
            (sepConj_mono (Entails.refl _)
              (sepConj_mono (pure_sepConj_intro_left hGprLe (Entails.refl _))
                (pure_sepConj_intro_left hGprLe (Entails.refl _))))))

/-- FP-capable `VaFpOwn` GPR-or-stack dispatcher for all 16 integer/pointer state codes. -/
private theorem popArg_fp_arm_core {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {fnPost : List Val → SepProp}
    {a ap grTop vrTop stackBase : BitVec 64} {dq : Dfrac}
    {gprSlots : List (BitVec 64)} {vrSlots : List (BitVec 128)} {stackSlots : List (BitVec 64)}
    {grIdx vrIdx stkIdx : Nat}
    (hHas : VaFpHasInt gprSlots stackSlots grIdx stkIdx) :
    PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq
      (vaFpIntVal gprSlots stackSlots grIdx stkIdx hHas)
      (VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx)
      (VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots
        (vaFpNextIntGrIdx gprSlots.length grIdx) vrIdx
        (vaFpNextIntStkIdx gprSlots.length grIdx stkIdx)) := by
  intro res armBlk stkBlk gprBlk hPost hGprArm hStkArm
  dsimp only [popArgArmWp]
  by_cases hGpr : grIdx < gprSlots.length
  · have hVal : vaFpIntVal gprSlots stackSlots grIdx stkIdx hHas = gprSlots[grIdx] := by
      unfold vaFpIntVal; simp [hGpr]
    have hNextGr : vaFpNextIntGrIdx gprSlots.length grIdx = grIdx + 1 := by
      unfold vaFpNextIntGrIdx; simp [hGpr]
    have hNextStk : vaFpNextIntStkIdx gprSlots.length grIdx stkIdx = stkIdx := by
      unfold vaFpNextIntStkIdx; simp [hGpr]
    rw [hVal] at hGprArm hStkArm
    rw [hNextGr, hNextStk] at hPost
    have hOpen := vaFpOwn_step_int_gpr ap dq grTop vrTop stackBase
      gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hGpr
    refine Entails.trans (sepConj_mono (Entails.refl _) hOpen) ?_
    refine Entails.trans (by sep_perm :
        (ptsToUninit a 8 ∗ (⌜gprSlots.length ≤ 8 ∧ 1 ≤ gprSlots.length - grIdx ∧
          gprSlots.length - grIdx ≤ 8⌝ ∗ _)) ⊢
        (⌜gprSlots.length ≤ 8 ∧ 1 ≤ gprSlots.length - grIdx ∧
          gprSlots.length - grIdx ≤ 8⌝ ∗ (ptsToUninit a 8 ∗ _))) ?_
    refine pure_sepConj_elim_left fun ⟨hGprLe, hRem1, hRem8⟩ => ?_
    prog_steps
    simp only [grOffs_tbz31_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
    let slotAddr := grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * grIdx)
    let grOffs := -BitVec.ofNat 32 (8 * (gprSlots.length - grIdx))
    let R := ((ptsToU64 (ap + 8#64) .full grTop ∗
        ptsToU32 (ap + 24#64) .full (grOffs + 8#32) ∗
        ptsToU64 slotAddr dq gprSlots[grIdx]) -∗
       VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx)
    have hSlotEq := grTop_add_sext_grOffs grTop hGprLe hGpr
    refine Entails.trans (by dsimp only [R, slotAddr, grOffs]; sep_perm)
      (hGprArm (gprSlots.length - grIdx) slotAddr R hRem1 hRem8 hSlotEq ?_)
    dsimp only [R, slotAddr, grOffs]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 a .full res ∗
          (((ptsToU64 (ap + 8#64) .full grTop ∗
             ptsToU32 (ap + 24#64) .full (-BitVec.ofNat 32 (8 * (gprSlots.length - grIdx)) + 8#32) ∗
             ptsToU64 (grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
               dq gprSlots[grIdx]) -∗
            VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots (grIdx + 1) vrIdx stkIdx) ∗
           (ptsToU64 (ap + 8#64) .full grTop ∗
            ptsToU32 (ap + 24#64) .full (-BitVec.ofNat 32 (8 * (gprSlots.length - grIdx)) + 8#32) ∗
            ptsToU64 (grTop - BitVec.ofNat 64 (8 * gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
              dq gprSlots[grIdx]))) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepImp_mp _ _)) hPost
  · have hStk : stkIdx < stackSlots.length := hHas.resolve_left hGpr
    have hVal : vaFpIntVal gprSlots stackSlots grIdx stkIdx hHas = stackSlots[stkIdx] := by
      unfold vaFpIntVal; simp [hGpr]
    have hNextGr : vaFpNextIntGrIdx gprSlots.length grIdx = grIdx := by
      unfold vaFpNextIntGrIdx; simp [hGpr]
    have hNextStk : vaFpNextIntStkIdx gprSlots.length grIdx stkIdx = stkIdx + 1 := by
      unfold vaFpNextIntStkIdx; simp [hGpr]
    rw [hVal] at hGprArm hStkArm
    rw [hNextGr, hNextStk] at hPost
    have hOpen := vaFpOwn_step_int_stk ap dq grTop vrTop stackBase
      gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hGpr hStk
    refine Entails.trans (sepConj_mono (Entails.refl _) hOpen) ?_
    prog_steps
    let slotAddr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
    let R := ptsToU32 (ap + 24#64) .full 0#32 ∗
      ((ptsToU32 (ap + 24#64) .full 0#32 ∗
        ptsToU64 ap .full (slotAddr + 8#64) ∗
        ptsToU64 slotAddr dq stackSlots[stkIdx]) -∗
       VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1))
    refine Entails.trans (by dsimp only [R, slotAddr]; sep_perm)
      (hStkArm slotAddr R ?_)
    dsimp only [R, slotAddr]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 a .full res ∗
          (((ptsToU32 (ap + 24#64) .full 0#32 ∗
             ptsToU64 ap .full (stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
             ptsToU64 (stackBase + BitVec.ofNat 64 (8 * stkIdx)) dq stackSlots[stkIdx]) -∗
            VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx (stkIdx + 1)) ∗
           (ptsToU32 (ap + 24#64) .full 0#32 ∗
            ptsToU64 ap .full (stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
            ptsToU64 (stackBase + BitVec.ofNat 64 (8 * stkIdx)) dq stackSlots[stkIdx]))) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepImp_mp _ _)) hPost

private theorem popArg_arm_w64 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full v ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 2 5 3 :=
  hCore _ 2 5 3 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE, ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      prog_enter; prog_steps
      dsimp only [Val.encodeLE, ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_s32 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 32).signExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 31 49 32 :=
  hCore _ 31 49 32 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsToU32 slotAddr dq (v.truncate 32) ∗
          (ptsToU32 slotAddr dq (v.truncate 32) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w32 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsToU32 slotAddr dq (v.truncate 32) ∗
          (ptsToU32 slotAddr dq (v.truncate 32) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w32 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_u32 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 32).zeroExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 16 38 17 :=
  hCore _ 16 38 17 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsToU32 slotAddr dq (v.truncate 32) ∗
          (ptsToU32 slotAddr dq (v.truncate 32) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w32 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsToU32 slotAddr dq (v.truncate 32) ∗
          (ptsToU32 slotAddr dq (v.truncate 32) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w32 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_s16 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 16).signExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 19 40 20 :=
  hCore _ 19 40 20 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsToU16 slotAddr dq (v.truncate 16) ∗
          (ptsToU16 slotAddr dq (v.truncate 16) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w16 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsToU16 slotAddr dq (v.truncate 16) ∗
          (ptsToU16 slotAddr dq (v.truncate 16) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w16 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_u16 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 16).zeroExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 28 47 29 :=
  hCore _ 28 47 29 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsToU16 slotAddr dq (v.truncate 16) ∗
          (ptsToU16 slotAddr dq (v.truncate 16) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w16 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsToU16 slotAddr dq (v.truncate 16) ∗
          (ptsToU16 slotAddr dq (v.truncate 16) -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w16 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_s8 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 8).signExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 13 36 14 :=
  hCore _ 13 36 14 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsTo slotAddr dq [v.truncate 8] ∗
          (ptsTo slotAddr dq [v.truncate 8] -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w8 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsTo slotAddr dq [v.truncate 8] ∗
          (ptsTo slotAddr dq [v.truncate 8] -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w8 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_arm_u8 {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hPost : (ptsToU64 a .full ((v.truncate 8).zeroExtend 64) ∗ vaPost) ⊢ fnPost []) :
    (ptsToUninit a 8 ∗ vaPre) ⊢
      popArgArmWp prog ext onExit ab fnPost a ap 22 42 23 :=
  hCore _ 22 42 23 hPost
    (fun k slotAddr R hk1 hk8 hSlot hFin => by
      have hRest : (ptsTo slotAddr dq [v.truncate 8] ∗
          (ptsTo slotAddr dq [v.truncate 8] -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w8 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      rw [grOffs_sext_trunc32 hk1 hk8]
      simp only [grOffs_cmn8_hi_false hk1 hk8, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64, ptsToU32] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)
    (fun slotAddr R hFin => by
      have hRest : (ptsTo slotAddr dq [v.truncate 8] ∗
          (ptsTo slotAddr dq [v.truncate 8] -∗ ptsToU64 slotAddr dq v)) ⊢
          ptsToU64 slotAddr dq v := by rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (ptsToU64_expose_w8 slotAddr dq v) (Entails.refl _)) ?_)
      prog_enter; prog_steps
      dsimp only [Val.encodeLE]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
      dsimp only [ptsToU64] at hFin ⊢
      exact Entails.trans (by sep_perm) hFin)

private theorem popArg_jt_w64 {pl : LinkPlacement} {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hExt0 : ext.symAddr 0 = pl.atomAddr zigPopArgTabAtom.id)
    (hPost : (ptsToU64 a .full v ∗ vaPost) ⊢ fnPost [])
    (k : Nat) (hk : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) :
    (ptsTo (pl.atomAddr zigPopArgTabAtom.id + BitVec.ofNat 64 k) .discarded [0x00#8] ∗
     ptsToUninit a 8 ∗ vaPre) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } zigPopArg_l2 ab fnPost fnPost (fun o _ => onExit o) 1
      [Val.int .w64 a, Val.int .w64 ap, Val.int .w64 (BitVec.ofNat 64 k)] := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (prog_enter; rw [← hExt0]; prog_steps; refine Entails.trans ?_ (popArg_arm_w64 hCore hPost); sep_perm)

private theorem popArg_jt_narrow {pl : LinkPlacement} {prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64} {fnPost : List Val → SepProp}
    {a ap grTop v : BitVec 64} {dq : Dfrac} {vaPre vaPost : SepProp}
    (hCore : PopArgIntDispatcher prog ext onExit ab fnPost a ap grTop dq v vaPre vaPost)
    (hExt0 : ext.symAddr 0 = pl.atomAddr zigPopArgTabAtom.id)
    (st : BitVec 32)
    (hPost : (ptsToU64 a .full (popArgNarrow st v) ∗ vaPost) ⊢ fnPost [])
    (k : Nat) (hStEq : st = BitVec.ofNat 32 (k + 9))
    (hk : k = 1 ∨ k = 2 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) :
    (ptsTo (pl.atomAddr zigPopArgTabAtom.id + BitVec.ofNat 64 k) .discarded
      [zigPopArgTabAtom.bytes[k]'(by
        have hL : zigPopArgTabAtom.bytes.length = 18 := rfl
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)] ∗
     ptsToUninit a 8 ∗ vaPre) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } zigPopArg_l2 ab fnPost fnPost (fun o _ => onExit o) 1
      [Val.int .w64 a, Val.int .w64 ap, Val.int .w64 (BitVec.ofNat 64 k)] := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show zigPopArgTabAtom.bytes[1] = 0x50#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 80#64 <<< 2) = 372#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_s32 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm
  · rw [show zigPopArgTabAtom.bytes[2] = 0x23#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 35#64 <<< 2) = 192#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_u32 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm
  · rw [show zigPopArgTabAtom.bytes[6] = 0x2c#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 44#64 <<< 2) = 228#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_s16 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm
  · rw [show zigPopArgTabAtom.bytes[7] = 0x47#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 71#64 <<< 2) = 336#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_u16 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm
  · rw [show zigPopArgTabAtom.bytes[8] = 0x1a#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 26#64 <<< 2) = 156#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_s8 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm
  · rw [show zigPopArgTabAtom.bytes[9] = 0x35#8 from rfl]
    prog_enter; rw [← hExt0]; prog_steps 3
    rw [BitVec.add_assoc, show (52#64 + 53#64 <<< 2) = 264#64 from rfl, beq_self_eq_true]
    prog_steps
    refine Entails.trans ?_ (popArg_arm_u8 hCore (by rw [hStEq] at hPost; exact hPost)); sep_perm

/-! ## `zig_pop_arg_ok` (`zigPopArgAtom`, `146` insns, `32` B stack) -/

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `pop_arg(arg, st, ap)` across
    all 16 integer/pointer state codes `st ∈ [9..24]`. -/
public theorem zig_pop_arg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPopArgAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPopArgTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPopArgAtom.id off = none)
    (argAddr apAddr grTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots stackSlots : List (BitVec 64)) (idx : Nat) (st : BitVec 32)
    (hIdx : idx < (gprSlots ++ stackSlots).length) :
    AbiCallOk onExit (pl.atomAddr zigPopArgAtom.id) ctx
      (zigPopArgSpec argAddr apAddr grTop stackBase dq gprSlots stackSlots idx st hIdx) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr zigPopArgTabAtom.id
    | 1 => pl.atomAddr zigPopArgAtom.id
    | 2 => pl.symAddr "__extenddftf2"
    | _ => 0#64
  let stackOf : SymId → Nat
    | 1 => 32
    | _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigPopArg_ccTable
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf :=
    arm64ExtSound_empty symAddr zigPopArg_ccTable stackOf
  let prog : MidProg := MidProg.empty.add 1
    { fn := zigPopArg_l2, cc := 0,
      abPred := FrameChunksAbLayout zigPopArg_hints.frameSize zigPopArg_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    (arm64ProgLinked_empty hExtSound).add (by rfl) (fun envCtx hSym hInd hConv hEnv => by
      have hLs := zigPopArg_lowerSoundWith onExit pl ctx envCtx 0
        (fun _ => 0) hCode (veneers_of_none hVen)
        (by intro d _; exact Nat.le_refl 0)
        (by
          intro desc calleeCc sig spec hMem hLk hSig hCall
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_sym_zero]
          exact hEnv 2 1 calleeCc sig spec hLk hSig hCall)
        (by
          intro desc hMem
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSym]
          dsimp only [ext, Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase]
          have hId : zigPopArgTabAtom.id = zigPopArgTabAtomId := rfl
          rw [hId]
          bv_omega)
        (by
          intro desc hMem
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSym]
          dsimp only [ext, Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase]
          bv_omega)
      exact hLs)
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a, s, ap] =>
      ⌜a = argAddr ∧ s.truncate 32 = st ∧ ap = apAddr ∧ 9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
      ptsToUninit argAddr 8 ∗
      VaListOwn apAddr dq grTop stackBase gprSlots stackSlots idx
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [] =>
      ptsToU64 argAddr .full (popArgNarrow st ((gprSlots ++ stackSlots)[idx])) ∗
      VaListOwn apAddr dq grTop stackBase gprSlots stackSlots (idx + 1)
    | _ => ⌜False⌝
  have hSym1 : pl.atomAddr zigPopArgAtom.id = ext.symAddr 1 := rfl
  rw [hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (Nat.le_refl 32) preFn postFn
    (fun rb => by dsimp only [zigPopArgSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigPopArgSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [a, s, ap] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_mono hTab (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜a = argAddr ∧ s.truncate 32 = st ∧ ap = apAddr ∧ 9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
          RODataAtomLoaded zigPopArgTabAtom pl ∗
          ptsToUninit argAddr 8 ∗
          VaListOwn apAddr dq grTop stackBase gprSlots stackSlots idx) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, hSt, rfl, hStLo, hStHi⟩
        prog_inline
        intro ab _
        prog_steps
        rw [hSt]
        let off := st.toNat - 9
        have hOffLt : off < 16 := by omega
        have hSub9 : st - 9#32 = BitVec.ofNat 32 off := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          dsimp only [off]; omega
        have hNotHi : ((17#32).ult (st - 9#32)) = false := by
          rw [hSub9]; simp only [BitVec.ult, BitVec.toNat_ofNat]
          exact decide_eq_false (by dsimp only [off]; omega)
        simp only [hNotHi, Bool.false_eq_true, ↓reduceIte]
        rw [hSub9]
        have hZextOff : (BitVec.ofNat 32 off).zeroExtend 64 = BitVec.ofNat 64 off := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        rw [hZextOff]
        refine Entails.trans (sepConj_mono (popArg_tab_byte pl off (by omega)) (Entails.refl _)) ?_
        have hStOfOff : st = BitVec.ofNat 32 (off + 9) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]
          dsimp only [off]; omega
        let fnPost : List Val → SepProp := fun rets => matchGprList 0 rets (postFn [a, s, ap])
        have hPostId : (ptsToU64 a .full (popArgNarrow st ((gprSlots ++ stackSlots)[idx])) ∗
            VaListOwn ap dq grTop stackBase gprSlots stackSlots (idx + 1)) ⊢ fnPost [] := by
          dsimp only [fnPost, postFn, matchGprList]; exact Entails.refl _
        have hExt0 : ext.symAddr 0 = pl.atomAddr zigPopArgTabAtom.id := rfl
        have hCases :
            (off = 0 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 10 ∨ off = 11 ∨ off = 12 ∨
              off = 13 ∨ off = 14 ∨ off = 15) ∨
            (off = 1 ∨ off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) := by omega
        rcases hCases with hW64 | hNar
        · have hByte0 : zigPopArgTabAtom.bytes[off]'(by
              have : zigPopArgTabAtom.bytes.length = 18 := rfl; omega) = 0x00#8 := by
            rcases hW64 with h | h | h | h | h | h | h | h | h | h <;> (simp only [h]; rfl)
          have hNarrowId : popArgNarrow st ((gprSlots ++ stackSlots)[idx]) =
              (gprSlots ++ stackSlots)[idx] := by
            rw [hStOfOff]
            rcases hW64 with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
          rw [hNarrowId] at hPostId
          rw [hByte0]
          exact popArg_jt_w64 (popArg_arm_core hIdx) hExt0 hPostId off hW64
        · exact popArg_jt_narrow (popArg_arm_core hIdx) hExt0 st hPostId off hStOfOff hNar
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-! ## FP-Capable `pop_arg` Proofs (`zig_pop_arg_fp_int_ok`, `zig_pop_arg_dbl_ok`, `zig_pop_arg_ldbl_ok`) -/

/-- Shared `MidProg` linking helper for `zigPopArgAtom` with zero external callees (`32` B stack). -/
private theorem zigPopArg_progLinked_noCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPopArgAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPopArgAtom.id off = none) :
    let symAddr : SymId → BitVec 64
      | 0 => pl.atomAddr zigPopArgTabAtom.id
      | 1 => pl.atomAddr zigPopArgAtom.id
      | 2 => pl.symAddr "__extenddftf2"
      | _ => 0#64
    let stackOf : SymId → Nat
      | 1 => 32
      | _ => 0
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigPopArg_ccTable
    let prog : MidProg := MidProg.empty.add 1
      { fn := zigPopArg_l2, cc := 0,
        abPred := FrameChunksAbLayout zigPopArg_hints.frameSize zigPopArg_hints.chunks }
    Arm64ProgLinked onExit ctx prog ext stackOf := by
  intro symAddr stackOf ext prog
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf :=
    arm64ExtSound_empty symAddr zigPopArg_ccTable stackOf
  exact (arm64ProgLinked_empty hExtSound).add (by rfl) (fun envCtx hSym hInd hConv hEnv => by
    have hLs := zigPopArg_lowerSoundWith onExit pl ctx envCtx 0
      (fun _ => 0) hCode (veneers_of_none hVen)
      (by intro d _; exact Nat.le_refl 0)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        refine ⟨rfl, ?_⟩
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact hEnv 2 1 calleeCc sig spec hLk hSig hCall)
      (by
        intro desc hMem
        simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        rw [hSym]
        dsimp only [ext, Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase]
        have hId : zigPopArgTabAtom.id = zigPopArgTabAtomId := rfl
        rw [hId]
        bv_omega)
      (by
        intro desc hMem
        simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        rw [hSym]
        dsimp only [ext, Arm64EnvCtx.empty, symAddr, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase]
        bv_omega)
    exact hLs)

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `pop_arg(arg, st, ap)` across
    all 16 integer/pointer state codes `st ∈ [9..24]` over FP-capable `VaFpOwn`. -/
public theorem zig_pop_arg_fp_int_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPopArgAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPopArgTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPopArgAtom.id off = none)
    (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat) (st : BitVec 32)
    (hHas : VaFpHasInt gprSlots stackSlots grIdx stkIdx) :
    AbiCallOk onExit (pl.atomAddr zigPopArgAtom.id) ctx
      (zigPopArgFpIntSpec argAddr apAddr grTop vrTop stackBase dq
        gprSlots vrSlots stackSlots grIdx vrIdx stkIdx st hHas) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr zigPopArgTabAtom.id
    | 1 => pl.atomAddr zigPopArgAtom.id
    | 2 => pl.symAddr "__extenddftf2"
    | _ => 0#64
  let stackOf : SymId → Nat
    | 1 => 32
    | _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigPopArg_ccTable
  let prog : MidProg := MidProg.empty.add 1
    { fn := zigPopArg_l2, cc := 0,
      abPred := FrameChunksAbLayout zigPopArg_hints.frameSize zigPopArg_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    zigPopArg_progLinked_noCallee hCode hVen
  let v := vaFpIntVal gprSlots stackSlots grIdx stkIdx hHas
  let nextGr := vaFpNextIntGrIdx gprSlots.length grIdx
  let nextStk := vaFpNextIntStkIdx gprSlots.length grIdx stkIdx
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a, s, ap] =>
      ⌜a = argAddr ∧ s.truncate 32 = st ∧ ap = apAddr ∧ 9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
      ptsToUninit argAddr 8 ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [] =>
      ptsToU64 argAddr .full (popArgNarrow st v) ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots nextGr vrIdx nextStk
    | _ => ⌜False⌝
  have hSym1 : pl.atomAddr zigPopArgAtom.id = ext.symAddr 1 := rfl
  rw [hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (Nat.le_refl 32) preFn postFn
    (fun rb => by dsimp only [zigPopArgFpIntSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigPopArgFpIntSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [a, s, ap] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_mono hTab (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜a = argAddr ∧ s.truncate 32 = st ∧ ap = apAddr ∧ 9 ≤ st.toNat ∧ st.toNat ≤ 24⌝ ∗
          RODataAtomLoaded zigPopArgTabAtom pl ∗
          ptsToUninit argAddr 8 ∗
          VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, hSt, rfl, hStLo, hStHi⟩
        prog_inline
        intro ab _
        prog_steps
        rw [hSt]
        let off := st.toNat - 9
        have hOffLt : off < 16 := by omega
        have hSub9 : st - 9#32 = BitVec.ofNat 32 off := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          dsimp only [off]; omega
        have hNotHi : ((17#32).ult (st - 9#32)) = false := by
          rw [hSub9]; simp only [BitVec.ult, BitVec.toNat_ofNat]
          exact decide_eq_false (by dsimp only [off]; omega)
        simp only [hNotHi, Bool.false_eq_true, ↓reduceIte]
        rw [hSub9]
        have hZextOff : (BitVec.ofNat 32 off).zeroExtend 64 = BitVec.ofNat 64 off := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        rw [hZextOff]
        refine Entails.trans (sepConj_mono (popArg_tab_byte pl off (by omega)) (Entails.refl _)) ?_
        have hStOfOff : st = BitVec.ofNat 32 (off + 9) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]
          dsimp only [off]; omega
        let fnPost : List Val → SepProp := fun rets => matchGprList 0 rets (postFn [a, s, ap])
        have hPostId : (ptsToU64 a .full (popArgNarrow st v) ∗
            VaFpOwn ap dq grTop vrTop stackBase gprSlots vrSlots stackSlots nextGr vrIdx nextStk) ⊢
            fnPost [] := by
          dsimp only [fnPost, postFn, matchGprList]; exact Entails.refl _
        have hExt0 : ext.symAddr 0 = pl.atomAddr zigPopArgTabAtom.id := rfl
        have hCases :
            (off = 0 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 10 ∨ off = 11 ∨ off = 12 ∨
              off = 13 ∨ off = 14 ∨ off = 15) ∨
            (off = 1 ∨ off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) := by omega
        rcases hCases with hW64 | hNar
        · have hByte0 : zigPopArgTabAtom.bytes[off]'(by
              have : zigPopArgTabAtom.bytes.length = 18 := rfl; omega) = 0x00#8 := by
            rcases hW64 with h | h | h | h | h | h | h | h | h | h <;> (simp only [h]; rfl)
          have hNarrowId : popArgNarrow st v = v := by
            rw [hStOfOff]
            rcases hW64 with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
          rw [hNarrowId] at hPostId
          rw [hByte0]
          exact popArg_jt_w64 (popArg_fp_arm_core hHas) hExt0 hPostId off hW64
        · exact popArg_jt_narrow (popArg_fp_arm_core hHas) hExt0 st hPostId off hStOfOff hNar
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-- V4 external call spec for `__extenddftf2` (`ccId = 1`, `v0 → v0`). -/
private def popArgExtenddftf2V4Spec : V4CallSpec SepProp where
  cc := 1
  pre
    | [Val.v128 _] => emp
    | _ => ⌜False⌝
  post
    | [Val.v128 v0], [Val.v128 r] => ⌜r = f64ToF128 (v0.truncate 64)⌝
    | _, _ => ⌜False⌝

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `pop_arg(arg, 25, ap)`
    (`argDbl` / `double`): pops a 64-bit `double` from `vrSlots[vrIdx]` or `stackSlots[stkIdx]`,
    widens it via `__extenddftf2`, and stores `f64ToF128 d` into `[arg .. arg + 16)` (`64` B stack). -/
public theorem zig_pop_arg_dbl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPopArgAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPopArgTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPopArgAtom.id off = none)
    (hExtend : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx extenddftf2Spec)
    (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat)
    (hHas : VaFpHasDbl vrSlots stackSlots vrIdx stkIdx) :
    AbiCallOk onExit (pl.atomAddr zigPopArgAtom.id) ctx
      (zigPopArgDblSpec argAddr apAddr grTop vrTop stackBase dq
        gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hHas) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr zigPopArgTabAtom.id
    | 1 => pl.atomAddr zigPopArgAtom.id
    | 2 => pl.symAddr "__extenddftf2"
    | _ => 0#64
  let stackOf : SymId → Nat
    | 1 => 64
    | 2 => 32
    | _ => 0
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr zigPopArg_ccTable).withCall 2 1 popArgExtenddftf2V4Spec
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr zigPopArg_ccTable stackOf)
      (cc := aapcs64CallConv 0 0 1 1 false) (by rfl) (by rfl)
      (fnSpecAt_of_abiCallOk_v4 (cc := aapcs64CallConv 0 0 1 1 false) (by rfl) (Nat.le_refl 32)
        (fun _ => Entails.refl _)
        (fun rb rb' => by
          dsimp only [extenddftf2Spec, popArgExtenddftf2V4Spec, readCallConvArgs, readCallConvRets,
            aapcs64CallConv, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        hExtend)
  let prog : MidProg := MidProg.empty.add 1
    { fn := zigPopArg_l2, cc := 0,
      abPred := FrameChunksAbLayout zigPopArg_hints.frameSize zigPopArg_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    (arm64ProgLinked_empty hExtSound).add (by rfl) (fun envCtx hSym hInd hConv hEnv => by
      have hLs := zigPopArg_lowerSoundWith onExit pl ctx envCtx 32
        (fun _ => 32) hCode (veneers_of_none hVen)
        (by intro d _; exact Nat.le_refl 32)
        (by
          intro desc calleeCc sig spec hMem hLk hSig hCall
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_sym_zero]
          exact hEnv 2 1 calleeCc sig spec hLk hSig hCall)
        (by
          intro desc hMem
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSym]
          dsimp only [ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          have hId : zigPopArgTabAtom.id = zigPopArgTabAtomId := rfl
          rw [hId]
          bv_omega)
        (by
          intro desc hMem
          simp only [zigPopArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSym]
          dsimp only [ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          bv_omega)
      exact hLs)
  let d := vaFpDblVal vrSlots stackSlots vrIdx stkIdx hHas
  let nextVr := vaFpNextDblVrIdx vrSlots.length vrIdx
  let nextStk := vaFpNextDblStkIdx vrSlots.length vrIdx stkIdx
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a, s, ap] =>
      ⌜a = argAddr ∧ s.truncate 32 = 25#32 ∧ ap = apAddr⌝ ∗
      ptsToUninit argAddr 16 ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [] =>
      ptsToU128 argAddr .full (f64ToF128 d) ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx nextVr nextStk
    | _ => ⌜False⌝
  have hSym1 : pl.atomAddr zigPopArgAtom.id = ext.symAddr 1 := rfl
  rw [hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (Nat.le_refl 64) preFn postFn
    (fun rb => by dsimp only [zigPopArgDblSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigPopArgDblSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [a, s, ap] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_mono hTab (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜a = argAddr ∧ s.truncate 32 = 25#32 ∧ ap = apAddr⌝ ∗
          RODataAtomLoaded zigPopArgTabAtom pl ∗
          ptsToUninit argAddr 16 ∗
          VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, hSt, rfl⟩
        have hTab16 : RODataAtomLoaded zigPopArgTabAtom pl ⊢
            ptsTo (ext.symAddr 0 + 16#64) .discarded [0x11#8] := by
          have h := popArg_tab_byte pl 16 (by omega)
          rw [show zigPopArgTabAtom.bytes[16] = 0x11#8 from rfl] at h
          exact h
        refine Entails.trans (sepConj_mono hTab16 (Entails.refl _)) ?_
        prog_inline
        intro ab _
        prog_steps
        rw [hSt]
        rw [show ((17#32).ult (25#32 - 9#32)) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (25#32 - 9#32).zeroExtend 64 = 16#64 from rfl]
        prog_enter; prog_steps 3
        rw [BitVec.add_assoc, show (52#64 + 17#64 <<< 2) = 120#64 from rfl, beq_self_eq_true]
        prog_steps
        unfold VaFpOwn VaFpCursor VaFpBacking
        ipm enter as [hTabDone, hArg, [[pure hC, hApStk, hApGr, hApVr, hApGrOffs, hApVrOffs],
          [pure _, hGprList, hVrList, hStkList]]]
        ipm exit
        rcases hC with ⟨hGprLe, hVrLe, hGrIdxLe, hVrIdxLe⟩
        by_cases hVr : vrIdx < vrSlots.length
        · have hDVal : d = (vrSlots[vrIdx]).truncate 64 := by
            dsimp only [d]; unfold vaFpDblVal; simp [hVr]
          have hNextVrEq : nextVr = vrIdx + 1 := by
            dsimp only [nextVr]; unfold vaFpNextDblVrIdx; simp [hVr]
          have hNextStkEq : nextStk = stkIdx := by
            dsimp only [nextStk]; unfold vaFpNextDblStkIdx; simp [hVr]
          simp only [hVr, ↓reduceIte]
          have hRem1 : 1 ≤ vrSlots.length - vrIdx := by omega
          have hRem8 : vrSlots.length - vrIdx ≤ 8 := by omega
          prog_steps
          simp only [vrOffs_tbz31_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps
          rw [vrOffs_sext_trunc32 hRem1 hRem8]
          simp only [vrOffs_cmn16_hi_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
          let slotAddr := vrTop - BitVec.ofNat 64 (16 * vrSlots.length) + BitVec.ofNat 64 (16 * vrIdx)
          have hFocus := ptsToU128List_focus_lo64
            (base := vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) (dq := dq) vrSlots vrIdx hVr
          have hSlotEq := vrTop_add_sext_vrOffs vrTop hVrLe hVr
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
          prog_enter; prog_steps
          have hCallExt : ext.calls 2 1 popArgExtenddftf2V4Spec := Arm64EnvCtx.withCall_self ..
          refine arm64WpProgOps_call_ext (P := prog) (ext := ext) (spec := popArgExtenddftf2V4Spec)
            (by rfl) hCallExt
            (by
              change _ ⊢ emp ∗ _
              rw [emp_sepConj]
              exact Entails.refl _) ?_
          intro rets
          rcases rets with _ | ⟨r, _ | ⟨r2, rs⟩⟩
          · change (⌜False⌝ ∗ _) ⊢ _
            exact pure_sepConj_elim_left False.elim
          · cases r with
            | v128 r =>
              change (⌜r = f64ToF128 (((vrSlots[vrIdx].truncate 64).zeroExtend 128).truncate 64)⌝ ∗ _) ⊢ _
              refine pure_sepConj_elim_left fun hr => ?_
              rw [zext64_trunc64_v128] at hr
              subst hr
              prog_steps
              dsimp only [postFn, matchGprList, Val.encodeLE]
              rw [hDVal, hNextVrEq, hNextStkEq]
              unfold VaFpOwn VaFpCursor VaFpBacking
              have hNextVrOffs : -BitVec.ofNat 32 (16 * (vrSlots.length - vrIdx)) + 16#32 =
                  (if vrIdx + 1 < vrSlots.length then
                    -BitVec.ofNat 32 (16 * (vrSlots.length - (vrIdx + 1)))
                  else 0#32) := by
                have hMul : 16 * (vrSlots.length - vrIdx) =
                    16 * (vrSlots.length - (vrIdx + 1)) + 16 := by omega
                rw [hMul, BitVec.ofNat_add]
                by_cases hLt : vrIdx + 1 < vrSlots.length
                · simp only [hLt, ↓reduceIte]; bv_omega
                · have hZero : vrSlots.length - (vrIdx + 1) = 0 := by omega
                  simp only [hLt, ↓reduceIte, hZero, Nat.mul_zero]
                  bv_omega
              rw [hNextVrOffs]
              have hRest : (ptsToU64 slotAddr dq (vrSlots[vrIdx].truncate 64) ∗
                  (ptsToU64 slotAddr dq (vrSlots[vrIdx].truncate 64) -∗
                    ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots)) ⊢
                  ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots := by
                rw [sepConj_comm]; exact sepImp_mp _ _
              dsimp only [ptsToU128, ptsToU32]
              refine Entails.trans (by dsimp only [slotAddr]; sep_perm)
                (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
              refine Entails.trans ?_
                (sepConj_mono (Entails.refl _)
                  (sepConj_mono
                    (pure_sepConj_intro_left ⟨hGprLe, hVrLe, hGrIdxLe, by omega⟩ (Entails.refl _))
                    (pure_sepConj_intro_left ⟨hGprLe, hVrLe⟩ (Entails.refl _))))
              sep_perm
            | _ =>
              change (⌜False⌝ ∗ _) ⊢ _
              exact pure_sepConj_elim_left False.elim
          · cases r <;> (change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim)
        · have hStk : stkIdx < stackSlots.length := hHas.resolve_left hVr
          have hDVal : d = stackSlots[stkIdx] := by
            dsimp only [d]; unfold vaFpDblVal; simp [hVr]
          have hNextVrEq : nextVr = vrIdx := by
            dsimp only [nextVr]; unfold vaFpNextDblVrIdx; simp [hVr]
          have hNextStkEq : nextStk = stkIdx + 1 := by
            dsimp only [nextStk]; unfold vaFpNextDblStkIdx; simp [hVr]
          simp only [hVr, ↓reduceIte]
          prog_steps
          rw [show (BitVec.signExtend 64 0#32 &&& 2147483648#64 == 0#64) = true from rfl]
          simp only [↓reduceIte]
          let slotAddr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
          have hFocus := ptsToU64List_focus (base := stackBase) (dq := dq) stackSlots stkIdx hStk
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
          prog_enter; prog_steps
          have hCallExt : ext.calls 2 1 popArgExtenddftf2V4Spec := Arm64EnvCtx.withCall_self ..
          refine arm64WpProgOps_call_ext (P := prog) (ext := ext) (spec := popArgExtenddftf2V4Spec)
            (by rfl) hCallExt
            (by
              change _ ⊢ emp ∗ _
              rw [emp_sepConj]
              exact Entails.refl _) ?_
          intro rets
          rcases rets with _ | ⟨r, _ | ⟨r2, rs⟩⟩
          · change (⌜False⌝ ∗ _) ⊢ _
            exact pure_sepConj_elim_left False.elim
          · cases r with
            | v128 r =>
              change (⌜r = f64ToF128 ((stackSlots[stkIdx].zeroExtend 128).truncate 64)⌝ ∗ _) ⊢ _
              refine pure_sepConj_elim_left fun hr => ?_
              rw [zext64_trunc64_v128] at hr
              subst hr
              prog_steps
              dsimp only [postFn, matchGprList, Val.encodeLE]
              rw [hDVal, hNextVrEq, hNextStkEq]
              unfold VaFpOwn VaFpCursor VaFpBacking
              simp only [hVr, ↓reduceIte]
              rw [stackBase_add8_add8 stackBase stkIdx]
              have hRest : (ptsToU64 slotAddr dq stackSlots[stkIdx] ∗
                  (ptsToU64 slotAddr dq stackSlots[stkIdx] -∗
                    ptsToU64List stackBase dq stackSlots)) ⊢
                  ptsToU64List stackBase dq stackSlots := by
                rw [sepConj_comm]; exact sepImp_mp _ _
              dsimp only [ptsToU128, ptsToU64]
              refine Entails.trans (by dsimp only [slotAddr]; sep_perm)
                (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
              refine Entails.trans ?_
                (sepConj_mono (Entails.refl _)
                  (sepConj_mono
                    (pure_sepConj_intro_left ⟨hGprLe, hVrLe, hGrIdxLe, hVrIdxLe⟩ (Entails.refl _))
                    (pure_sepConj_intro_left ⟨hGprLe, hVrLe⟩ (Entails.refl _))))
              sep_perm
            | _ =>
              change (⌜False⌝ ∗ _) ⊢ _
              exact pure_sepConj_elim_left False.elim
          · cases r <;> (change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim)
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `pop_arg(arg, 26, ap)`
    (`argLdbl` / `long double`): pops a 128-bit `long double` from `vrSlots[vrIdx]` or two
    16B-aligned stack slots `stackSlots[stkIdx..stkIdx+1]` and stores it into `[arg .. arg + 16)`
    (`32` B stack). -/
public theorem zig_pop_arg_ldbl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPopArgAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPopArgTabAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPopArgAtom.id off = none)
    (argAddr apAddr grTop vrTop stackBase : BitVec 64) (dq : Dfrac)
    (gprSlots : List (BitVec 64)) (vrSlots : List (BitVec 128)) (stackSlots : List (BitVec 64))
    (grIdx vrIdx stkIdx : Nat)
    (hHas : VaFpHasLdbl stackBase vrSlots stackSlots vrIdx stkIdx) :
    AbiCallOk onExit (pl.atomAddr zigPopArgAtom.id) ctx
      (zigPopArgLdblSpec argAddr apAddr grTop vrTop stackBase dq
        gprSlots vrSlots stackSlots grIdx vrIdx stkIdx hHas) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr zigPopArgTabAtom.id
    | 1 => pl.atomAddr zigPopArgAtom.id
    | 2 => pl.symAddr "__extenddftf2"
    | _ => 0#64
  let stackOf : SymId → Nat
    | 1 => 32
    | _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr zigPopArg_ccTable
  let prog : MidProg := MidProg.empty.add 1
    { fn := zigPopArg_l2, cc := 0,
      abPred := FrameChunksAbLayout zigPopArg_hints.frameSize zigPopArg_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    zigPopArg_progLinked_noCallee hCode hVen
  let q := vaFpLdblVal stackBase vrSlots stackSlots vrIdx stkIdx hHas
  let nextVr := vaFpNextLdblVrIdx vrSlots.length vrIdx
  let nextStk := vaFpNextLdblStkIdx vrSlots.length vrIdx stkIdx
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a, s, ap] =>
      ⌜a = argAddr ∧ s.truncate 32 = 26#32 ∧ ap = apAddr⌝ ∗
      ptsToUninit argAddr 16 ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [] =>
      ptsToU128 argAddr .full q ∗
      VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx nextVr nextStk
    | _ => ⌜False⌝
  have hSym1 : pl.atomAddr zigPopArgAtom.id = ext.symAddr 1 := rfl
  rw [hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (Nat.le_refl 32) preFn postFn
    (fun rb => by dsimp only [zigPopArgLdblSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigPopArgLdblSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [a, s, ap] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_mono hTab (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜a = argAddr ∧ s.truncate 32 = 26#32 ∧ ap = apAddr⌝ ∗
          RODataAtomLoaded zigPopArgTabAtom pl ∗
          ptsToUninit argAddr 16 ∗
          VaFpOwn apAddr dq grTop vrTop stackBase gprSlots vrSlots stackSlots grIdx vrIdx stkIdx) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, hSt, rfl⟩
        have hTab17 : RODataAtomLoaded zigPopArgTabAtom pl ⊢
            ptsTo (ext.symAddr 0 + 17#64) .discarded [0x3e#8] := by
          have h := popArg_tab_byte pl 17 (by omega)
          rw [show zigPopArgTabAtom.bytes[17] = 0x3e#8 from rfl] at h
          exact h
        refine Entails.trans (sepConj_mono hTab17 (Entails.refl _)) ?_
        prog_inline
        intro ab _
        prog_steps
        rw [hSt]
        rw [show ((17#32).ult (26#32 - 9#32)) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (26#32 - 9#32).zeroExtend 64 = 17#64 from rfl]
        prog_enter; prog_steps 3
        rw [BitVec.add_assoc, show (52#64 + 62#64 <<< 2) = 300#64 from rfl, beq_self_eq_true]
        prog_steps
        unfold VaFpOwn VaFpCursor VaFpBacking
        ipm enter as [hTabDone, hArg, [[pure hC, hApStk, hApGr, hApVr, hApGrOffs, hApVrOffs],
          [pure _, hGprList, hVrList, hStkList]]]
        ipm exit
        rcases hC with ⟨hGprLe, hVrLe, hGrIdxLe, hVrIdxLe⟩
        by_cases hVr : vrIdx < vrSlots.length
        · have hQVal : q = vrSlots[vrIdx] := by
            dsimp only [q]; unfold vaFpLdblVal; simp [hVr]
          have hNextVrEq : nextVr = vrIdx + 1 := by
            dsimp only [nextVr]; unfold vaFpNextLdblVrIdx; simp [hVr]
          have hNextStkEq : nextStk = stkIdx := by
            dsimp only [nextStk]; unfold vaFpNextLdblStkIdx; simp [hVr]
          simp only [hVr, ↓reduceIte]
          have hRem1 : 1 ≤ vrSlots.length - vrIdx := by omega
          have hRem8 : vrSlots.length - vrIdx ≤ 8 := by omega
          prog_steps
          simp only [vrOffs_tbz31_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps
          rw [vrOffs_sext_trunc32 hRem1 hRem8]
          simp only [vrOffs_cmn16_hi_false hRem1 hRem8, Bool.false_eq_true, ↓reduceIte]
          let slotAddr := vrTop - BitVec.ofNat 64 (16 * vrSlots.length) + BitVec.ofNat 64 (16 * vrIdx)
          have hFocus := ptsToU128List_focus
            (base := vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) (dq := dq) vrSlots vrIdx hVr
          have hSlotEq := vrTop_add_sext_vrOffs vrTop hVrLe hVr
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
          prog_enter; prog_steps
          dsimp only [postFn, matchGprList, Val.encodeLE]
          rw [hQVal, hNextVrEq, hNextStkEq]
          unfold VaFpOwn VaFpCursor VaFpBacking
          have hNextVrOffs : -BitVec.ofNat 32 (16 * (vrSlots.length - vrIdx)) + 16#32 =
              (if vrIdx + 1 < vrSlots.length then
                -BitVec.ofNat 32 (16 * (vrSlots.length - (vrIdx + 1)))
              else 0#32) := by
            have hMul : 16 * (vrSlots.length - vrIdx) =
                16 * (vrSlots.length - (vrIdx + 1)) + 16 := by omega
            rw [hMul, BitVec.ofNat_add]
            by_cases hLt : vrIdx + 1 < vrSlots.length
            · simp only [hLt, ↓reduceIte]; bv_omega
            · have hZero : vrSlots.length - (vrIdx + 1) = 0 := by omega
              simp only [hLt, ↓reduceIte, hZero, Nat.mul_zero]
              bv_omega
          rw [hNextVrOffs]
          have hRest : (ptsToU128 slotAddr dq vrSlots[vrIdx] ∗
              (ptsToU128 slotAddr dq vrSlots[vrIdx] -∗
                ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots)) ⊢
              ptsToU128List (vrTop - BitVec.ofNat 64 (16 * vrSlots.length)) dq vrSlots := by
            rw [sepConj_comm]; exact sepImp_mp _ _
          dsimp only [ptsToU128, ptsToU32]
          refine Entails.trans (by dsimp only [slotAddr]; sep_perm)
            (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
          refine Entails.trans ?_
            (sepConj_mono (Entails.refl _)
              (sepConj_mono
                (pure_sepConj_intro_left ⟨hGprLe, hVrLe, hGrIdxLe, by omega⟩ (Entails.refl _))
                (pure_sepConj_intro_left ⟨hGprLe, hVrLe⟩ (Entails.refl _))))
          sep_perm
        · have hStkPair := hHas.resolve_left hVr
          have hStk : stkIdx + 1 < stackSlots.length := hStkPair.1
          have hAlign : (stackBase + BitVec.ofNat 64 (8 * stkIdx)) &&& 15#64 = 0#64 := hStkPair.2
          have hQVal : q = stackSlots[stkIdx + 1] ++ stackSlots[stkIdx]'(by omega) := by
            dsimp only [q]; unfold vaFpLdblVal; simp [hVr]
          have hNextVrEq : nextVr = vrIdx := by
            dsimp only [nextVr]; unfold vaFpNextLdblVrIdx; simp [hVr]
          have hNextStkEq : nextStk = stkIdx + 2 := by
            dsimp only [nextStk]; unfold vaFpNextLdblStkIdx; simp [hVr]
          simp only [hVr, ↓reduceIte]
          prog_steps
          rw [show (BitVec.signExtend 64 0#32 &&& 2147483648#64 == 0#64) = true from rfl]
          simp only [↓reduceIte]
          let slotAddr := stackBase + BitVec.ofNat 64 (8 * stkIdx)
          have hFocus := ptsToU64List_focus_pair128 (base := stackBase) (dq := dq) stackSlots stkIdx hStk
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_)
          prog_enter; prog_steps
          rw [stackPtr_align16_eq hAlign]
          prog_steps
          dsimp only [postFn, matchGprList, Val.encodeLE]
          rw [hQVal, hNextVrEq, hNextStkEq]
          unfold VaFpOwn VaFpCursor VaFpBacking
          simp only [hVr, ↓reduceIte]
          rw [stackBase_add8_add16 stackBase stkIdx]
          have hRest : (ptsToU128 slotAddr dq (stackSlots[stkIdx + 1] ++ stackSlots[stkIdx]'(by omega)) ∗
              (ptsToU128 slotAddr dq (stackSlots[stkIdx + 1] ++ stackSlots[stkIdx]'(by omega)) -∗
                ptsToU64List stackBase dq stackSlots)) ⊢
              ptsToU64List stackBase dq stackSlots := by
            rw [sepConj_comm]; exact sepImp_mp _ _
          dsimp only [ptsToU128, ptsToU64]
          refine Entails.trans (by dsimp only [slotAddr]; sep_perm)
            (Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_)
          refine Entails.trans ?_
            (sepConj_mono (Entails.refl _)
              (sepConj_mono
                (pure_sepConj_intro_left ⟨hGprLe, hVrLe, hGrIdxLe, hVrIdxLe⟩ (Entails.refl _))
                (pure_sepConj_intro_left ⟨hGprLe, hVrLe⟩ (Entails.refl _))))
          sep_perm
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

end VerifiedLibraries.Musl.Snprintf.Zig
