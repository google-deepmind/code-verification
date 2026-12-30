/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.Utf8Core
import GeneratedLean.VDec.RuntimeV5FromUtf8Decomp
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# UTF-8 Validation ProofLib V5 Proof (`LibsignalBinary.Proofs.Runtime.Utf8Step`)

Proves `from_utf8_sym_ok` for `core::str::converts::from_utf8` using ProofLib V5 Tier 1
(`Mem2RegPlan.empty`, `BufReaches.of_cfgTable_blocks`, `v5_cfg_cases`, `v5_vcgen`) over the
placement-generic certificate `GeneratedLean.VDec.RuntimeV5FromUtf8Decomp.rtFromUtf8_lowerSound`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Utf8Step

open Arm64 (word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac AbiCallOk Reaches CodeAtomLoaded RODataAtomLoaded
  ptsTo ptsToUninit ptsToU8 ptsToU64 ptsTo_append ptsToUninit_split pers_dup
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro bupd_mono)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noCallRelocs)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Runtime (
  rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom)
open LibsignalBinary.Proofs.Runtime.Defs (fromUtf8Sym isUtf8Cont utf8StepChar utf8ValidateAux
  utf8Validate Utf8ErrorInfo FromUtf8ResultOwn fromUtf8Spec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Core (utf8WidthByte of_nibble16 utf8ValidateAux_singleton_eof
  utf8StepChar_invalid_lead utf8_table_length utf8_table_byte swar16_all_ascii_of_tst_zero
  utf8ValidateAux_step_ascii utf8ValidateAux_advance_ascii fromUtf8X10 fromUtf8X11 idx_add16_le_of_lt_x10)
open GeneratedLean.VDec.RuntimeV5FromUtf8Decomp (rtFromUtf8_cc rtFromUtf8_ccTable rtFromUtf8_hints rtFromUtf8_l2 rtFromUtf8_lowerSound)
open ProofLib.V4 (BlockId SymId AllocaId Val MemW V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch readCallConvArgs)
open ProofLib.Core.V5 (Mem2RegPlan RegEnv BufMem StepOutcome BufReaches promoteFn checkMem2Reg_empty interpBufMem)
open ProofLib.Arm64.V5 (abiCallOk_of_funcIR_promoted_noKept_noTpidr arm64WpPromotedBlock_of_bufReaches)

private abbrev utf8Atom := rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
private abbrev utf8TableAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
private abbrev utf8Cutpoints : List BlockId := [0, 3, 4, 8, 10, 11, 14, 39, 46, 49, 50, 51, 53, 54]

private abbrev utf8InitMem (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8)) : BufMem :=
  [.init slicePtr dq bs, .init tablePtr .discarded tableBs, .uninit sretPtr 8, .uninit (sretPtr + 8#64) 8, .uninit (sretPtr + 16#64) 8]

private abbrev utf8ErrMem (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8)) (idx : Nat) (tag b17 : BitVec 8) : BufMem :=
  [ .init slicePtr dq bs, .init tablePtr .discarded tableBs,
    .init sretPtr .full (Val.encodeLE .w64 (.int .w64 1#64)),
    .init (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))),
    .init (sretPtr + 16#64) .full [tag, b17], .uninit (sretPtr + 18#64) 6 ]

private def Utf8Stop (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8)) (out : StepOutcome) (m' : BufMem) : Prop :=
  out = .ret [] [] ∧ match utf8Validate bs with
  | none => m' = [.init slicePtr dq bs, .init tablePtr .discarded tableBs,
      .init sretPtr .full (Val.encodeLE .w64 (.int .w64 0#64)),
      .init (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 slicePtr)),
      .init (sretPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length)))]
  | some { validUpTo := idx, errorLen := none } => ∃ junk17 : BitVec 8, m' = utf8ErrMem slicePtr tablePtr sretPtr dq bs tableBs idx 0#8 junk17
  | some { validUpTo := idx, errorLen := some k } => m' = utf8ErrMem slicePtr tablePtr sretPtr dq bs tableBs idx 1#8 (BitVec.ofNat 8 k)

private abbrev loopArgs (sretPtr slicePtr tablePtr : BitVec 64) (len idx : Nat) : List Val :=
  [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 len), .int .w64 (fromUtf8X10 len),
   .int .w64 (BitVec.ofNat 64 idx), .int .w64 (fromUtf8X11 slicePtr), .int .w64 tablePtr]

private def blk3Rank (bs : List (BitVec 8)) (idx : Nat) : Nat :=
  if h : idx < bs.length then if (bs[idx]'h).toNat < 0x80 then 30 else 20 else 2
private def blk4Rank (bs : List (BitVec 8)) (idx : Nat) : Nat :=
  if h : idx < bs.length then if (bs[idx]'h).toNat < 0x80 then 29 else 19 else 0
private theorem blk3Rank_le (bs : List (BitVec 8)) (idx : Nat) : blk3Rank bs idx ≤ 30 := by unfold blk3Rank; split <;> (try split) <;> omega
private theorem blk3Rank_ge2 (bs : List (BitVec 8)) (idx : Nat) : 2 ≤ blk3Rank bs idx := by unfold blk3Rank; split <;> (try split) <;> omega

private def utf8Tail3 (idx : Nat) : List (BitVec 8) → Option Utf8ErrorInfo
  | [] => some { validUpTo := idx, errorLen := none }
  | b2 :: rest => if isUtf8Cont b2 then utf8ValidateAux (idx + 3) rest else some { validUpTo := idx, errorLen := some 2 }

private def utf8Tail4 (idx : Nat) : List (BitVec 8) → Option Utf8ErrorInfo
  | [] => some { validUpTo := idx, errorLen := none }
  | b2 :: rest3 => if isUtf8Cont b2 then
      match rest3 with
      | [] => some { validUpTo := idx, errorLen := none }
      | b3 :: rest4 => if isUtf8Cont b3 then utf8ValidateAux (idx + 4) rest4 else some { validUpTo := idx, errorLen := some 3 }
    else some { validUpTo := idx, errorLen := some 2 }

private def Utf8Inv (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8))
    (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  rs = [] ∧ m = utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs ∧
  match b with
  | 0 => vs = [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧ k = 32 * bs.length + 32
  | 3 => ∃ idx, idx ≤ bs.length ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + blk3Rank bs idx
  | 4 => ∃ idx, idx < bs.length ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + blk4Rank bs idx
  | 8 => ∃ idx, idx ≤ bs.length ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + 27
  | 10 => ∃ idx, idx ≤ bs.length ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + 25
  | 11 => ∃ idx, idx < bs.length ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + 24
  | 14 => ∃ (idx : Nat) (hlt : idx < bs.length), 0x80 ≤ (bs[idx]'hlt).toNat ∧ utf8Validate bs = utf8ValidateAux idx (bs.drop idx) ∧
      vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ++ [.int .w64 (((bs[idx]'hlt).signExtend 32).zeroExtend 64)] ∧ k = 32 * (bs.length - idx) + 18
  | 39 => ∃ idx, idx + 1 < bs.length ∧ utf8Validate bs = utf8Tail4 idx (bs.drop (idx + 2)) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + 10
  | 46 => ∃ idx, idx + 1 < bs.length ∧ utf8Validate bs = utf8Tail3 idx (bs.drop (idx + 2)) ∧ vs = loopArgs sretPtr slicePtr tablePtr bs.length idx ∧ k = 32 * (bs.length - idx) + 10
  | 49 => ∃ (idx errK : Nat), errK < 256 ∧ utf8Validate bs = some { validUpTo := idx, errorLen := some errK } ∧
      vs = [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 errK), .int .w64 1#64] ∧ k = 1
  | 50 => utf8Validate bs = none ∧ vs = [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧ k = 1
  | 51 => ∃ (idx : Nat) (x13 : BitVec 64), utf8Validate bs = some { validUpTo := idx, errorLen := none } ∧ vs = [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 x13] ∧ k = 1
  | 53 => ∃ idx, utf8Validate bs = some { validUpTo := idx, errorLen := some 1 } ∧ vs = [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 1#64] ∧ k = 1
  | 54 => ∃ idx, utf8Validate bs = some { validUpTo := idx, errorLen := some 3 } ∧ vs = [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx)] ∧ k = 1
  | _ => False

private abbrev Utf8Reach (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8)) :=
  BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs)

private abbrev JumpHyp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8)) (k : Nat) : Prop :=
  ∀ (b' : BlockId), b' ∈ utf8Cutpoints → ∀ (vs' : List Val) (rs' : RegEnv) (m' : BufMem) (k' : Nat),
    k' < k → Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs b' vs' rs' m' k' →
      Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs b' vs' rs' m'

/-! ## Pure BitVec & UTF-8 Lemmas -/

private theorem encodeLE_w16_bvInsertBits (tag b : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 tag) (BitVec.zeroExtend 16 b))) = [tag, b] := by
  simp only [Val.encodeLE, Val.asInt, Arm64.leBytes16, ProofLib.V4.bvInsertBits, ProofLib.V4.W.bits, List.cons.injEq, and_true]; constructor <;> bv_solve

private theorem fromUtf8X10_eq_ult (n : Nat) :
    (if (BitVec.ofNat 64 n).ult 15#64 = true then 0#64 else BitVec.ofNat 64 n - 15#64) = fromUtf8X10 n := by
  unfold fromUtf8X10; rw [show (BitVec.ofNat 64 n).ult 15#64 = decide (BitVec.ofNat 64 n < 15#64) by simp [BitVec.ult, BitVec.lt_def]]

private theorem sret_add16_add2 (sretPtr : BitVec 64) : sretPtr + 16#64 + BitVec.ofNat 64 MemW.w16.bytes = sretPtr + 18#64 := by
  change sretPtr + 16#64 + 2#64 = sretPtr + 18#64; bv_solve

private theorem bv64_ule_ofNat_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true) : a ≤ b := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq] at h; exact h

private theorem bv64_ule_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false) : b < a := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_false_iff_not, Nat.not_le] at h; exact h

private theorem bv64_add_ofNat_eq (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem bv8_sxt_bit31_iff (b : BitVec 8) : (BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 2147483648#64 != 0#64) = decide (0x80 ≤ b.toNat) := by bv_solve
private theorem and_ff_sxt_toNat : ∀ b : BitVec 8, (BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 255#64).toNat = b.toNat := of_nibble16 (by decide)
private theorem zext64_sxt32_and_ff : ∀ b : BitVec 8, BitVec.zeroExtend 64 (BitVec.signExtend 32 b &&& 255#32) = BitVec.zeroExtend 64 b := of_nibble16 (by decide)
private theorem trunc32_zext64_bv8 : ∀ b : BitVec 8, BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := of_nibble16 (by decide)
private theorem shl24_ashr24_bv8 : ∀ b : BitVec 8, (BitVec.zeroExtend 32 b <<< 24).sshiftRight 24 = BitVec.signExtend 32 b := of_nibble16 (by decide)
private theorem sxt32_add65_gt_iff : ∀ b : BitVec 8, (BitVec.signExtend 32 b + 65#32 != 0#32 && !(BitVec.signExtend 32 b + 65#32).slt 0#32 != ProofLib.V4.evalOvfPred .addS .w32 (BitVec.signExtend 32 b) 65#32) = !isUtf8Cont b := of_nibble16 (by decide)
private theorem sxt32_add64_lt_iff : ∀ b : BitVec 8, ((BitVec.signExtend 32 b + 64#32).slt 0#32 != ProofLib.V4.evalOvfPred .addS .w32 (BitVec.signExtend 32 b) 64#32) = isUtf8Cont b := of_nibble16 (by decide)
private theorem sxt32_add97_gt_iff : ∀ b : BitVec 8, (BitVec.signExtend 32 b + 97#32 != 0#32 && !(BitVec.signExtend 32 b + 97#32).slt 0#32 != ProofLib.V4.evalOvfPred .addS .w32 (BitVec.signExtend 32 b) 97#32) = !decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0x9F) := of_nibble16 (by decide)
private theorem sxt32_add113_gt_iff : ∀ b : BitVec 8, (BitVec.signExtend 32 b + 113#32 != 0#32 && !(BitVec.signExtend 32 b + 113#32).slt 0#32 != ProofLib.V4.evalOvfPred .addS .w32 (BitVec.signExtend 32 b) 113#32) = !decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0x8F) := of_nibble16 (by decide)
private theorem zext32_and_e0_eq_a0 : ∀ b : BitVec 8, (BitVec.zeroExtend 32 b &&& 224#32 == 160#32) = decide (0xA0 ≤ b.toNat ∧ b.toNat ≤ 0xBF) := of_nibble16 (by decide)
private theorem zext32_sub_90_ult_30 : ∀ b : BitVec 8, (BitVec.zeroExtend 32 b - 144#32).ult 48#32 = decide (0x90 ≤ b.toNat ∧ b.toNat ≤ 0xBF) := of_nibble16 (by decide)
private theorem zext32_sub_e1_ule_12 : ∀ b : BitVec 8, (12#32).ule (BitVec.zeroExtend 32 b - 225#32) = decide (¬(0xE1 ≤ b.toNat ∧ b.toNat ≤ 0xEC)) := of_nibble16 (by decide)
private theorem zext32_and_fe_ne_ee : ∀ b : BitVec 8, (BitVec.zeroExtend 32 b &&& 254#32 != 238#32) = decide (¬(0xEE ≤ b.toNat ∧ b.toNat ≤ 0xEF)) := of_nibble16 (by decide)
private theorem zext32_sub_f1_ult_2 : ∀ b : BitVec 8, (2#32).ult (BitVec.zeroExtend 32 b - 241#32) = decide (¬(0xF1 ≤ b.toNat ∧ b.toNat ≤ 0xF3)) := of_nibble16 (by decide)
private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all
private theorem bool_not_false {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all

private theorem zext32_eq_nat (b : BitVec 8) (n : Nat) (hn : n < 256) :
    (BitVec.zeroExtend 32 b == BitVec.ofNat 32 n) = decide (b.toNat = n) := by
  have hb : (BitVec.zeroExtend 32 b).toNat = b.toNat := by simp [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have hn' : (BitVec.ofNat 32 n).toNat = n := by simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  cases h : (BitVec.zeroExtend 32 b == BitVec.ofNat 32 n)
  · symm; rw [decide_eq_false_iff_not]; intro hEq; exact beq_eq_false_iff_ne.mp h (BitVec.eq_of_toNat_eq (by omega))
  · symm; rw [decide_eq_true_iff]; have := congrArg BitVec.toNat (beq_iff_eq.mp h); omega

private theorem zext32_ne_nat (b : BitVec 8) (n : Nat) (hn : n < 256) :
    (BitVec.zeroExtend 32 b != BitVec.ofNat 32 n) = decide (b.toNat ≠ n) := by simp [bne, zext32_eq_nat b n hn]

private theorem utf8WidthByte_cases : ∀ b : BitVec 8, 0x80 ≤ b.toNat →
    (utf8WidthByte b = 4#8 → 0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4) ∧ (utf8WidthByte b = 3#8 → 0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF) ∧
    (utf8WidthByte b = 2#8 → 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF) ∧
    (utf8WidthByte b ≠ 4#8 → utf8WidthByte b ≠ 3#8 → utf8WidthByte b ≠ 2#8 →
      ¬ (0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF) ∧ ¬ (0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF) ∧ ¬ (0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4)) := of_nibble16 (by decide)

private theorem utf8ValidateAux_2byte {idx : Nat} {b0 b1 : BitVec 8} {rest : List (BitVec 8)} (hc2 : 0xC2 ≤ b0.toNat) (hdf : b0.toNat ≤ 0xDF) :
    utf8ValidateAux idx (b0 :: b1 :: rest) = if isUtf8Cont b1 then utf8ValidateAux (idx + 2) rest else some { validUpTo := idx, errorLen := some 1 } := by
  have ⟨h1, h2⟩ : ¬ b0.toNat < 0x80 ∧ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) := by omega
  rw [utf8ValidateAux]; simp only [utf8StepChar, h1, h2, ↓reduceIte, and_self]; cases isUtf8Cont b1 <;> simp

private theorem utf8ValidateAux_3byte {idx : Nat} {b0 b1 : BitVec 8} {rest : List (BitVec 8)} (he0 : 0xE0 ≤ b0.toNat) (hef : b0.toNat ≤ 0xEF) :
    utf8ValidateAux idx (b0 :: b1 :: rest) =
      if (if b0.toNat = 0xE0 then decide (0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) else if b0.toNat = 0xED then decide (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F) else isUtf8Cont b1)
      then utf8Tail3 idx rest else some { validUpTo := idx, errorLen := some 1 } := by
  have hStep3 : (∀ r, rest = r → utf8StepChar (b0 :: b1 :: r) = match r with | [] => .inr none | b2 :: _ => if isUtf8Cont b2 then .inl 3 else .inr (some 2)) →
      utf8ValidateAux idx (b0 :: b1 :: rest) = utf8Tail3 idx rest := fun h => by
    rw [utf8ValidateAux, h rest rfl]
    rcases rest with _ | ⟨b2, r⟩
    · rfl
    · cases hc : isUtf8Cont b2 <;> simp [utf8Tail3, hc]
  by_cases hE0 : b0.toNat = 0xE0
  · by_cases hB : 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
    · simp only [hE0, hB, ↓reduceIte]; exact hStep3 fun r _ => by rcases r with _ | ⟨b2, r⟩ <;> simp [utf8StepChar, hE0, hB]
    · simp only [hE0, hB, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [utf8ValidateAux]; simp [utf8StepChar, hE0, hB]
  · by_cases hED : b0.toNat = 0xED
    · by_cases hB : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F
      · simp only [hED, hB, ↓reduceIte]; exact hStep3 fun r _ => by rcases r with _ | ⟨b2, r⟩ <;> simp [utf8StepChar, hED, hB]
      · simp only [hED, hB, decide_false, ↓reduceIte]; rw [utf8ValidateAux]; simp [utf8StepChar, hED, hB]
    · have ⟨h1, h2, hM⟩ : ¬ b0.toNat < 0x80 ∧ ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) ∧ ((0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) := by omega
      cases hc1 : isUtf8Cont b1
      · simp only [hE0, hED, Bool.false_eq_true, ↓reduceIte]; rw [utf8ValidateAux]; simp only [utf8StepChar, h1, h2, hE0, hM, hc1, Bool.false_eq_true, ↓reduceIte]
      · simp only [hE0, hED, ↓reduceIte]; exact hStep3 fun r _ => by rcases r with _ | ⟨b2, r⟩ <;> simp only [utf8StepChar, h1, h2, hE0, hM, hc1, ↓reduceIte]

private theorem utf8ValidateAux_4byte {idx : Nat} {b0 b1 : BitVec 8} {rest : List (BitVec 8)} (hf0 : 0xF0 ≤ b0.toNat) (hf4 : b0.toNat ≤ 0xF4) :
    utf8ValidateAux idx (b0 :: b1 :: rest) =
      if (if b0.toNat = 0xF0 then decide (0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) else if b0.toNat = 0xF4 then decide (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F) else isUtf8Cont b1)
      then utf8Tail4 idx rest else some { validUpTo := idx, errorLen := some 1 } := by
  have hStep4 : (∀ r, rest = r → utf8StepChar (b0 :: b1 :: r) = match r with | [] => .inr none | b2 :: rest3 => if isUtf8Cont b2 then (match rest3 with | [] => .inr none | b3 :: _ => if isUtf8Cont b3 then .inl 4 else .inr (some 3)) else .inr (some 2)) →
      utf8ValidateAux idx (b0 :: b1 :: rest) = utf8Tail4 idx rest := fun h => by
    rw [utf8ValidateAux, h rest rfl]; rcases rest with _ | ⟨b2, _ | ⟨b3, r⟩⟩; · rfl
    · cases hc2 : isUtf8Cont b2 <;> simp [utf8Tail4, hc2]
    · cases hc2 : isUtf8Cont b2 <;> cases hc3 : isUtf8Cont b3 <;> simp [utf8Tail4, hc2, hc3]
  by_cases hF0 : b0.toNat = 0xF0
  · by_cases hB : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
    · simp only [hF0, hB, ↓reduceIte]; exact hStep4 fun r _ => by rcases r with _ | ⟨b2, _ | ⟨b3, r⟩⟩ <;> simp [utf8StepChar, hF0, hB]
    · simp only [hF0, hB, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [utf8ValidateAux]; simp [utf8StepChar, hF0, hB]
  · by_cases hF4 : b0.toNat = 0xF4
    · by_cases hB : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F
      · simp only [hF4, hB, ↓reduceIte]; exact hStep4 fun r _ => by rcases r with _ | ⟨b2, _ | ⟨b3, r⟩⟩ <;> simp [utf8StepChar, hF4, hB]
      · simp only [hF4, hB, decide_false, ↓reduceIte]; rw [utf8ValidateAux]; simp [utf8StepChar, hF4, hB]
    · have ⟨h1, h2, h3, h4, h5, hM⟩ : ¬ b0.toNat < 0x80 ∧ ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) ∧ b0.toNat ≠ 0xE0 ∧ ¬ ((0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨ (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)) ∧ b0.toNat ≠ 0xED ∧ (0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3) := by omega
      cases hc1 : isUtf8Cont b1
      · simp only [hF0, hF4, Bool.false_eq_true, ↓reduceIte]; rw [utf8ValidateAux]; simp only [utf8StepChar, h1, h2, h3, h4, h5, hF0, hM, hc1, Bool.false_eq_true, ↓reduceIte, and_self]
      · simp only [hF0, hF4, ↓reduceIte]; exact hStep4 fun r _ => by rcases r with _ | ⟨b2, _ | ⟨b3, r⟩⟩ <;> simp only [utf8StepChar, h1, h2, h3, h4, h5, hF0, hM, hc1, ↓reduceIte, and_self]

/-! ## Tier-1 `BufReaches` CFG Steps (55 Blocks Across 14 Cutpoints) -/

section CfgSteps

variable {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
  {slicePtr tablePtr sretPtr : BitVec 64} {dq : Dfrac} {bs tableBs : List (BitVec 8)}

private theorem exits_ok (b : BlockId) (hb : b ∈ ([49, 50, 51, 53, 54] : List BlockId))
    (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat) (hInv : Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs b vs rs m k) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs) b vs rs m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · rcases hInv with ⟨rfl, rfl, idx, errK, herrK, hVal, rfl, rfl⟩
    v5_vcgen; refine ⟨rfl, ?_⟩; simp only [hVal]
    have hT : BitVec.truncate 8 (BitVec.ofNat 64 errK) = BitVec.ofNat 8 errK := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt herrK])
    rw [show (1#16 : BitVec 16) = BitVec.zeroExtend 16 1#8 from rfl, hT, encodeLE_w16_bvInsertBits, sret_add16_add2]; rfl
  · rcases hInv with ⟨rfl, rfl, hVal, rfl, rfl⟩; v5_vcgen; exact ⟨rfl, by simp [hVal]⟩
  · rcases hInv with ⟨rfl, rfl, idx, x13, hVal, rfl, rfl⟩
    v5_vcgen; refine ⟨rfl, ?_⟩; simp only [hVal]; refine ⟨BitVec.truncate 8 x13, ?_⟩
    rw [show (0#16 : BitVec 16) = BitVec.zeroExtend 16 0#8 from rfl, encodeLE_w16_bvInsertBits, sret_add16_add2]; rfl
  · rcases hInv with ⟨rfl, rfl, idx, hVal, rfl, rfl⟩; v5_vcgen; refine ⟨rfl, ?_⟩; simp only [hVal]; rw [sret_add16_add2]; rfl
  · rcases hInv with ⟨rfl, rfl, idx, hVal, rfl, rfl⟩; v5_vcgen; refine ⟨rfl, ?_⟩; simp only [hVal]; rw [sret_add16_add2]; rfl

private theorem j3 {k idx : Nat} (hJ : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k)
    (hle : idx ≤ bs.length) (hk : 32 * (bs.length - idx) + blk3Rank bs idx < k) (hV : utf8Validate bs = utf8ValidateAux idx (bs.drop idx)) :
    Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs 3 (loopArgs sretPtr slicePtr tablePtr bs.length idx) [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) :=
  hJ 3 (by decide) _ _ _ _ hk ⟨rfl, rfl, idx, hle, hV, rfl, rfl⟩

private theorem j3Adv {k idx : Nat} (hJ : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k)
    (hle : idx ≤ bs.length) (hk : 32 * (bs.length - idx) + 30 < k) (hV : utf8Validate bs = utf8ValidateAux idx (bs.drop idx)) :
    Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs 3 (loopArgs sretPtr slicePtr tablePtr bs.length idx) [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) :=
  j3 hJ hle (Nat.lt_of_le_of_lt (Nat.add_le_add_left (blk3Rank_le bs idx) _) hk) hV

private theorem j51 {k idx : Nat} {x13 : BitVec 64} (hJ : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k) (hk : 1 < k)
    (hV : utf8Validate bs = some { validUpTo := idx, errorLen := none }) :
    Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs 51 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 x13] [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) :=
  hJ 51 (by decide) _ _ _ 1 hk ⟨rfl, rfl, idx, x13, hV, rfl, rfl⟩

private theorem j53 {k idx : Nat} (hJ : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k) (hk : 1 < k)
    (hV : utf8Validate bs = some { validUpTo := idx, errorLen := some 1 }) :
    Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs 53 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 1#64] [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) :=
  hJ 53 (by decide) _ _ _ 1 hk ⟨rfl, rfl, idx, hV, rfl, rfl⟩

private theorem ascii_loop_ok (hSym0 : symAddr 0 = tablePtr) (hLen : bs.length < 2 ^ 64)
    (b : BlockId) (hb : b ∈ ([0, 3, 4, 8, 10, 11] : List BlockId)) (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat)
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k) (hInv : Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs b vs rs m k) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs) b vs rs m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hInv with ⟨rfl, rfl, rfl, rfl⟩; v5_vcgen_block
    · have hNil : bs = [] := by have hTo := congrArg BitVec.toNat (beq_iff_eq.mp hCond); simp [Nat.mod_eq_of_lt hLen] at hTo; exact hTo
      exact hJump 50 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, by simp [hNil, utf8Validate, utf8ValidateAux], rfl, rfl⟩
    · have hPos : 0 < bs.length := by cases hB : bs.length with | zero => exact absurd (by simp [hB]) (beq_eq_false_iff_ne.mp hCond) | succ _ => omega
      rw [fromUtf8X10_eq_ult]; v5_vcgen_block
      exact hJump 4 (by decide) _ _ _ (32 * (bs.length - 0) + blk4Rank bs 0) (by unfold blk4Rank; split <;> (try split) <;> omega)
        ⟨rfl, rfl, 0, hPos, by simp [utf8Validate], by simp [loopArgs, fromUtf8X11, hSym0], rfl⟩
  · rcases hInv with ⟨rfl, rfl, idx, hle, hVal, rfl, rfl⟩; v5_vcgen_block
    · have hEq : idx = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
      have := blk3Rank_ge2 bs idx
      exact hJump 50 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, by rw [hVal, hEq, List.drop_length]; simp [utf8ValidateAux], rfl, rfl⟩
    · have hlt := bv64_ule_ofNat_false hLen (by omega) hCond
      exact hJump 4 (by decide) _ _ _ (32 * (bs.length - idx) + blk4Rank bs idx) (by unfold blk3Rank blk4Rank; simp [hlt]; split <;> omega) ⟨rfl, rfl, idx, hlt, hVal, rfl, rfl⟩
  · rcases hInv with ⟨rfl, rfl, idx, hlt, hVal, rfl, rfl⟩; v5_vcgen_block
    · have h80 : 0x80 ≤ (bs[idx]'hlt).toNat := by rw [bv8_sxt_bit31_iff] at hCond; exact of_decide_eq_true hCond
      exact hJump 14 (by decide) _ _ _ (32 * (bs.length - idx) + 18) (by unfold blk4Rank; simp [hlt, Nat.not_lt.mpr h80]) ⟨rfl, rfl, idx, hlt, h80, hVal, rfl, rfl⟩
    · have hAsc : (bs[idx]'hlt).toNat < 0x80 := by rw [bv8_sxt_bit31_iff] at hCond; exact Nat.lt_of_not_le (of_decide_eq_false hCond)
      v5_vcgen_block
      · exact hJump 8 (by decide) _ _ _ (32 * (bs.length - idx) + 27) (by unfold blk4Rank; simp [hlt, hAsc]) ⟨rfl, rfl, idx, by omega, hVal, rfl, rfl⟩
      · buf_enter; buf_pure; rw [bv64_add_ofNat_eq]
        exact j3Adv hJump (by omega) (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, utf8ValidateAux_step_ascii hAsc])
  · rcases hInv with ⟨rfl, rfl, idx, hle, hVal, rfl, rfl⟩; v5_vcgen_block
    · exact hJump 10 (by decide) _ _ _ (32 * (bs.length - idx) + 25) (by omega) ⟨rfl, rfl, idx, hle, hVal, rfl, rfl⟩
    · have h16 : idx + 16 ≤ bs.length := idx_add16_le_of_lt_x10 hLen hle (by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), decide_eq_false_iff_not, Nat.not_le] at hCond; exact hCond)
      v5_vcgen_block
      · buf_enter; buf_pure; rw [bv64_add_ofNat_eq]
        refine hJump 8 (by decide) _ _ _ (32 * (bs.length - (idx + 16)) + 27) (by omega) ⟨rfl, rfl, idx + 16, h16, ?_, rfl, rfl⟩
        let chunk := (bs.drop idx).take 16
        have hCL : chunk.length = 16 := by simp [chunk]; omega
        have hO8 : (slicePtr + BitVec.ofNat 64 idx + 8#64 - slicePtr).toNat = idx + 8 := by
          rw [show slicePtr + BitVec.ofNat 64 idx + 8#64 - slicePtr = BitVec.ofNat 64 (idx + 8) by rw [← bv64_add_ofNat_eq]; bv_solve, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hSwar : (((word64OfBytesLE (chunk.drop 8) 0 ||| word64OfBytesLE (chunk.take 8) 0) &&& 0x8080808080808080#64) == 0#64) = true := by
          rw [show chunk.take 8 = (bs.drop idx).take 8 by simp [chunk, List.take_take],
              show chunk.drop 8 = (bs.drop (idx + 8)).take 8 by simp [chunk, List.drop_take, List.drop_drop],
              ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega : idx + 8 ≤ bs.length),
              ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega : (idx + 8) + 8 ≤ bs.length),
              AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64]
          rwa [hO8] at hCond
        rw [hVal]; refine utf8ValidateAux_advance_ascii bs 16 idx h16 fun i hi hi16 => ?_
        rw [show bs[idx + i]'hi = chunk[i]'(by omega) by simp [chunk]]; exact swar16_all_ascii_of_tst_zero hCL hSwar i hi16
      · exact hJump 10 (by decide) _ _ _ (32 * (bs.length - idx) + 25) (by omega) ⟨rfl, rfl, idx, hle, hVal, rfl, rfl⟩
  · rcases hInv with ⟨rfl, rfl, idx, hle, hVal, rfl, rfl⟩; v5_vcgen_block
    · have hEq : idx = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
      exact j3 hJump hle (by unfold blk3Rank; simp [hEq]) hVal
    · exact hJump 11 (by decide) _ _ _ (32 * (bs.length - idx) + 24) (by omega) ⟨rfl, rfl, idx, bv64_ule_ofNat_false hLen (by omega) hCond, hVal, rfl, rfl⟩
  · rcases hInv with ⟨rfl, rfl, idx, hlt, hVal, rfl, rfl⟩; v5_vcgen_block
    · have h80 : 0x80 ≤ (bs[idx]'hlt).toNat := by rw [bv8_sxt_bit31_iff] at hCond; exact of_decide_eq_true hCond
      exact j3 hJump (by omega) (by unfold blk3Rank; simp [hlt, Nat.not_lt.mpr h80]) hVal
    · have hAsc : (bs[idx]'hlt).toNat < 0x80 := by rw [bv8_sxt_bit31_iff] at hCond; exact Nat.lt_of_not_le (of_decide_eq_false hCond)
      v5_vcgen_block
      · rw [bv64_add_ofNat_eq] at hCond ⊢
        have hlt1 : idx + 1 < bs.length := by
          have hNe : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 (idx + 1) := by simpa [bne_iff_ne] using hCond
          cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with | inl h => exact h | inr h => exact absurd (congrArg (BitVec.ofNat 64) h.symm) hNe
        exact hJump 11 (by decide) _ _ _ (32 * (bs.length - (idx + 1)) + 24) (by omega)
          ⟨rfl, rfl, idx + 1, hlt1, by rw [hVal, List.drop_eq_getElem_cons hlt, utf8ValidateAux_step_ascii hAsc], rfl, rfl⟩
      · rw [bv64_add_ofNat_eq] at hCond
        have hEq1 : idx + 1 = bs.length := by
          have hTo := congrArg BitVec.toNat (by simpa [bne_eq_false_iff_eq] using hCond : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (idx + 1))
          simp [Nat.mod_eq_of_lt hLen, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)] at hTo; omega
        buf_enter; buf_pure
        exact hJump 50 (by decide) _ _ _ 1 (by omega)
          ⟨rfl, rfl, by rw [hVal, List.drop_eq_getElem_cons hlt, utf8ValidateAux_step_ascii hAsc, hEq1, List.drop_length]; simp [utf8ValidateAux], rfl, rfl⟩

private theorem blk17_ok (hLen : bs.length < 2 ^ 64) {idx : Nat} (hlt : idx < bs.length)
    (hc2 : 0xC2 ≤ (bs[idx]'hlt).toNat) (hdf : (bs[idx]'hlt).toNat ≤ 0xDF) (hVal : utf8Validate bs = utf8ValidateAux idx (bs.drop idx))
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs (32 * (bs.length - idx) + 18)) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs)
      17 (loopArgs sretPtr slicePtr tablePtr bs.length idx) [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) := by
  v5_vcgen_block
  · rw [bv64_add_ofNat_eq] at hCond; have hEq1 : idx + 1 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
    exact j51 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, hEq1, List.drop_length, utf8ValidateAux_singleton_eof idx ⟨hc2, by omega⟩])
  · rw [bv64_add_ofNat_eq] at hCond ⊢; have hlt1 := bv64_ule_ofNat_false hLen (by omega) hCond
    v5_vcgen_block
    · rw [sxt32_add65_gt_iff] at hCond; buf_enter; buf_pure; buf_enter; buf_pure
      exact j53 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1, utf8ValidateAux_2byte hc2 hdf, bool_not_true hCond]; rfl)
    · rw [sxt32_add65_gt_iff] at hCond; buf_enter; buf_pure; rw [bv64_add_ofNat_eq]
      exact j3Adv hJump (by omega) (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1, utf8ValidateAux_2byte hc2 hdf, bool_not_false hCond]; rfl)

private theorem blk20_ok (hLen : bs.length < 2 ^ 64) {idx : Nat} (hlt : idx < bs.length)
    (he0 : 0xE0 ≤ (bs[idx]'hlt).toNat) (hef : (bs[idx]'hlt).toNat ≤ 0xEF) (hVal : utf8Validate bs = utf8ValidateAux idx (bs.drop idx))
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs (32 * (bs.length - idx) + 18)) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs)
      20 (loopArgs sretPtr slicePtr tablePtr bs.length idx ++ [.int .w64 ((bs[idx]'hlt).zeroExtend 64)]) [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) := by
  v5_vcgen_block
  · rw [bv64_add_ofNat_eq] at hCond; have hEq1 : idx + 1 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
    exact j51 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, hEq1, List.drop_length, utf8ValidateAux_singleton_eof idx ⟨by omega, by omega⟩])
  · rw [bv64_add_ofNat_eq] at hCond ⊢; have hlt1 := bv64_ule_ofNat_false hLen (by omega) hCond
    have hDrop := hVal.trans (by rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1, utf8ValidateAux_3byte he0 hef])
    v5_vcgen_block
    · rw [trunc32_zext64_bv8, zext32_eq_nat _ _ (by decide)] at hCond; have hb0 := of_decide_eq_true hCond
      buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, zext32_and_e0_eq_a0] at hb1)
      · exact hJump 46 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hb0, hb1] using hDrop, rfl, rfl⟩
      · buf_enter; buf_pure; buf_enter; buf_pure; exact j53 hJump (by omega) (by simpa [hb0, Bool.eq_false_iff.mpr hb1] using hDrop)
    · rw [trunc32_zext64_bv8, zext32_eq_nat _ _ (by decide)] at hCond; have hneE0 := of_decide_eq_false hCond
      buf_enter; buf_pure; buf_branch
      · rename_i hneED; rw [trunc32_zext64_bv8, zext32_ne_nat _ _ (by decide)] at hneED; have hneED' := of_decide_eq_true hneED
        buf_enter; buf_pure; buf_branch
        · rename_i hnotE1; rw [trunc32_zext64_bv8, zext32_sub_e1_ule_12] at hnotE1; have := of_decide_eq_true hnotE1
          buf_enter; buf_pure; buf_branch
          · rename_i hDead; rw [trunc32_zext64_bv8, zext32_and_fe_ne_ee] at hDead; have := of_decide_eq_true hDead; omega
          · buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, shl24_ashr24_bv8, sxt32_add64_lt_iff] at hb1)
            · exact hJump 46 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hneE0, hneED', hb1] using hDrop, rfl, rfl⟩
            · exact hJump 49 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, idx, 1, by omega, by simpa [hneE0, hneED', Bool.eq_false_iff.mpr hb1] using hDrop, rfl, rfl⟩
        · buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, shl24_ashr24_bv8, sxt32_add64_lt_iff] at hb1)
          · exact hJump 46 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hneE0, hneED', hb1] using hDrop, rfl, rfl⟩
          · buf_enter; buf_pure; buf_enter; buf_pure; exact j53 hJump (by omega) (by simpa [hneE0, hneED', Bool.eq_false_iff.mpr hb1] using hDrop)
      · rename_i heqED; rw [trunc32_zext64_bv8, zext32_ne_nat _ _ (by decide)] at heqED
        have hb0 : (bs[idx]'hlt).toNat = 0xED := by have h := of_decide_eq_false (Bool.eq_false_iff.mpr heqED); simp at h; exact h
        buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, shl24_ashr24_bv8, sxt32_add97_gt_iff] at hb1)
        · buf_enter; buf_pure; buf_enter; buf_pure; exact j53 hJump (by omega) (by simpa [hb0, bool_not_true hb1] using hDrop)
        · exact hJump 46 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hb0, bool_not_false (Bool.eq_false_iff.mpr hb1)] using hDrop, rfl, rfl⟩

private theorem blk25_ok (hLen : bs.length < 2 ^ 64) {idx : Nat} (hlt : idx < bs.length)
    (hf0 : 0xF0 ≤ (bs[idx]'hlt).toNat) (hf4 : (bs[idx]'hlt).toNat ≤ 0xF4) (hVal : utf8Validate bs = utf8ValidateAux idx (bs.drop idx))
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs (32 * (bs.length - idx) + 18)) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs)
      25 (loopArgs sretPtr slicePtr tablePtr bs.length idx ++ [.int .w64 ((bs[idx]'hlt).zeroExtend 64)]) [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) := by
  v5_vcgen_block
  · rw [bv64_add_ofNat_eq] at hCond; have hEq1 : idx + 1 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
    exact j51 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, hEq1, List.drop_length, utf8ValidateAux_singleton_eof idx ⟨by omega, by omega⟩])
  · rw [bv64_add_ofNat_eq] at hCond ⊢; have hlt1 := bv64_ule_ofNat_false hLen (by omega) hCond
    have hDrop := hVal.trans (by rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1, utf8ValidateAux_4byte hf0 hf4])
    v5_vcgen_block
    · rw [trunc32_zext64_bv8, zext32_eq_nat _ _ (by decide)] at hCond; have hb0 := of_decide_eq_true hCond
      buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, zext32_sub_90_ult_30] at hb1)
      · exact hJump 39 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hb0, hb1] using hDrop, rfl, rfl⟩
      · buf_enter; buf_pure; buf_enter; buf_pure; exact j53 hJump (by omega) (by simpa [hb0, Bool.eq_false_iff.mpr hb1] using hDrop)
    · rw [trunc32_zext64_bv8, zext32_eq_nat _ _ (by decide)] at hCond; have hneF0 := of_decide_eq_false hCond
      buf_enter; buf_pure; buf_branch
      · rename_i hneF4; rw [trunc32_zext64_bv8, zext32_ne_nat _ _ (by decide)] at hneF4; have hneF4' := of_decide_eq_true hneF4
        buf_enter; buf_pure; buf_branch
        · rename_i hDead; rw [trunc32_zext64_bv8, zext32_sub_f1_ult_2] at hDead; have := of_decide_eq_true hDead; omega
        · buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, shl24_ashr24_bv8, sxt32_add64_lt_iff] at hb1)
          · exact hJump 39 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hneF0, hneF4', hb1] using hDrop, rfl, rfl⟩
          · exact hJump 49 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, idx, 1, by omega, by simpa [hneF0, hneF4', Bool.eq_false_iff.mpr hb1] using hDrop, rfl, rfl⟩
      · rename_i heqF4; rw [trunc32_zext64_bv8, zext32_ne_nat _ _ (by decide)] at heqF4
        have hb0 : (bs[idx]'hlt).toNat = 0xF4 := by have h := of_decide_eq_false (Bool.eq_false_iff.mpr heqF4); simp at h; exact h
        buf_enter; buf_pure; buf_branch <;> (rename_i hb1; rw [trunc32_zext64_bv8, shl24_ashr24_bv8, sxt32_add113_gt_iff] at hb1)
        · buf_enter; buf_pure; buf_enter; buf_pure; exact j53 hJump (by omega) (by simpa [hb0, bool_not_true hb1] using hDrop)
        · exact hJump 39 (by decide) _ _ _ (32 * (bs.length - idx) + 10) (by omega) ⟨rfl, rfl, idx, hlt1, by simpa [hb0, bool_not_false (Bool.eq_false_iff.mpr hb1)] using hDrop, rfl, rfl⟩

private theorem blk14_ok (hLen : bs.length < 2 ^ 64) (hTableLen : tableBs.length = 256)
    (hTableByte : ∀ b : BitVec 8, tableBs[b.toNat]'(by omega) = utf8WidthByte b)
    (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat)
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k) (hInv : Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs 14 vs rs m k) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs) 14 vs rs m := by
  rcases hInv with ⟨rfl, rfl, idx, hlt, h80, hVal, rfl, rfl⟩; v5_vcgen_block
  · simp only [and_ff_sxt_toNat, hTableByte, zext64_sxt32_and_ff] at hCond ⊢; rw [zext32_eq_nat _ _ (by decide)] at hCond
    have ⟨hf0, hf4⟩ := (utf8WidthByte_cases _ h80).1 (BitVec.eq_of_toNat_eq (of_decide_eq_true hCond))
    exact blk25_ok hLen hlt hf0 hf4 hVal hJump
  · simp only [and_ff_sxt_toNat, hTableByte, zext64_sxt32_and_ff] at hCond ⊢
    have hne4 : utf8WidthByte (bs[idx]'hlt) ≠ 4#8 := fun h => by simp [h] at hCond
    buf_enter; buf_pure; buf_branch
    · rename_i hC3; rw [trunc32_zext64_bv8, zext32_eq_nat _ _ (by decide)] at hC3
      have ⟨he0, hef⟩ := (utf8WidthByte_cases _ h80).2.1 (BitVec.eq_of_toNat_eq (of_decide_eq_true hC3))
      exact blk20_ok hLen hlt he0 hef hVal hJump
    · rename_i hC3; have hne3 : utf8WidthByte (bs[idx]'hlt) ≠ 3#8 := fun h => by simp [h] at hC3
      buf_enter; buf_pure; buf_branch
      · rename_i hC2; have hne2 : utf8WidthByte (bs[idx]'hlt) ≠ 2#8 := fun h => by simp [h] at hC2
        have ⟨hc2, he3, hf4⟩ := (utf8WidthByte_cases _ h80).2.2.2 hne4 hne3 hne2
        buf_enter; buf_pure; exact j53 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt, utf8ValidateAux, utf8StepChar_invalid_lead ⟨h80, by omega⟩])
      · rename_i hC2; rw [trunc32_zext64_bv8, zext32_ne_nat _ _ (by decide)] at hC2
        have hw2 : utf8WidthByte (bs[idx]'hlt) = 2#8 := by have h := of_decide_eq_false (Bool.eq_false_iff.mpr hC2); simp at h; exact BitVec.eq_of_toNat_eq h
        have ⟨hc2, hdf⟩ := (utf8WidthByte_cases _ h80).2.2.1 hw2
        exact blk17_ok hLen hlt hc2 hdf hVal hJump

private theorem blk39_46_ok (hLen : bs.length < 2 ^ 64) (b : BlockId) (hb : b ∈ ([39, 46] : List BlockId))
    (vs : List Val) (rs : RegEnv) (m : BufMem) (k : Nat)
    (hJump : JumpHyp symAddr ab slicePtr tablePtr sretPtr dq bs tableBs k) (hInv : Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs b vs rs m k) :
    BufReaches (promoteFn rtFromUtf8_l2 Mem2RegPlan.empty) symAddr ab 0#64 (Utf8Stop slicePtr tablePtr sretPtr dq bs tableBs) b vs rs m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · rcases hInv with ⟨rfl, rfl, idx, hlt1, hVal, rfl, rfl⟩; v5_vcgen_block
    · rw [bv64_add_ofNat_eq] at hCond; have hEq2 : idx + 2 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
      exact j51 hJump (by omega) (by rw [hVal, hEq2, List.drop_length]; rfl)
    · rw [bv64_add_ofNat_eq] at hCond ⊢; have hlt2 := bv64_ule_ofNat_false hLen (by omega) hCond
      v5_vcgen_block
      · rw [sxt32_add65_gt_iff] at hCond; buf_enter; buf_pure
        exact hJump 49 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, idx, 2, by omega, by rw [hVal, List.drop_eq_getElem_cons hlt2]; simp only [utf8Tail4, bool_not_true hCond, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
      · rw [sxt32_add65_gt_iff] at hCond; have hC2 := bool_not_false hCond
        buf_enter; buf_pure; buf_branch
        · rename_i hC3; rw [bv64_add_ofNat_eq] at hC3; have hEq3 : idx + 3 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hC3; omega
          exact j51 hJump (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt2, show idx + 2 + 1 = bs.length by omega, List.drop_length]; simp only [utf8Tail4, hC2, ↓reduceIte])
        · rename_i hC3; rw [bv64_add_ofNat_eq] at hC3 ⊢; have hlt3 := bv64_ule_ofNat_false hLen (by omega) (Bool.eq_false_iff.mpr hC3)
          have hD3 : List.drop (idx + 2 + 1) bs = bs[idx + 3]'hlt3 :: bs.drop (idx + 4) := List.drop_eq_getElem_cons hlt3
          v5_vcgen_block
          · rw [sxt32_add64_lt_iff] at hCond; buf_enter; buf_pure; rw [bv64_add_ofNat_eq]
            exact j3Adv hJump (by omega) (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt2, hD3]; simp only [utf8Tail4, hC2, hCond, ↓reduceIte])
          · rw [sxt32_add64_lt_iff] at hCond; buf_enter; buf_pure
            exact hJump 54 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, idx, by rw [hVal, List.drop_eq_getElem_cons hlt2, hD3]; simp only [utf8Tail4, hC2, hCond, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
  · rcases hInv with ⟨rfl, rfl, idx, hlt1, hVal, rfl, rfl⟩; v5_vcgen_block
    · rw [bv64_add_ofNat_eq] at hCond; have hEq2 : idx + 2 = bs.length := by have := bv64_ule_ofNat_true hLen (by omega) hCond; omega
      exact j51 hJump (by omega) (by rw [hVal, hEq2, List.drop_length]; rfl)
    · rw [bv64_add_ofNat_eq] at hCond ⊢; have hlt2 := bv64_ule_ofNat_false hLen (by omega) hCond
      v5_vcgen_block
      · rw [sxt32_add65_gt_iff] at hCond; buf_enter; buf_pure
        exact hJump 49 (by decide) _ _ _ 1 (by omega) ⟨rfl, rfl, idx, 2, by omega, by rw [hVal, List.drop_eq_getElem_cons hlt2]; simp only [utf8Tail3, bool_not_true hCond, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
      · rw [sxt32_add65_gt_iff] at hCond; buf_enter; buf_pure; rw [bv64_add_ofNat_eq]
        exact j3Adv hJump (by omega) (by omega) (by rw [hVal, List.drop_eq_getElem_cons hlt2]; simp only [utf8Tail3, bool_not_false hCond, ↓reduceIte])

end CfgSteps

/-! ## Whole-CFG `BufReaches` Assembly & `AbiCallOk` Export -/

private theorem rtFromUtf8_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac) (bs tableBs : List (BitVec 8))
    (hSym0 : symAddr 0 = tablePtr) (hLen : bs.length < 2 ^ 64) (hTableLen : tableBs.length = 256)
    (hTableByte : ∀ b : BitVec 8, tableBs[b.toNat]'(by omega) = utf8WidthByte b) :
    Utf8Reach symAddr ab slicePtr tablePtr sretPtr dq bs tableBs
      0 [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length)] [] (utf8InitMem slicePtr tablePtr sretPtr dq bs tableBs) :=
  BufReaches.of_cfgTable_blocks utf8Cutpoints (Utf8Inv slicePtr tablePtr sretPtr dq bs tableBs)
    (fun b hb => by
      revert b hb; v5_cfg_cases <;> first
      | exact ascii_loop_ok hSym0 hLen _ (by decide) _ _ _ _ hJump hInv
      | exact blk14_ok hLen hTableLen hTableByte _ _ _ _ hJump hInv
      | exact blk39_46_ok hLen _ (by decide) _ _ _ _ hJump hInv
      | exact exits_ok _ (by decide) _ _ _ _ hInv)
    0 (by decide) _ [] _ (32 * bs.length + 32) ⟨rfl, rfl, rfl, rfl⟩

private theorem utf8_err_post_entails (slicePtr tablePtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs tableBs : List (BitVec 8)) (idx : Nat) (tag b17 : BitVec 8) :
    (interpBufMem arm64V4Arch.logic (utf8ErrMem slicePtr tablePtr sretPtr dq bs tableBs idx tag b17) ∗ AtomSep.emp) ⊢
      |==> (AtomSep.emp ∗ (ptsTo slicePtr dq bs ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
        ptsToU8 (sretPtr + 16#64) .full tag ∗ ptsToU8 (sretPtr + 17#64) .full b17 ∗ ptsToUninit (sretPtr + 18#64) 6)) := by
  simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_uninit, ProofLib.Arm64.V5.interpBufMem_arm64_nil, Val.encodeLE]
  have hPair : ptsTo (sretPtr + 16#64) .full [tag, b17] ⊢ ptsToU8 (sretPtr + 16#64) .full tag ∗ ptsToU8 (sretPtr + 17#64) .full b17 := by
    have hA := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := [tag]) (bs2 := [b17]) (by simp)
    simpa [ptsToU8, show sretPtr + 16#64 + 1#64 = sretPtr + 17#64 by bv_solve] using Entails.of_eq hA
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hPair)))))) ?_
  change (ptsTo slicePtr dq bs ∗ ptsTo tablePtr .discarded tableBs ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
    (ptsToU8 (sretPtr + 16#64) .full tag ∗ ptsToU8 (sretPtr + 17#64) .full b17) ∗ ptsToUninit (sretPtr + 18#64) 6 ∗ AtomSep.emp) ∗ AtomSep.emp ⊢ _
  sep_cancel

theorem from_utf8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs) := by
  rw [hpl.sym_from_utf8]
  let tablePtr := pl.atomAddr utf8TableAtom.id
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => tablePtr) rtFromUtf8_ccTable
  have hCode : ctx ⊢ CodeAtomLoaded utf8Atom pl := Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hTable : ctx ⊢ ptsTo tablePtr .discarded utf8TableAtom.bytes := by
    refine Entails.trans (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel : RuntimeLoadedCtx pl ⊢ RODataAtomLoaded utf8TableAtom pl)) ?_
    have hSl := RODataAtomLoaded.to_ptsTo_slice (atom := utf8TableAtom) (pl := pl) (off := 0) (len := 256)
      (hnorel := rfl) (hlen := utf8_table_length) (hsub := by decide)
    rw [show (utf8TableAtom.bytes.drop 0).take 256 = utf8TableAtom.bytes from List.take_of_length_le (Nat.le_of_eq utf8_table_length),
      show pl.atomAddr utf8TableAtom.id + BitVec.ofNat 64 0 = tablePtr by dsimp only [tablePtr]; bv_solve] at hSl
    exact hSl
  have hVen : ctx ⊢ AtomVeneersLoaded utf8Atom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hLower := rtFromUtf8_lowerSound onExit pl ctx envCtx hCode hVen (by
    intro desc hMem; simp only [rtFromUtf8_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
    simp only [envCtx, Arm64EnvCtx.empty, tablePtr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, utf8TableAtom]; bv_solve)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => ⌜args = [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧ bs.length < 2 ^ 64⌝ ∗
        ptsTo slicePtr dq bs ∗ ptsTo tablePtr .discarded utf8TableAtom.bytes ∗ ptsToUninit sretPtr 24
      post := fun _ _ => ptsTo slicePtr dq bs ∗ FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs) }
  have hBase := abiCallOk_of_funcIR_promoted_noKept_noTpidr (checkMem2Reg_empty rtFromUtf8_l2) rfl hLower v4Spec (fun args ab _ => by
    dsimp only [v4Spec]; refine pure_sepConj_elim_left fun ⟨hArgs, hLen⟩ => ?_; subst hArgs
    have hReach := rtFromUtf8_bufReaches envCtx.symAddr ab slicePtr tablePtr sretPtr dq bs utf8TableAtom.bytes rfl hLen utf8_table_length utf8_table_byte
    refine Entails.trans ?_ (arm64WpPromotedBlock_of_bufReaches (checkMem2Reg_empty rtFromUtf8_l2) (F := AtomSep.emp) hReach (fun _ _ _ _ h => nomatch h.1) ?_)
    · have hSplit : ptsToUninit sretPtr 24 ⊢ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 := by
        rw [ptsToUninit_split sretPtr 8 16 (by decide), ptsToUninit_split (sretPtr + 8#64) 8 8 (by decide), show sretPtr + 8#64 + 8#64 = sretPtr + 16#64 by bv_solve]; exact Entails.rfl
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hSplit)) ?_
      simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_uninit, ProofLib.Arm64.V5.interpBufMem_arm64_nil]; sep_perm
    · intro vals nrs m' ⟨_, hMem⟩
      rw [ProofLib.Core.V5.planKeptRes_eq_emp_of_nil _ _ _ _ rfl]
      cases hV : utf8Validate bs with
      | none =>
        rw [hV] at hMem; subst hMem
        simp only [FromUtf8ResultOwn, ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil, Val.encodeLE]
        refine Entails.trans ?_ (bupd_intro _)
        change (ptsTo slicePtr dq bs ∗ ptsTo tablePtr .discarded utf8TableAtom.bytes ∗ ptsToU64 sretPtr .full 0#64 ∗
          ptsToU64 (sretPtr + 8#64) .full slicePtr ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ AtomSep.emp) ∗ AtomSep.emp ⊢
          AtomSep.emp ∗ (ptsTo slicePtr dq bs ∗ ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full slicePtr ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length))
        sep_cancel
      | some err =>
        cases err with
        | mk idx errLen =>
          cases errLen with
          | none =>
            rw [hV] at hMem; rcases hMem with ⟨junk17, rfl⟩
            refine Entails.trans (utf8_err_post_entails slicePtr tablePtr sretPtr dq bs utf8TableAtom.bytes idx 0#8 junk17) ?_
            simp only [FromUtf8ResultOwn]
            exact bupd_mono (sepConj_mono_right _ (sepConj_mono_right _
              (sepExists_intro (fun j => ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
                ptsToU8 (sretPtr + 16#64) .full 0#8 ∗ ptsToU8 (sretPtr + 17#64) .full j ∗ ptsToUninit (sretPtr + 18#64) 6) junk17)))
          | some errK =>
            rw [hV] at hMem; subst hMem; simp only [FromUtf8ResultOwn]
            exact utf8_err_post_entails slicePtr tablePtr sretPtr dq bs utf8TableAtom.bytes idx 1#8 (BitVec.ofNat 8 errK))
  rw [AbiCallOk.def_iff] at hBase ⊢; intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hBase rb cap hsp (Nat.zero_le cap))
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, fromUtf8Spec, v4Spec]
  have hDup : ctx ⊢ ctx ∗ ptsTo tablePtr .discarded utf8TableAtom.bytes := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hTable)
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  let preP : Prop := rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = sretPtr ∧
    slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64
  refine Entails.trans (by sep_perm : (ctx ∗ ptsTo tablePtr .discarded utf8TableAtom.bytes) ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      (⌜preP⌝ ∗ ptsTo slicePtr dq bs ∗ ptsToUninit sretPtr 24) ⊢ ⌜preP⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      ptsTo slicePtr dq bs ∗ ptsTo tablePtr .discarded utf8TableAtom.bytes ∗ ptsToUninit sretPtr 24)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hne0, hbd, _, _, _⟩ => ?_
  have hLen : bs.length < 2 ^ 64 := by
    have hPos : 0 < slicePtr.toNat := by cases h0 : slicePtr.toNat with | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hne0 | succ _ => omega
    omega
  have hArgs : readCallConvArgs rtFromUtf8_cc rb = [.int .w64 sretPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
    rw [← hx8, ← hx0, ← hx1]; rfl
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hArgs, hLen⟩ Entails.rfl)))); sep_perm

end LibsignalBinary.Proofs.Runtime.Utf8Step
