/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `bv128Xor` entry (lane L1b)

Untrusted. Straight-line, branch-free, macro-free entry for `AtomicPureOp.bv128Xor` at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBvXor

open _root_.MainSecurity (BitCodec RAMInstr RAMCfg RAMData RAMBinOp Fits wordsFor wordBits
  unpackWords)
open _root_.ReductionDsl (Sig Ops Ty AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 storeFin upd3_hp upd3_hp1)
open Computational.Proofs.WordRAM.Compile.Templates.ScalarWord (q6 q7 q8 q9 q10 Pres two_pow_half
  boxCode boxCode_facts gen_sw)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (swOp fits_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (wordsFor_one unpackWords_one
  encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (FinW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (singleTbl_OK singleTbl_bnd)

/-! ## 1. Bit-packing XOR lemmas -/

private theorem encode_bv_xor {n : Nat} (a b : BitVec n) :
    BitCodec.encode (a ^^^ b) = List.zipWith bne (BitCodec.encode a) (BitCodec.encode b) := by
  apply List.ext_getElem
  · simp [BitCodec.encode]
  · intro i _ _; simp only [BitCodec.encode, List.getElem_ofFn, List.getElem_zipWith, BitVec.getLsbD_xor]

private theorem wordBits_mask128_xor_take {w : Nat} (_hw128 : 128 ≤ w) (wx wy : Nat) :
    (wordBits w ((wx % 2 ^ 128) ^^^ (wy % 2 ^ 128))).take 128 =
      List.zipWith bne ((wordBits w wx).take 128) ((wordBits w wy).take 128) := by
  apply List.ext_getElem
  · simp [wordBits]
  · intro i h1 _
    simp only [List.length_take, wordBits, List.length_ofFn] at h1
    simp only [List.getElem_take, wordBits, List.getElem_ofFn, List.getElem_zipWith,
      Nat.testBit_xor, Nat.testBit_mod_two_pow, decide_eq_true (show i < 128 by omega), Bool.true_and]

private theorem wordBits_maskW_xor (w wx wy : Nat) :
    wordBits w ((wx % 2 ^ w) ^^^ (wy % 2 ^ w)) = List.zipWith bne (wordBits w wx) (wordBits w wy) := by
  apply List.ext_getElem
  · simp [wordBits]
  · intro i h1 _
    simp only [wordBits, List.length_ofFn] at h1
    simp only [wordBits, List.getElem_ofFn, List.getElem_zipWith, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, decide_eq_true h1, Bool.true_and]

theorem wordsFor_two_128 {w : Nat} (hw : 64 ≤ w) (hlt : w < 128) : wordsFor w 128 = 2 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem unpackWords_two_128 {w : Nat} (mem : Nat → Nat) (a : Nat) (hw : 64 ≤ w) (hlt : w < 128) :
    unpackWords w mem a 128 = (wordBits w (mem a) ++ wordBits w (mem (a + 1))).take 128 := by
  unfold unpackWords; rw [wordsFor_two_128 hw hlt, show List.range 2 = [0, 1] from rfl]; simp

/-! ## 2. One-word (`128 ≤ w`) and two-word (`64 ≤ w < 128`) finishers -/

@[expose] def bvXor1Load (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++
    [.load r2 r5, .const q6 1, .bin .add r4 r5 q6, .load r3 r4,
     .bin .add r2 r2 q6, .load r2 r2, .bin .add r3 r3 q6, .load r3 r3]

@[expose] def bvXor1Calc : List (RAMInstr numRegs) :=
  [.const q7 7, .bin .shiftLeft q7 q6 q7, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
   .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .bin .and r2 r2 q10, .bin .and r3 r3 q10,
   .bin .xor r2 r2 r3]

@[expose] def bvXorFin1 (dst : Nat) : List (RAMInstr numRegs) :=
  bvXor1Load dst ++ bvXor1Calc ++ boxCode ++ storeSlot r5 r4 dst

@[expose] def bvXor2Mask (w : Nat) : List (RAMInstr numRegs) :=
  [.const q7 w, .const q6 1, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
   .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .const q7 7, .bin .shiftLeft q7 q6 q7]

@[expose] def bvXor2Ptrs (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r5 r4 (dst + 1) ++ [.load q8 r5, .bin .add r4 r5 q6, .load q9 r4]

@[expose] def bvXor2Step (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.bin .add q8 q8 q6, .load d q8, .bin .and d d q10,
   .bin .add q9 q9 q6, .load r4 q9, .bin .and r4 r4 q10, .bin .xor d d r4]

@[expose] def box3Code : List (RAMInstr numRegs) :=
  [.copy r5 regHp, .const r4 3, .bin .add regHp regHp r4, .store r5 q7,
   .bin .add r4 r5 q6, .store r4 r2, .bin .add r4 r4 q6, .store r4 r3]

@[expose] def bvXorFin2 (w dst : Nat) : List (RAMInstr numRegs) :=
  bvXor2Mask w ++ bvXor2Ptrs dst ++ bvXor2Step r2 ++ bvXor2Step r3 ++ box3Code ++ storeSlot r5 r4 dst

@[expose] def bvXorFin (w dst : Nat) : List (RAMInstr numRegs) :=
  if w < 128 then bvXorFin2 w dst else bvXorFin1 dst

@[expose] def bvXorLen (w : Nat) : Nat := if w < 128 then 39 else 30

@[simp] theorem bvXorFin_length (w dst : Nat) : (bvXorFin w dst).length = bvXorLen w := by
  unfold bvXorFin bvXorLen; split_ifs <;> rfl

private theorem bvXor1Load_facts {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (hd1 : Fits w (dst + 1)) (hfa1 : Fits w (c.data.regs regFp + (dst + 1))) (hf1 : Fits w 1)
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hpx1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) + 1))
    (hpy1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1)) :
    let p := c.data.mem (c.data.regs regFp + (dst + 1))
    SafeAll w (bvXor1Load dst) c ∧
    (execs (bvXor1Load dst) c).data.regs r2 = c.data.mem (c.data.mem p + 1) ∧
    (execs (bvXor1Load dst) c).data.regs r3 = c.data.mem (c.data.mem (p + 1) + 1) ∧
    (execs (bvXor1Load dst) c).data.regs q6 = 1 ∧ Pres c (execs (bvXor1Load dst) c) := by
  dsimp only; unfold bvXor1Load
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
    Function.update_apply, q6, r2, r3, r4, r5, regFp, regHp, loadSlot,
    List.cons_append, List.nil_append, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff] at *
  and_intros <;> first | rfl | assumption

private theorem bvXor1Calc_facts {w : Nat} (hw128 : 128 ≤ w) (c : RAMCfg numRegs)
    (h6 : c.data.regs q6 = 1) :
    SafeAll w bvXor1Calc c ∧
    (execs bvXor1Calc c).data.regs r2 = (c.data.regs r2 % 2 ^ 128) ^^^ (c.data.regs r3 % 2 ^ 128) ∧
    (execs bvXor1Calc c).data.regs q7 = 128 ∧ Pres c (execs bvXor1Calc c) := by
  have hPw : (2 : Nat) ^ 128 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw128
  have hm2 : c.data.regs r2 % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have hm3 : c.data.regs r3 % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have hxor : (c.data.regs r2 % 2 ^ 128) ^^^ (c.data.regs r3 % 2 ^ 128) < 2 ^ 128 := Nat.xor_lt_two_pow hm2 hm3
  unfold bvXor1Calc
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
    Function.update_apply, q6, q7, q8, q9, q10, r2, r3, regFp, regHp,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, and_true, Nat.reduceEqDiff] at *
  rw [h6, show (1 : Nat) <<< 7 = 128 by norm_num, show (1 : Nat) <<< (128 - 1) = 2 ^ 127 by norm_num,
    show (2 : Nat) ^ 127 - 1 + 2 ^ 127 = 2 ^ 128 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hP2 : (2 : Nat) ^ 127 < 2 ^ 128 := by norm_num
  have h128_lt : (128 : Nat) < 2 ^ 128 := by norm_num
  unfold Fits; generalize (2 : Nat) ^ 127 = P127 at hP2 ⊢
  generalize (2 : Nat) ^ 128 = P128 at hPw hm2 hm3 hxor hP2 h128_lt ⊢
  and_intros <;> first | rfl | omega

private theorem bvXor2Mask_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs) :
    SafeAll w (bvXor2Mask w) c ∧ (execs (bvXor2Mask w) c).data.regs q6 = 1 ∧
    (execs (bvXor2Mask w) c).data.regs q7 = 128 ∧ (execs (bvXor2Mask w) c).data.regs q10 = 2 ^ w - 1 ∧
    Pres c (execs (bvXor2Mask w) c) := by
  have hh : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := two_pow_half (by omega)
  have h1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have hPw64 : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h128_64 : (128 : Nat) < 2 ^ 64 := by norm_num
  have hM : 2 ^ (w - 1) - 1 + 2 ^ (w - 1) = 2 ^ w - 1 := by omega
  unfold bvXor2Mask
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
    Function.update_apply, q6, q7, q8, q9, q10, regFp, regHp,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, and_true, Nat.reduceEqDiff,
    Nat.shiftLeft_eq, Nat.one_mul, hM]
  rw [show 2 ^ 7 = 128 by norm_num]; unfold Fits; and_intros <;> first | rfl | omega

private theorem bvXor2Ptrs_facts {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (h6 : c.data.regs q6 = 1) (hd1 : Fits w (dst + 1))
    (hfa1 : Fits w (c.data.regs regFp + (dst + 1)))
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) :
    let p := c.data.mem (c.data.regs regFp + (dst + 1))
    SafeAll w (bvXor2Ptrs dst) c ∧ (execs (bvXor2Ptrs dst) c).data.regs q8 = c.data.mem p ∧
    (execs (bvXor2Ptrs dst) c).data.regs q9 = c.data.mem (p + 1) ∧
    (execs (bvXor2Ptrs dst) c).data.regs q6 = 1 ∧ (execs (bvXor2Ptrs dst) c).data.regs q7 = c.data.regs q7 ∧
    (execs (bvXor2Ptrs dst) c).data.regs q10 = c.data.regs q10 ∧ Pres c (execs (bvXor2Ptrs dst) c) := by
  dsimp only; unfold bvXor2Ptrs
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
    Function.update_apply, q6, q7, q8, q9, q10, r4, r5, regFp, regHp, loadSlot,
    List.cons_append, List.nil_append, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff] at *
  rw [h6]; and_intros <;> first | rfl | assumption

private theorem bvXor2Step_facts {w : Nat} (d : Fin numRegs)
    (hd : d = r2 ∨ d = r3) (c : RAMCfg numRegs)
    (h6 : c.data.regs q6 = 1) (h10 : c.data.regs q10 = 2 ^ w - 1)
    (hx1 : Fits w (c.data.regs q8 + 1)) (hy1 : Fits w (c.data.regs q9 + 1)) :
    SafeAll w (bvXor2Step d) c ∧
    (execs (bvXor2Step d) c).data.regs d =
      (c.data.mem (c.data.regs q8 + 1) % 2 ^ w) ^^^ (c.data.mem (c.data.regs q9 + 1) % 2 ^ w) ∧
    (d = r3 → (execs (bvXor2Step d) c).data.regs r2 = c.data.regs r2) ∧
    (execs (bvXor2Step d) c).data.regs q8 = c.data.regs q8 + 1 ∧
    (execs (bvXor2Step d) c).data.regs q9 = c.data.regs q9 + 1 ∧
    (execs (bvXor2Step d) c).data.regs q6 = 1 ∧
    (execs (bvXor2Step d) c).data.regs q7 = c.data.regs q7 ∧
    (execs (bvXor2Step d) c).data.regs q10 = 2 ^ w - 1 ∧ Pres c (execs (bvXor2Step d) c) := by
  have hm1 : c.data.mem (c.data.regs q8 + 1) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hm2 : c.data.mem (c.data.regs q9 + 1) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hxor := Nat.xor_lt_two_pow hm1 hm2
  rcases hd with rfl | rfl <;> (
    unfold bvXor2Step
    simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval, Pres,
      Function.update_apply, q6, q7, q8, q9, q10, r2, r3, r4, regFp, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff] at *
    rw [h6, h10, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    unfold Fits at *
    and_intros <;> first | trivial | rfl | assumption | (intro h; cases h))

private theorem box3Code_facts {w : Nat} (c : RAMCfg numRegs) (h6 : c.data.regs q6 = 1)
    (hf3 : Fits w (c.data.regs regHp + 3)) :
    SafeAll w box3Code c ∧ (execs box3Code c).data.regs regFp = c.data.regs regFp ∧
    (execs box3Code c).data.regs regHp = c.data.regs regHp + 3 ∧
    (execs box3Code c).data.regs r5 = c.data.regs regHp ∧
    (execs box3Code c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp) (c.data.regs q7))
        (c.data.regs regHp + 1) (c.data.regs r2)) (c.data.regs regHp + 1 + 1) (c.data.regs r3) := by
  unfold box3Code
  simp only [SafeAll, Safe, execs, exec, RAMData.set, RAMBinOp.eval,
    Function.update_apply, q6, q7, r2, r3, r4, r5, regFp, regHp,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff] at *
  rw [h6]; unfold Fits at hf3 ⊢; and_intros <;> first | rfl | omega

/-! ## 3. Correctness (`gen_sw` obligation), width, and exported table -/

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

private theorem bvXor1_hF {w : Nat} (hw128 : 128 ≤ w) (hb dst room : Nat) (c : RAMCfg numRegs)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.bv128Xor).denote) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 30 → Fits w (c.data.regs regHp + j)) (_hb0 : 0 < hb)
    (hfb : c.data.regs regFp + dst + room ≤ hb) (hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.bv128Xor) v (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (bvXorFin1 dst) c ∧
    FinPost w (@sEnc (atomicSig ℓ Pt) _) (.base .bv128) hb dst 30
      ((atomicPureOps ℓ Pt).eval AtomicPureOp.bv128Xor v) c (execs (bvXorFin1 dst) c) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨hfd0, hfa0⟩ := hk 0 (by omega); simp only [Nat.add_zero] at hfd0 hfa0
  obtain ⟨hfd1, hfa1⟩ := hk 1 (by omega)
  have hhp : Fits w (c.data.regs regHp) := by simpa using hj 0 (by omega)
  set p := c.data.mem (c.data.regs regFp + (dst + 1)) with hp_def
  obtain ⟨-, -, hp_lt, hra, hrb⟩ := hrep
  dsimp only at hra hrb; simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, BlobAt, sEnc] at hra hrb
  rw [encode_bitVec_length a, wordsFor_one (by norm_num) hw128] at hra
  rw [encode_bitVec_length b, wordsFor_one (by norm_num) hw128] at hrb
  obtain ⟨-, hf128, -, -, hpx_lt, hunpa⟩ := hra; obtain ⟨-, -, -, -, hpy_lt, hunpb⟩ := hrb
  rw [unpackWords_one c.data.mem (c.data.mem p + 1) (by norm_num) hw128] at hunpa
  rw [unpackWords_one c.data.mem (c.data.mem (p + 1) + 1) (by norm_num) hw128] at hunpb
  obtain ⟨sL, rL2, rL3, rL6, fL, hL, mL⟩ := bvXor1Load_facts dst c hfd1 hfa1 (fits_le (by omega) hfd1)
    (fits_le (by rw [← hp_def]; omega) hhp) (fits_le (by rw [← hp_def]; omega) hhp) (fits_le (by rw [← hp_def]; omega) hhp)
  obtain ⟨sC, rC2, rC7, fC, hC, mC⟩ := bvXor1Calc_facts hw128 (execs (bvXor1Load dst) c) rL6
  set c2 := execs bvXor1Calc (execs (bvXor1Load dst) c)
  obtain ⟨sB, fB, hB, rB5, mB⟩ := boxCode_facts (w := w) c2 (by rw [hC, hL]; exact hj 2 (by omega))
  have hs : SafeAll w (bvXor1Load dst ++ bvXor1Calc ++ boxCode) c := by
    rw [safeAll_append, safeAll_append, execs_append]; exact ⟨⟨sL, sC⟩, sB⟩
  have hex : execs (bvXor1Load dst ++ bvXor1Calc ++ boxCode) c = execs boxCode c2 := by rw [execs_append, execs_append]
  have hfin := storeFin (enc := @sEnc (atomicSig ℓ Pt) _) (t := .base .bv128)
    (bvXor1Load dst ++ bvXor1Calc ++ boxCode) r5 (by decide) hb dst (a ^^^ b) c hs hfd0 hfa0
    (by rw [hex, fB, fC, fL]) (by rw [hex, hB, hC, hL]; omega) (by rw [hex, hB, hC, hL]; simp [bvXor1Load, bvXor1Calc, boxCode, loadSlot])
    (fun addr haddr => by rw [hex, mB, hC, hL, mC, mL, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by
      rw [hex, hB, rB5, mB, hC, hL, mC, mL, rC7, rC2, rL2, rL3]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, BlobAt, sEnc]
      rw [encode_bitVec_length (a ^^^ b), wordsFor_one (by norm_num) hw128]
      refine ⟨by omega, hf128, upd3_hp (by omega), hbh, le_rfl, ?_⟩
      rw [unpackWords_one _ (c.data.regs regHp + 1) (by norm_num) hw128, upd3_hp1 (by omega),
        wordBits_mask128_xor_take hw128, ← hp_def, hunpa, hunpb]
      exact (encode_bv_xor a b).symm)
  simpa [bvXorFin1, bvXor1Load, bvXor1Calc, boxCode, loadSlot, atomicPureOps, AtomicPureOp.eval] using hfin

private theorem bvXor2_hF {w : Nat} (hw : 64 ≤ w) (hlt : w < 128) (hb dst room : Nat) (c : RAMCfg numRegs)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.bv128Xor).denote) (hroom : 2 ≤ room)
    (hk : ∀ k, k < room → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hj : ∀ j, j ≤ 39 → Fits w (c.data.regs regHp + j)) (_hb0 : 0 < hb)
    (hfb : c.data.regs regFp + dst + room ≤ hb) (hbh : hb ≤ c.data.regs regHp)
    (hrep : Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.bv128Xor) v (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (bvXorFin2 w dst) c ∧
    FinPost w (@sEnc (atomicSig ℓ Pt) _) (.base .bv128) hb dst 39
      ((atomicPureOps ℓ Pt).eval AtomicPureOp.bv128Xor v) c (execs (bvXorFin2 w dst) c) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨hfd0, hfa0⟩ := hk 0 (by omega); simp only [Nat.add_zero] at hfd0 hfa0
  obtain ⟨hfd1, hfa1⟩ := hk 1 (by omega)
  have hhp : Fits w (c.data.regs regHp) := by simpa using hj 0 (by omega)
  set p := c.data.mem (c.data.regs regFp + (dst + 1)) with hp_def
  obtain ⟨-, -, hp_lt, hra, hrb⟩ := hrep
  dsimp only at hra hrb; simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, BlobAt, sEnc] at hra hrb
  rw [encode_bitVec_length a, wordsFor_two_128 hw hlt] at hra
  rw [encode_bitVec_length b, wordsFor_two_128 hw hlt] at hrb
  obtain ⟨-, hf128, -, -, hpx_lt, hunpa⟩ := hra; obtain ⟨-, -, -, -, hpy_lt, hunpb⟩ := hrb
  rw [unpackWords_two_128 c.data.mem (c.data.mem p + 1) hw hlt] at hunpa
  rw [unpackWords_two_128 c.data.mem (c.data.mem (p + 1) + 1) hw hlt] at hunpb
  obtain ⟨sM, rM6, rM7, rM10, fM, hM, mM⟩ := bvXor2Mask_facts hw c
  set c1 := execs (bvXor2Mask w) c
  obtain ⟨sP, rP8, rP9, rP6, rP7, rP10, fP, hP, mP⟩ := bvXor2Ptrs_facts dst c1 rM6 hfd1
    (by rw [fM]; exact hfa1) (by rw [fM, mM]; exact fits_le (by omega) hhp)
  set c2 := execs (bvXor2Ptrs dst) c1
  have hq8_c2 : c2.data.regs q8 = c.data.mem p := by rw [rP8, fM, mM]
  have hq9_c2 : c2.data.regs q9 = c.data.mem (p + 1) := by rw [rP9, fM, mM]
  obtain ⟨sS0, rS0_2, -, rS0_8, rS0_9, rS0_6, rS0_7, rS0_10, fS0, hS0, mS0⟩ :=
    bvXor2Step_facts r2 (.inl rfl) c2 rP6 (by rw [rP10, rM10])
      (by rw [hq8_c2]; exact fits_le (by omega) hhp) (by rw [hq9_c2]; exact fits_le (by omega) hhp)
  set c3 := execs (bvXor2Step r2) c2
  have hq8_c3 : c3.data.regs q8 = c.data.mem p + 1 := by rw [rS0_8, hq8_c2]
  have hq9_c3 : c3.data.regs q9 = c.data.mem (p + 1) + 1 := by rw [rS0_9, hq9_c2]
  obtain ⟨sS1, rS1_3, rS1_2', -, -, rS1_6, rS1_7, -, fS1, hS1, mS1⟩ :=
    bvXor2Step_facts r3 (.inr rfl) c3 rS0_6 rS0_10
      (by rw [hq8_c3]; exact fits_le (by omega) hhp) (by rw [hq9_c3]; exact fits_le (by omega) hhp)
  set c4 := execs (bvXor2Step r3) c3
  have hhp_c4 : c4.data.regs regHp = c.data.regs regHp := by rw [hS1, hS0, hP, hM]
  obtain ⟨sB, fB, hB, rB5, mB⟩ := box3Code_facts c4 rS1_6 (by rw [hhp_c4]; exact hj 3 (by omega))
  set pre := bvXor2Mask w ++ bvXor2Ptrs dst ++ bvXor2Step r2 ++ bvXor2Step r3 ++ box3Code with hpre_def
  have hs : SafeAll w pre c := by
    rw [hpre_def, safeAll_append, safeAll_append, safeAll_append, safeAll_append, execs_append, execs_append, execs_append]
    exact ⟨⟨⟨⟨sM, sP⟩, sS0⟩, sS1⟩, sB⟩
  have hex : execs pre c = execs box3Code c4 := by rw [hpre_def, execs_append, execs_append, execs_append, execs_append]
  have hmem_c4 : c4.data.mem = c.data.mem := by rw [mS1, mS0, mP, mM]
  have hfin := storeFin (enc := @sEnc (atomicSig ℓ Pt) _) (t := .base .bv128)
    pre r5 (by decide) hb dst (a ^^^ b) c hs hfd0 hfa0
    (by rw [hex, fB, fS1, fS0, fP, fM]) (by rw [hex, hB, hhp_c4]; omega)
    (by rw [hex, hB, hhp_c4, hpre_def]; simp [bvXor2Mask, bvXor2Ptrs, bvXor2Step, box3Code, loadSlot])
    (fun addr haddr => by rw [hex, mB, hhp_c4, hmem_c4, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by
      rw [hex, hB, rB5, mB, hhp_c4, hmem_c4, rS1_7, rS0_7, rP7, rM7, rS1_2' rfl, rS0_2, rS1_3, mS0, mP, mM, hq8_c2, hq9_c2, hq8_c3, hq9_c3]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, BlobAt, sEnc]
      rw [encode_bitVec_length (a ^^^ b), wordsFor_two_128 hw hlt]
      refine ⟨by omega, hf128, by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self], hbh, le_rfl, ?_⟩
      rw [unpackWords_two_128 _ (c.data.regs regHp + 1) hw hlt,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
        Function.update_of_ne (by omega), Function.update_self,
        wordBits_maskW_xor, wordBits_maskW_xor, ← List.zipWith_append (by simp [wordBits]), List.take_zipWith,
        hunpa, hunpb]
      exact (encode_bv_xor a b).symm)
  simpa [bvXorFin2, hpre_def, bvXor2Mask, bvXor2Ptrs, bvXor2Step, box3Code, loadSlot, atomicPureOps, AtomicPureOp.eval] using hfin

omit [BitCodec Pt] in
private theorem finW_bvXor (w : Nat) {N : Nat} (hN : 15 ≤ N) :
    FinW N (fun _ dst _ => bvXorFin w dst) (bvXorLen w) 2 16 := by
  intro _ dst _ hd _
  refine ⟨bvXorFin_length w dst, ?_⟩
  beta_reduce; unfold bvXorFin; split_ifs with hlt
  · have hbw : bits w ≤ 7 := (by decide : bits 127 = 7) ▸ bits_mono (by omega : w ≤ 127)
    widesum_auto
  · widesum_auto

@[expose] def atomicBvXorTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bv128Xor => some (swOp (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w))
  | _ => none

omit [BitCodec Pt] in
private theorem atomicBvXorTbl_supp (w : Nat) :
    ∀ o io, atomicBvXorTbl ℓ Pt w o = some io →
      ∃ h : o = .bv128Xor, h ▸ io = swOp (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w) := by
  intro o io h; cases o <;> simp only [atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicBvXorTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicBvXorTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicBvXorTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA =>
    gen_sw (O := atomicPureOps ℓ Pt) .bv128Xor (bvXorFin w) (bvXorLen w) (bvXorFin_length w)
      (fun hb dst room c v hr hk hj hb0 hfb hbh hrep => by
        by_cases hlt : w < 128 <;> simp only [bvXorFin, bvXorLen, hlt, ↓reduceIte] at hj ⊢
        · exact bvXor2_hF ℓ Pt hw hlt hb dst room c v hr hk hj hb0 hfb hbh hrep
        · exact bvXor1_hF ℓ Pt (by omega) hb dst room c v hr hk hj hb0 hfb hbh hrep) a ga la ra Xa hA

omit [BitCodec Pt] in
theorem atomicBvXorTbl_covers_bv128Xor (w : Nat) :
    (atomicBvXorTbl ℓ Pt w).Covers AtomicPureOp.bv128Xor := by simp [InlineTbl.Covers, atomicBvXorTbl]

omit [BitCodec Pt] in
theorem atomicBvXorTbl_bnd16 (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBvXorTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 39 N (fun _ => 16) :=
  singleTbl_bnd (atomicBvXorTbl_supp ℓ Pt w)
    (fun _ => le_trans (show bvXorLen w ≤ 1377 * 2 by unfold bvXorLen; split_ifs <;> omega) (Nat.le_add_right _ _))
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega)
    (fun la => by show la + bvXorLen w ≤ la + 39; unfold bvXorLen; split_ifs <;> omega)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (finW_bvXor w hN) le_rfl)

omit [BitCodec Pt] in
theorem atomicBvXorTbl_bnd (w : Nat) (_hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (_hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBvXorTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  (atomicBvXorTbl_bnd16 ℓ Pt w hN s).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => by omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineBvXor
