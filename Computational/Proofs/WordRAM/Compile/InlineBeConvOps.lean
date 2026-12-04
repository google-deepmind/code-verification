/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline big-endian `u32BeBytes` conversion entry (lane L1e)

Untrusted. Straight-line (macro-free) entry for `u32BeBytes` (`U32 → B 4`, `cost = 4`) at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBeConvOps

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits
  wordsFor unpackWords bitsToNat)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil loadSlot storeSlot loadOff storeOff alloc constR loadSlot_safe
  loadSlot_regs loadSlot_mem loadOff_safe loadOff_regs loadOff_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 storeFin pre_fits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (FinW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordsFor_one
  unpackWords_one wordBits_take_encode wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (singleTbl_OK singleTbl_bnd)

/-! ## 1. Big-endian 4-byte frame arithmetic -/

private def bePack (x : Nat) : Nat :=
  let x0 := x % 4294967296
  let acc0 := 1 + 2 * (x0 % 256)
  let x1 := x0 / 256
  let acc1 := (1 + 2 * (x1 % 256)) + 512 * acc0
  let x2 := x1 / 256
  let acc2 := (1 + 2 * (x2 % 256)) + 512 * acc1
  let x3 := x2 / 256
  (1 + 2 * (x3 % 256)) + 512 * acc2

private theorem testBit_bitsToNat : ∀ (bs : List Bool) (i : Nat) (hi : i < bs.length),
    (bitsToNat bs).testBit i = bs[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: _, 0, _ => by simp only [bitsToNat, List.getElem_cons_zero, Nat.testBit_zero]; cases b <;> simp
  | b :: bs, j + 1, hi => by
      simp only [bitsToNat, List.getElem_cons_succ, Nat.testBit_succ]
      rw [show ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)]
      exact testBit_bitsToNat bs j (by simp at hi; omega)

private theorem bitsToNat_lt : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by have := bitsToNat_lt bs; simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> (simp; omega)

private theorem bitsToNat_append : ∀ (xs ys : List Bool),
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys
  | [], _ => by simp [bitsToNat]
  | _ :: xs, ys => by simp only [List.cons_append, bitsToNat, List.length_cons, bitsToNat_append xs ys, Nat.pow_succ]; ring

private theorem bitsToNat_encode_bv {k : Nat} (v : BitVec k) : bitsToNat (BitCodec.encode v) = v.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · rw [testBit_bitsToNat _ i (by rw [encode_bv_length]; exact hi)]
    change (List.ofFn fun (j : Fin k) => v.getLsbD j.val)[i]'(by simp [hi]) = v.toNat.testBit i
    rw [List.getElem_ofFn]; rfl
  · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : bitsToNat (BitCodec.encode v) < 2 ^ i := by
      have := bitsToNat_lt (BitCodec.encode v); rw [encode_bv_length] at this; omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hpow)]

theorem encode_bytes_length : ∀ (l : List (BitVec 8)), (BitCodec.encode l).length = 9 * l.length + 1
  | [] => rfl
  | b :: l => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode l)).length = 9 * (l.length + 1) + 1
      rw [List.length_cons, List.length_append, encode_bv_length, encode_bytes_length l]; omega

private theorem bitsToNat_encode_cons (b : BitVec 8) (l : List (BitVec 8)) :
    bitsToNat (BitCodec.encode (b :: l)) = (1 + 2 * b.toNat) + 512 * bitsToNat (BitCodec.encode l) := by
  change 1 + 2 * bitsToNat (BitCodec.encode b ++ BitCodec.encode l) = _
  rw [bitsToNat_append, bitsToNat_encode_bv, encode_bv_length]; ring

theorem toBEBytes4_eq (v : BitVec 32) :
    CryptoGames.HMAC.toBEBytes 4 v =
      [v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8] := by
  simp [CryptoGames.HMAC.toBEBytes, List.ofFn_succ]

private theorem eq_encode_ofNat_of_bitsToNat {bs : List Bool} {L N : Nat}
    (hlen : bs.length = L) (hN : bitsToNat bs = N) : bs = BitCodec.encode (BitVec.ofNat L N) := by
  subst hlen hN; apply List.ext_getElem
  · simp [BitCodec.encode]
  · intro i h1 h2
    change bs[i] = (List.ofFn fun (j : Fin bs.length) => (BitVec.ofNat bs.length (bitsToNat bs)).getLsbD j.val)[i]'(by simpa using h2)
    rw [List.getElem_ofFn, BitVec.getLsbD_ofNat]; simp [h1, testBit_bitsToNat]

private theorem encode_toBEBytes4 (v : BitVec 32) (x : Nat) (hx : x % 4294967296 = v.toNat) :
    BitCodec.encode (CryptoGames.HMAC.toBEBytes 4 v) = BitCodec.encode (BitVec.ofNat 37 (bePack x)) := by
  apply eq_encode_ofNat_of_bitsToNat
  · rw [encode_bytes_length, toBEBytes4_eq]; rfl
  · rw [show bePack x = bePack (x % 4294967296) by simp [bePack], hx, toBEBytes4_eq]
    rw [bitsToNat_encode_cons, bitsToNat_encode_cons, bitsToNat_encode_cons, bitsToNat_encode_cons]
    change _ + 512 * (_ + 512 * (_ + 512 * (_ + 512 * bitsToNat [false]))) = bePack v.toNat
    simp only [bitsToNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, bePack,
      Nat.mod_eq_of_lt v.isLt, Nat.pow_zero, Nat.div_one, Bool.false_eq_true, ↓reduceIte]
    rw [show v.toNat / 2 ^ 8 = v.toNat / 256 from rfl,
      show v.toNat / 2 ^ 16 = v.toNat / 256 / 256 by rw [Nat.div_div_eq_div_mul]; rfl,
      show v.toNat / 2 ^ 24 = v.toNat / 256 / 256 / 256 by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl,
      show (2 : Nat) ^ 8 = 256 from rfl]; ring

theorem u32_blob_word_mod {w hb hp p : Nat} {mem : Nat → Nat} (hw : 64 ≤ w) (v : BitVec 32)
    (hbv : BlobAt w mem hb hp p (BitCodec.encode v)) :
    p + 2 ≤ hp ∧ mem (p + 1) % 4294967296 = v.toNat := by
  obtain ⟨-, -, hph, hunp⟩ := hbv
  rw [encode_bv_length, wordsFor_one (by norm_num) (by omega)] at hph
  rw [encode_bv_length, unpackWords_one mem (p + 1) (by norm_num) (by omega), wordBits_take_encode (by omega)] at hunp
  have hnat := congrArg bitsToNat hunp
  rw [bitsToNat_encode_bv, bitsToNat_encode_bv, BitVec.toNat_ofNat] at hnat
  exact ⟨by omega, hnat⟩

/-! ## 2. Straight-line Horner register computation & finisher -/

@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩

@[expose] def beSetup : List (RAMInstr numRegs) :=
  [.const r8 1, .const r4 2, .const r3 8, .bin .shiftLeft r6 r8 r3, .const r3 9,
   .bin .shiftLeft r7 r8 r3, .bin .mul r3 r6 r6, .bin .mul r3 r3 r3, .bin .mod r2 r2 r3]

@[expose] def beInit : List (RAMInstr numRegs) :=
  [.bin .mod r5 r2 r6, .bin .mul r5 r4 r5, .bin .add r5 r8 r5, .bin .div r2 r2 r6]

@[expose] def beStep : List (RAMInstr numRegs) :=
  [.bin .mod r3 r2 r6, .bin .mul r3 r4 r3, .bin .add r3 r8 r3,
   .bin .mul r5 r7 r5, .bin .add r5 r3 r5, .bin .div r2 r2 r6]

@[expose] def beOps : List (RAMInstr numRegs) :=
  beSetup ++ beInit ++ beStep ++ beStep ++ beStep ++ [.copy r2 r5]

@[expose] def allocBox37 : List (RAMInstr numRegs) :=
  alloc r5 r4 2 ++ storeOff r5 r2 r4 1 ++ constR r2 37 ++ storeOff r5 r2 r4 0

@[expose] def beConvFin (dst : Nat) : List (RAMInstr numRegs) :=
  (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 1 ++ beOps ++ allocBox37) ++ storeSlot r5 r4 dst

@[simp] theorem beConvFin_length (dst : Nat) : (beConvFin dst).length = 51 := rfl

private theorem fits_lt_pow64 {w v : Nat} (hw : 64 ≤ w) (hv : v < 2 ^ 64) : Fits w v :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hw)

set_option linter.unusedSimpArgs false in
private theorem beSetup_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs) :
    SafeAll w beSetup c ∧ (execs beSetup c).data.regs r2 = c.data.regs r2 % 4294967296 ∧
    (execs beSetup c).data.regs r4 = 2 ∧ (execs beSetup c).data.regs r6 = 256 ∧
    (execs beSetup c).data.regs r7 = 512 ∧ (execs beSetup c).data.regs r8 = 1 ∧
    (execs beSetup c).data.regs regFp = c.data.regs regFp ∧
    (execs beSetup c).data.regs regHp = c.data.regs regHp ∧ (execs beSetup c).data.mem = c.data.mem := by
  exec_simp [beSetup, show (1 : Nat) <<< 8 = 256 by decide, show (1 : Nat) <<< 9 = 512 by decide,
    show (256 : Nat) * 256 = 65536 by decide, show (65536 : Nat) * 65536 = 4294967296 by decide]
  repeat' constructor
  all_goals exact fits_lt_pow64 hw (by omega)

set_option linter.unusedSimpArgs false in
private theorem beInit_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs)
    (h2 : c.data.regs r2 < 4294967296) (h4 : c.data.regs r4 = 2)
    (h6 : c.data.regs r6 = 256) (h7 : c.data.regs r7 = 512) (h8 : c.data.regs r8 = 1) :
    SafeAll w beInit c ∧ (execs beInit c).data.regs r2 = c.data.regs r2 / 256 ∧
    (execs beInit c).data.regs r5 = 1 + 2 * (c.data.regs r2 % 256) ∧
    (execs beInit c).data.regs r4 = 2 ∧ (execs beInit c).data.regs r6 = 256 ∧
    (execs beInit c).data.regs r7 = 512 ∧ (execs beInit c).data.regs r8 = 1 ∧
    (execs beInit c).data.regs regFp = c.data.regs regFp ∧
    (execs beInit c).data.regs regHp = c.data.regs regHp ∧ (execs beInit c).data.mem = c.data.mem := by
  exec_simp [beInit, h4, h6, h7, h8]
  repeat' constructor
  all_goals exact fits_lt_pow64 hw (by omega)

set_option linter.unusedSimpArgs false in
private theorem beStep_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs)
    (h2 : c.data.regs r2 < 4294967296) (h5 : c.data.regs r5 < 2 ^ 27)
    (h4 : c.data.regs r4 = 2) (h6 : c.data.regs r6 = 256)
    (h7 : c.data.regs r7 = 512) (h8 : c.data.regs r8 = 1) :
    SafeAll w beStep c ∧ (execs beStep c).data.regs r2 = c.data.regs r2 / 256 ∧
    (execs beStep c).data.regs r5 = (1 + 2 * (c.data.regs r2 % 256)) + 512 * c.data.regs r5 ∧
    (execs beStep c).data.regs r4 = 2 ∧ (execs beStep c).data.regs r6 = 256 ∧
    (execs beStep c).data.regs r7 = 512 ∧ (execs beStep c).data.regs r8 = 1 ∧
    (execs beStep c).data.regs regFp = c.data.regs regFp ∧
    (execs beStep c).data.regs regHp = c.data.regs regHp ∧ (execs beStep c).data.mem = c.data.mem := by
  exec_simp [beStep, h4, h6, h7, h8]
  repeat' constructor
  all_goals exact fits_lt_pow64 hw (by omega)

private theorem beOps_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs) :
    SafeAll w beOps c ∧ (execs beOps c).data.regs r2 = bePack (c.data.regs r2) ∧
    (execs beOps c).data.regs regFp = c.data.regs regFp ∧
    (execs beOps c).data.regs regHp = c.data.regs regHp ∧ (execs beOps c).data.mem = c.data.mem := by
  obtain ⟨c0, hc0⟩ : ∃ c0, execs beSetup c = c0 := ⟨_, rfl⟩
  obtain ⟨hs0, r2_0, r4_0, r6_0, r7_0, r8_0, fp0, hp0, m0⟩ := hc0 ▸ beSetup_facts hw c
  obtain ⟨c1, hc1⟩ : ∃ c1, execs beInit c0 = c1 := ⟨_, rfl⟩
  obtain ⟨hs1, r2_1, r5_1, r4_1, r6_1, r7_1, r8_1, fp1, hp1, m1⟩ := hc1 ▸ beInit_facts hw c0 (by rw [r2_0]; omega) r4_0 r6_0 r7_0 r8_0
  obtain ⟨c2, hc2⟩ : ∃ c2, execs beStep c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hs2, r2_2, r5_2, r4_2, r6_2, r7_2, r8_2, fp2, hp2, m2⟩ := hc2 ▸ beStep_facts hw c1 (by rw [r2_1, r2_0]; omega) (by rw [r5_1]; omega) r4_1 r6_1 r7_1 r8_1
  obtain ⟨c3, hc3⟩ : ∃ c3, execs beStep c2 = c3 := ⟨_, rfl⟩
  obtain ⟨hs3, r2_3, r5_3, r4_3, r6_3, r7_3, r8_3, fp3, hp3, m3⟩ := hc3 ▸ beStep_facts hw c2 (by rw [r2_2, r2_1, r2_0]; omega) (by rw [r5_2, r5_1]; omega) r4_2 r6_2 r7_2 r8_2
  obtain ⟨c4, hc4⟩ : ∃ c4, execs beStep c3 = c4 := ⟨_, rfl⟩
  obtain ⟨hs4, -, r5_4, -, -, -, -, fp4, hp4, m4⟩ := hc4 ▸ beStep_facts hw c3 (by rw [r2_3, r2_2, r2_1, r2_0]; omega) (by rw [r5_3, r5_2, r5_1]; omega) r4_3 r6_3 r7_3 r8_3
  have hsafe : SafeAll w beOps c := by
    unfold beOps; rw [safeAll_append, safeAll_append, safeAll_append, safeAll_append, safeAll_append]
    simp only [execs_append, hc0, hc1, hc2, hc3, hc4]; exact ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, by simp [SafeAll, Safe]⟩
  rw [show execs beOps c = exec (.copy r2 r5) c4 by unfold beOps; simp only [execs_append, execs_cons, execs_nil, hc0, hc1, hc2, hc3, hc4]]
  refine ⟨hsafe, by simp only [exec, set_regs, Function.update_self]; rw [r5_4, r5_3, r5_2, r5_1, r2_3, r2_2, r2_1, r2_0]; rfl,
    by simp only [exec, set_regs, Function.update_of_ne (by decide : regFp ≠ r2)]; rw [fp4, fp3, fp2, fp1, fp0],
    by simp only [exec, set_regs, Function.update_of_ne (by decide : regHp ≠ r2)]; rw [hp4, hp3, hp2, hp1, hp0],
    by simp only [exec, set_mem]; rw [m4, m3, m2, m1, m0]⟩

set_option linter.unusedSimpArgs false in
private theorem allocBox37_facts {w : Nat} (hw : 64 ≤ w) (c : RAMCfg numRegs) (hf : Fits w (c.data.regs regHp + 2)) :
    SafeAll w allocBox37 c ∧ (execs allocBox37 c).data.regs regFp = c.data.regs regFp ∧
    (execs allocBox37 c).data.regs regHp = c.data.regs regHp + 2 ∧ (execs allocBox37 c).data.regs r5 = c.data.regs regHp ∧
    (execs allocBox37 c).data.mem = Function.update (Function.update c.data.mem (c.data.regs regHp + 1) (c.data.regs r2)) (c.data.regs regHp) 37 := by
  have f0 := fits_lt_pow64 hw (by norm_num : 0 < 2 ^ 64); have f1 := fits_lt_pow64 hw (by norm_num : 1 < 2 ^ 64)
  have f2 := fits_lt_pow64 hw (by norm_num : 2 < 2 ^ 64); have f37 := fits_lt_pow64 hw (by norm_num : 37 < 2 ^ 64)
  have fh : Fits w (c.data.regs regHp) := by unfold Fits at hf ⊢; omega
  have fh1 : Fits w (c.data.regs regHp + 1) := by unfold Fits at hf ⊢; omega
  simp +decide [allocBox37, alloc, storeOff, constR, SafeAll, Safe, exec, set_regs, set_mem,
    RAMBinOp.eval, Function.update_apply, f0, f1, f2, f37, fh, fh1, hf]

/-! ## 3. Finisher, `GenOK`, wide-field accounting & table -/

section Compile

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

private theorem beConvFin_spec {w : Nat} (hw : 64 ≤ w) (hb dst : Nat) (v : BitVec 32) (c : RAMCfg numRegs)
    (hf : ∀ k, k < 2 → Fits w (dst + k) ∧ Fits w (c.data.regs regFp + (dst + k)))
    (hfhp : Fits w (c.data.regs regHp + 2)) (_hb0 : 0 < hb) (hfdst : c.data.regs regFp + dst < hb)
    (hbh : hb ≤ c.data.regs regHp)
    (ha : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp)
      c.data.mem (Ty.base .u32) v (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (beConvFin dst) c ∧
    FinPost w (@sEnc (atomicSig ℓ Pt) _) (Ty.base (.bytes 4)) hb dst (beConvFin dst).length
      (CryptoGames.HMAC.toBEBytes 4 v) c (execs (beConvFin dst) c) := by
  obtain ⟨-, -, hblob⟩ := ha; obtain ⟨hp2, hmod⟩ := u32_blob_word_mod hw v hblob
  have h4 : r4 ≠ regFp := by decide
  set c1 := execs (loadSlot r5 r4 (dst + 1)) c with hc1
  have r1 := loadSlot_regs (c := c) r5 r4 (dst + 1) h4; have m1 := loadSlot_mem (c := c) r5 r4 (dst + 1)
  rw [← hc1] at r1 m1
  set c2 := execs (loadOff r2 r5 r4 1) c1 with hc2
  have r2' := loadOff_regs (c := c1) r2 r5 r4 1 (by decide); have m2 := loadOff_mem (c := c1) r2 r5 r4 1
  rw [← hc2] at r2' m2
  have fp_c2 : c2.data.regs regFp = c.data.regs regFp := by rw [r2']; simp [r1]
  have hp_c2 : c2.data.regs regHp = c.data.regs regHp := by rw [r2']; simp [r1]
  have v5_c1 : c1.data.regs r5 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have v2_c2 : c2.data.regs r2 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) := by rw [r2']; simp [v5_c1, m1]
  have mm_c2 : c2.data.mem = c.data.mem := by rw [m2, m1]
  obtain ⟨hs_ops, v2_c3, fp_c3, hp_c3, mm_c3⟩ := beOps_facts hw c2
  set c3 := execs beOps c2 with hc3
  obtain ⟨hs_box, fp_c4, hp_c4, v5_c4, mm_c4⟩ := allocBox37_facts hw c3 (by rw [hp_c3, hp_c2]; exact hfhp)
  set c4 := execs allocBox37 c3 with hc4
  let pre := loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 1 ++ beOps ++ allocBox37
  have hsafe_pre : SafeAll w pre c := by
    simp only [pre, safeAll_append, execs_append]
    exact ⟨⟨⟨loadSlot_safe w c r5 r4 (dst + 1) (hf 1 (by omega)).1 (hf 1 (by omega)).2 h4,
      hc1 ▸ loadOff_safe w c1 r2 r5 r4 1 (fits_lt_pow64 hw (by norm_num)) (by rw [v5_c1]; unfold Fits at hfhp ⊢; omega) (by decide)⟩,
      hc1 ▸ hc2 ▸ hs_ops⟩, hc1 ▸ hc2 ▸ hc3 ▸ hs_box⟩
  have hex : execs pre c = c4 := by simp only [pre, execs_append, ← hc1, ← hc2, ← hc3, ← hc4]
  refine storeFin (enc := @sEnc (atomicSig ℓ Pt) _) (t := Ty.base (.bytes 4)) pre r5 (by decide)
    hb dst (CryptoGames.HMAC.toBEBytes 4 v) c hsafe_pre (hf 0 (by omega)).1 (by simpa using (hf 0 (by omega)).2)
    (by rw [hex, fp_c4, fp_c3, fp_c2]) (by rw [hex, hp_c4, hp_c3, hp_c2]; omega)
    (by rw [hex, hp_c4, hp_c3, hp_c2, show pre.length = 48 from rfl]; omega)
    (fun a ha => by rw [hex, mm_c4, hp_c3, hp_c2, mm_c3, mm_c2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) ?_
  rw [hex, hp_c4, v5_c4, mm_c4, hp_c3, hp_c2, v2_c3, v2_c2, mm_c3, mm_c2]
  change 0 < c.data.regs regHp ∧ _
  exact wordBlob_repr (encode_toBEBytes4 v _ hmod) (by norm_num) (by omega)
    (fits_of_le64 hw (by norm_num)) (by omega) hbh le_rfl
    (by rw [Function.update_of_ne (by omega), Function.update_self])
    (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])

@[expose] def codeBeConv (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => beConvFin dst)

private theorem gen_beConv {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.u32BeBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeBeConv ga la) (la + 51) (opReq ra)
      (fun ρ => Xa ρ + 51) (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.u32BeBytes a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [codeBeConv, codeUn, hlA], fun ρ => tA ρ + 51,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeBeConv, codeUn] at hblk
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w (@sEnc (atomicSig ℓ Pt) _) ρ offs hb dst room (beConvFin dst).length c →
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
        ((atomicPureOps ℓ Pt).dom AtomicPureOp.u32BeBytes) (a.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w (beConvFin dst) c ∧ FinPost w (@sEnc (atomicSig ℓ Pt) _) ((atomicPureOps ℓ Pt).cod AtomicPureOp.u32BeBytes)
        hb dst (beConvFin dst).length ((Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.u32BeBytes a).eval ρ) c (execs (beConvFin dst) c) :=
    fun ρ hb c hP ha => let hpf := pre_fits hP; beConvFin_spec ℓ Pt hw hb dst (a.eval ρ) c
      (fun k hk => hpf.1 k (by omega)) (hpf.2.1 2 (by simp)) hpf.2.2.1 (by omega) hpf.2.2.2.2 ha
  simpa using Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary
    (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.u32BeBytes a) a offs dst room oP la tA (beConvFin dst)
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (hlA offs (dst + 1) oP ▸ hblk.right)
    (fun _ h => h.1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).1) (fun ρ hb c hP _ ha => (key ρ hb c hP ha).2)

omit [BitCodec Pt] in
private theorem finW_beConv {N : Nat} (hN : 15 ≤ N) : FinW N (fun _ dst _ => beConvFin dst) 51 2 16 :=
  fun _ _ _ hd _ => ⟨rfl, by beta_reduce; widesum_auto⟩

@[expose] def u32BeBytesOp : InlineOp (atomicPureOps ℓ Pt) .u32BeBytes where
  code := codeBeConv; len := (· + 51); req := opReq; x _ := 51

@[expose] def atomicBeConvTbl (_w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .u32BeBytes => some (u32BeBytesOp ℓ Pt)
  | _ => none

omit [BitCodec Pt] in
private theorem atomicBeConvTbl_supp (w : Nat) :
    ∀ o io, atomicBeConvTbl ℓ Pt w o = some io → ∃ h : o = .u32BeBytes, h ▸ io = u32BeBytesOp ℓ Pt := by
  intro o io h; cases o <;> simp only [atomicBeConvTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicBeConvTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (atomicBeConvTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicBeConvTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_beConv ℓ Pt hw a ga la ra Xa hA

omit [BitCodec Pt] in
theorem atomicBeConvTbl_covers_u32BeBytes (w : Nat) :
    (atomicBeConvTbl ℓ Pt w).Covers AtomicPureOp.u32BeBytes := by simp [InlineTbl.Covers, atomicBeConvTbl]

omit [BitCodec Pt] in
theorem atomicBeConvTbl_bnd16 (w : Nat) {N : Nat} (hN : 15 ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBeConvTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 51 N (fun _ => 16) :=
  singleTbl_bnd (atomicBeConvTbl_supp ℓ Pt w)
    (fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _))
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (finW_beConv hN) le_rfl)

omit [BitCodec Pt] in
theorem atomicBeConvTbl_bnd (w : Nat) (_hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (_hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicBeConvTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) :=
  (atomicBeConvTbl_bnd16 ℓ Pt w hN s).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => by omega)

end Compile

end Computational.Proofs.WordRAM.Compile.InlineBeConvOps
