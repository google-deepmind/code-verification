/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline SPQR message preamble parser (`spqrParsePreamble`, lane L1e)

Untrusted. Macro-free inline entry for `spqrParsePreamble`
(`B 32 → .opt (.prod U8 (.prod U64 (.prod U32 (B 32))))`, `cost = 4`), at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN MsgPreamble decodeVarintLoop decode_varint msg_preamble msgPreamble)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_loop det_vac det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5
  rdCode rdCode_length rd_det Keep copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem encode_bv_length wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB encode_bytes_dB and_one_of_testBit)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length encode_eq_fl fl_append fl_drop SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisperFinOpt whisperFinOpt_length whisperFinOpt_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r det_straight_both singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure LEB128 model & `msgPreamble` characterization -/

@[expose] def pmaskAt (i : Nat) : Nat := let is9 := 1 - (57 - 7 * i); (1 <<< (7 - 6 * is9)) - 1

@[expose] def vStep (i : Nat) (sl : List (BitVec 8)) (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (out, used, act, ok) := st
  let pres := if used < sl.length then 1 else 0
  let b := (sl.getD used 0#8).toNat
  let step := act * pres
  let cont := b >>> 7
  let doneNow := step * (1 - cont)
  let chunk := ((b &&& pmaskAt i) * step) <<< (7 * i)
  (out ||| chunk, used + step, step * cont, ok + doneNow)

@[expose] def vIter : Nat → Nat → List (BitVec 8) → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, _, _, st => st
  | k + 1, i, sl, st => vIter k (i + 1) sl (vStep i sl st)

private theorem pmaskAt_lt_nine {i : Nat} (hi : i < 9) : pmaskAt i = 127 := by
  unfold pmaskAt; rw [show 1 - (57 - 7 * i) = 0 by omega]; decide

private theorem chunk_lt_pow64 {i b step : Nat} (hi : i < 10) (hstep : step ≤ 1) :
    ((b &&& pmaskAt i) * step) <<< (7 * i) < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  by_cases hi9 : i < 9
  · rw [pmaskAt_lt_nine hi9]
    have hm : (b &&& 127) * step ≤ 127 := le_trans (Nat.mul_le_mul_left _ hstep) (by rw [Nat.mul_one]; exact Nat.and_le_right)
    exact lt_of_le_of_lt (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by norm_num) (by omega : 7 * i ≤ 56))) (by norm_num)
  · obtain rfl : i = 9 := by omega
    rw [show pmaskAt 9 = 1 by decide]
    have hm : (b &&& 1) * step ≤ 1 := le_trans (Nat.mul_le_mul_left _ hstep) (by rw [Nat.mul_one]; exact Nat.and_le_right)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) (by norm_num)

theorem vStep_bounds {i : Nat} (hi : i < 10) (sl : List (BitVec 8))
    {out used act ok : Nat} (hout : out < 2 ^ 64) (hused : used ≤ sl.length) (hao : act + ok ≤ 1) :
    let st' := vStep i sl (out, used, act, ok)
    st'.1 < 2 ^ 64 ∧ st'.2.1 ≤ sl.length ∧ st'.2.2.1 + st'.2.2.2 ≤ 1 := by
  dsimp only [vStep]
  have hpres : (if used < sl.length then 1 else 0) ≤ 1 := by split <;> omega
  have hstep : act * (if used < sl.length then 1 else 0) ≤ 1 := by
    rcases (show act = 0 ∨ act = 1 by omega) with rfl | rfl
    · simp
    · simpa using hpres
  have hb := (sl.getD used 0#8).isLt
  have hcont : (sl.getD used 0#8).toNat >>> 7 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨Nat.or_lt_two_pow hout (chunk_lt_pow64 hi hstep), by split <;> omega, ?_⟩
  rcases (show act = 0 ∨ act = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega
  · by_cases hlt : used < sl.length <;> simp only [hlt, ↓reduceIte, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero] <;> omega

theorem vIter_succ_right : ∀ (n i : Nat) (sl : List (BitVec 8)) (st : Nat × Nat × Nat × Nat),
    vIter (n + 1) i sl st = vStep (i + n) sl (vIter n i sl st)
  | 0, _, _, _ => by simp [vIter]
  | n + 1, i, sl, st => by rw [vIter, vIter_succ_right n (i + 1) sl (vStep i sl st), ← vIter, show i + 1 + n = i + (n + 1) by omega]

private theorem vIter_inactive : ∀ (k i : Nat) (sl : List (BitVec 8)) (out used ok : Nat),
    vIter k i sl (out, used, 0, ok) = (out, used, 0, ok)
  | 0, _, _, _, _, _ => rfl
  | k + 1, i, sl, out, used, ok => by rw [vIter, show vStep i sl (out, used, 0, ok) = (out, used, 0, ok) by simp [vStep]]; exact vIter_inactive k (i + 1) sl out used ok

private theorem bv_or_shift_toNat (out : BitVec 64) (b : BitVec 8) {i : Nat} (hi : i < 10) :
    (out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))).toNat = out.toNat ||| ((b.toNat &&& pmaskAt i) <<< (7 * i)) := by
  have hchunk : (b.toNat &&& pmaskAt i) <<< (7 * i) < 2 ^ 64 := by simpa using chunk_lt_pow64 (b := b.toNat) (step := 1) hi le_rfl
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht64 : t < 64
  · rw [Nat.testBit_or]; change (out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))).getLsbD t = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show out.getLsbD t = out.toNat.testBit t from rfl, Nat.testBit_shiftLeft]
    congr 1; simp only [ht64, decide_true, Bool.true_and]
    by_cases hti : t < 7 * i
    · simp [hti, show ¬ (t ≥ 7 * i) by omega]
    · simp only [hti, decide_false, Bool.not_false, show t ≥ 7 * i by omega, decide_true, Bool.true_and]
      set u := t - 7 * i; have hu64 : u < 64 := by omega
      by_cases hi9 : i < 9
      · rw [show pmaskAt i = 2 ^ 7 - 1 from pmaskAt_lt_nine hi9, Nat.testBit_and, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
        simp only [hu64, decide_true, Bool.true_and]
        by_cases hu7 : u < 7
        · have h7f : (0x7f#8).getLsbD u = true := by match u, hu7 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide | _ + 7, h => omega
          simp only [hu7, decide_true, Bool.and_true, h7f]; rfl
        · by_cases hu8 : u < 8
          · rw [show u = 7 by omega]; simp
          · simp [BitVec.getLsbD_of_ge b u (by omega), hu7]
      · obtain rfl : i = 9 := by omega
        rw [show u = 0 by omega, show pmaskAt 9 = 2 ^ 1 - 1 by decide, Nat.testBit_and, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
        simp only [show 0 < 64 by decide, show 0 < 1 by decide, decide_true, Bool.true_and, Bool.and_true, show (0x7f#8).getLsbD 0 = true by decide]; rfl
  · have hpow : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.or_lt_two_pow out.isLt hchunk) hpow)]

private theorem bv8_high_zero_iff (b : BitVec 8) : (b &&& 0x80#8 = 0#8) ↔ b.toNat >>> 7 = 0 := by
  have hb := b.isLt; rw [Nat.shiftRight_eq_div_pow]; change (b &&& 0x80#8 = 0#8) ↔ b.toNat / 128 = 0
  constructor
  · intro h; have h7 := congrArg (·.getLsbD 7) h; simp only [BitVec.getLsbD_and] at h7
    rw [show (0x80#8).getLsbD 7 = true by decide, show (0#8).getLsbD 7 = false by decide, Bool.and_true] at h7
    have ht : b.toNat.testBit 7 = false := h7
    rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 7 = 128 by norm_num, decide_eq_false_iff_not] at ht; omega
  · intro hdiv; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp only [BitVec.getLsbD_and]
    by_cases hj7 : j = 7
    · rw [hj7]; have ht : b.toNat.testBit 7 = false := by rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 7 = 128 by norm_num, hdiv]; decide
      change (b.toNat.testBit 7 && (0x80#8).getLsbD 7) = (0#8).getLsbD 7; rw [ht]; decide
    · have h80 : (0x80#8).getLsbD j = false := by match j, (show j < 7 by omega) with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide | _ + 7, h => omega
      rw [h80, Bool.and_false]; simp

private theorem vIter_active : ∀ (k i : Nat), i + k = 10 → 1 ≤ k →
    ∀ (sl : List (BitVec 8)) (out : BitVec 64) (used : Nat), used ≤ sl.length →
    match decodeVarintLoop i out (sl.drop used) with
    | some (res, rem) => ∃ c, used + c ≤ sl.length ∧ sl.drop (used + c) = rem ∧ vIter k i sl (out.toNat, used, 1, 0) = (res.toNat, used + c, 0, 1)
    | none => (vIter k i sl (out.toNat, used, 1, 0)).2.2.2 = 0
  | 0, _, _, hk, _, _, _, _ => absurd hk (by omega)
  | k' + 1, i, hik, _, sl, out, used, hused => by
    by_cases hlt : used < sl.length
    · rw [List.drop_eq_getElem_cons hlt]; set b := sl[used]
      let out' : BitVec 64 := out ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
      have hout' : out'.toNat = out.toNat ||| ((b.toNat &&& pmaskAt i) <<< (7 * i)) := bv_or_shift_toNat out b (by omega)
      simp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN]
      by_cases hterm : b &&& 0x80#8 = 0#8
      · have hcont0 : b.toNat >>> 7 = 0 := (bv8_high_zero_iff b).mp hterm
        simp only [hterm, ↓reduceIte]
        exact ⟨1, by omega, rfl, by rw [vIter, show vStep i sl (out.toNat, used, 1, 0) = (out'.toNat, used + 1, 0, 1) by dsimp only [b] at hcont0 hout'; simp [vStep, hlt, hcont0, hout'], vIter_inactive]⟩
      · have hb256 := b.isLt; have hne : b.toNat >>> 7 ≠ 0 := fun h0 => hterm ((bv8_high_zero_iff b).mpr h0)
        have hcont1 : b.toNat >>> 7 = 1 := by rw [Nat.shiftRight_eq_div_pow] at hne ⊢; omega
        have hs : vStep i sl (out.toNat, used, 1, 0) = (out'.toNat, used + 1, 1, 0) := by dsimp only [b] at hcont1 hout'; simp [vStep, hlt, hcont1, hout']
        simp only [hterm, ↓reduceIte]
        by_cases hk0 : k' = 0
        · subst hk0; simp only [show i + 1 = 10 by omega, ↓reduceIte]; rw [vIter, hs, vIter]
        · simp only [show i + 1 ≠ 10 by omega, ↓reduceIte]; rw [vIter, hs]
          have ih := vIter_active k' (i + 1) (by omega) (by omega) sl out' (used + 1) (by omega)
          cases hdec : decodeVarintLoop (i + 1) out' (sl.drop (used + 1)) with
          | none => rwa [hdec] at ih
          | some p =>
            rcases p with ⟨res, rem⟩; rw [hdec] at ih; obtain ⟨c, hc1, hc2, hc3⟩ := ih
            exact ⟨1 + c, by omega, by rwa [show used + (1 + c) = used + 1 + c by omega], by rwa [show used + (1 + c) = used + 1 + c by omega]⟩
    · obtain rfl : used = sl.length := by omega
      rw [List.drop_length]; simp only [decodeVarintLoop]; rw [vIter, show vStep i sl (out.toNat, sl.length, 1, 0) = (out.toNat, sl.length, 0, 0) by simp [vStep], vIter_inactive]

private theorem decodeVarintLoop_suffix : ∀ (i : Nat) (out : BitVec 64) (sl res_rem : _) {res : BitVec 64} {rem : List (BitVec 8)},
    res_rem = (res, rem) → decodeVarintLoop i out sl = some res_rem → rem.length ≤ sl.length
  | _, _, [], _, _, _, _, h => by simp [decodeVarintLoop] at h
  | i, out, _ :: rest, _, res, rem, rfl, h => by
    simp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN] at h
    split at h
    · injection h with h'; injection h' with _ hrem; subst hrem; simp
    · by_cases hi10 : i + 1 = 10
      · simp [hi10] at h
      · simp only [hi10, ↓reduceIte] at h; exact le_trans (decodeVarintLoop_suffix (i + 1) _ rest _ rfl h) (by simp)

private theorem encode_drop_at (msg : List (BitVec 8)) (p : Nat) (hp : p ≤ msg.length) :
    (BitCodec.encode msg).drop (9 * p) = BitCodec.encode (msg.drop p) := by
  conv_lhs => rw [← List.take_append_drop p msg, encode_eq_fl, fl_append, List.append_assoc, ← encode_eq_fl]
  rw [← (show (fl (msg.take p)).length = 9 * p by rw [fl_length, List.length_take, Nat.min_eq_left hp]), List.drop_left]

private theorem word0_ver {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (v : BitVec 8) (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (v :: rest)).length = BitCodec.encode (v :: rest)) :
    (m0 a &&& 511) >>> 1 = v.toNat := by
  have hw0 : 0 < w := by omega
  have hlen : 9 ≤ (BitCodec.encode (v :: rest)).length := by
    change 9 ≤ (true :: (BitCodec.encode v ++ BitCodec.encode rest)).length; rw [List.length_cons, List.length_append, encode_bv_length]; omega
  have hsb := (unpackWords_eq_iff_sb hw0 m0 a (BitCodec.encode (v :: rest))).mp hunp
  have hand : m0 a &&& 511 = 1 + 2 * v.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi9 : i < 9
    · simp only [hi9, decide_true, Bool.and_true]
      have hbit := hsb i (by omega); unfold sb at hbit
      rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w), Nat.add_zero] at hbit; rw [hbit]
      cases i with
      | zero => simp only [Nat.testBit_zero]; change true = decide ((1 + 2 * v.toNat) % 2 = 1); symm; simp
      | succ k =>
        rw [Nat.testBit_succ, show (1 + 2 * v.toNat) / 2 = v.toNat by omega]
        have hk8 : k < 8 := by omega
        change (BitCodec.encode v ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; omega) = v.toNat.testBit k
        rw [List.getElem_append_left (by rw [encode_bv_length]; exact hk8)]
        change (List.ofFn fun (j : Fin 8) => v.getLsbD j.val)[k]'(by simpa using hk8) = _; rw [List.getElem_ofFn]; rfl
    · simp only [hi9, decide_false, Bool.and_false]
      have hv := v.isLt; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 9 ≤ i by omega)
      exact (Nat.testBit_lt_two_pow (by omega)).symm
  rw [hand, Nat.shiftRight_eq_div_pow]; omega

/-! ## 2. Machine code (`274` instructions, `0` wide bits) -/

@[expose] def spqrExtra (n : Nat) : Nat := 38 * n + 1350

@[expose] def spqrPrologue (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 u5, .load xA xA, .load u2 xA,
   .bin .add xA xA u5, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u3 u5 xMask,
   .bin .sub xMask u3 u5, .bin .add xMask u3 xMask, .const xB 9, .bin .shiftLeft xB u5 xB,
   .bin .sub xB xB u5, .const u3 1]

@[expose] def verAndInit1 : List (RAMInstr numRegs) :=
  [.load u4 xA, .bin .and u4 u4 xB, .const u5 1, .bin .shiftRight u4 u4 u5, .bin .add u1 regHp u5,
   .store u1 u4, .const xD 0, .const xP 0, .const xS 9, .const u5 7, .const xE 10, .bin .mul xE xE u5, .const xF 2]

@[expose] def vfixA : List (RAMInstr numRegs) :=
  [.const u1 1, .const u5 7, .bin .and u2 u3 u1, .bin .shiftRight u3 u3 u1, .bin .shiftRight u4 xF u1,
   .bin .and xF xF u1, .bin .mul u2 u4 u2, .bin .shiftRight u4 u3 u5, .bin .sub u5 u1 u4,
   .bin .mul u5 u2 u5, .bin .add xF xF u5, .bin .mul u4 u2 u4, .bin .add u4 u4 u4, .bin .add xF xF u4]

@[expose] def vfixB : List (RAMInstr numRegs) :=
  [.const u4 8, .const u5 7, .bin .mul u4 u4 u5, .bin .add u4 u4 u1, .bin .sub u4 u4 xP,
   .bin .sub u4 u1 u4, .const u5 6, .bin .mul u4 u5 u4, .const u5 7, .bin .sub u4 u5 u4,
   .bin .shiftLeft u4 u1 u4, .bin .sub u4 u4 u1, .bin .and u3 u3 u4, .bin .mul u3 u3 u2,
   .bin .shiftLeft u3 u3 xP, .bin .or xD xD u3, .const u4 9, .bin .mul u2 u4 u2, .bin .add xS xS u2, .bin .add xP xP u5]

@[expose] def vbodyCode : List (RAMInstr numRegs) := rdCode ++ (vfixA ++ vfixB)
@[expose] def spqrVarLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xP xE) (oL + 55) :: vbodyCode ++ [.jump oL]

@[expose] def betweenPasses : List (RAMInstr numRegs) :=
  [.const u5 3, .bin .add u1 regHp u5, .store u1 xD, .const u5 1, .bin .and u2 xF u5, .bin .sub u3 u5 xD,
   .bin .sub u3 u5 u3, .bin .mul xF u2 u3, .bin .add xF xF xF, .const xD 0, .const xP 0]

@[expose] def checkPass2 : List (RAMInstr numRegs) :=
  [.const u5 5, .bin .add u1 regHp u5, .store u1 xD, .const u4 1, .bin .and u2 xF u4, .const u5 4,
   .const u3 8, .bin .mul u5 u5 u3, .bin .shiftRight u3 xD u5, .bin .sub u3 u4 u3, .bin .mul u3 u2 u3]

@[expose] def spqrParseNonEmpty (oNE : Nat) : List (RAMInstr numRegs) :=
  verAndInit1 ++ (spqrVarLoop (oNE + 13) ++ (betweenPasses ++ (spqrVarLoop (oNE + 79) ++ checkPass2)))

@[expose] def emptyPrep : List (RAMInstr numRegs) :=
  [.const u4 0, .const u5 1, .bin .add u1 regHp u5, .store u1 u4, .const u5 3, .bin .add u1 regHp u5,
   .store u1 u4, .const u5 5, .bin .add u1 regHp u5, .store u1 u4, .const xS 0, .const u3 1, .const u4 1]

@[expose] def spqrInvalidArm (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .const u2 0, .store u1 u2]

@[expose] def validHeadersA : List (RAMInstr numRegs) :=
  [.const u2 8, .store regHp u2, .bin .mul u3 u2 u2, .const u5 2, .bin .add u1 regHp u5, .store u1 u3,
   .const u5 4, .bin .mul u3 u5 u2, .bin .add u1 regHp u5, .store u1 u3, .const u5 6, .bin .add u4 regHp u5,
   .store u4 u1, .const u5 13, .bin .add u3 regHp u5, .const u5 7, .bin .add u1 regHp u5, .store u1 u3,
   .bin .add u1 regHp u2, .const u5 2, .bin .add u3 regHp u5, .store u1 u3]

@[expose] def validHeadersB : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add u2 regHp u5, .store u2 u4, .const u5 10, .bin .add u4 regHp u5, .store u4 regHp,
   .const u5 11, .bin .add u2 regHp u5, .store u2 u1, .const u5 12, .bin .add xF regHp u5, .store xF u4,
   .const u5 1, .bin .add regHp xF u5, .bin .sub u2 xA u5, .load u2 u2, .bin .sub u3 u2 xS, .store regHp u3,
   .bin .sub xE u2 u5, .bin .add xD regHp u5, .const xP 0, .store xD xP]

@[expose] def spqrValidTail (dst oValid : Nat) : List (RAMInstr numRegs) :=
  (validHeadersA ++ validHeadersB) ++ (copyLoop (oValid + 44) ++ whisperFinOpt dst)

@[expose] def spqrInnerIte (dst oInner : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oInner + 6) :: (spqrInvalidArm dst ++ (.jump (oInner + 98) :: spqrValidTail dst (oInner + 6)))

@[expose] def spqrPreambleFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  (spqrPrologue w dst ++ (.branch (.eq u2 u3) (oF + 163) :: (spqrParseNonEmpty (oF + 17) ++ (.jump (oF + 176) :: emptyPrep)))) ++
    spqrInnerIte dst (oF + 176)

@[simp] theorem spqrPrologue_length (w dst : Nat) : (spqrPrologue w dst).length = 16 := rfl
@[simp] theorem verAndInit1_length : verAndInit1.length = 13 := rfl
@[simp] theorem vfixA_length : vfixA.length = 14 := rfl
@[simp] theorem vfixB_length : vfixB.length = 20 := rfl
@[simp] theorem betweenPasses_length : betweenPasses.length = 11 := rfl
@[simp] theorem checkPass2_length : checkPass2.length = 11 := rfl
@[simp] theorem emptyPrep_length : emptyPrep.length = 13 := rfl
@[simp] theorem spqrInvalidArm_length (dst : Nat) : (spqrInvalidArm dst).length = 4 := rfl
@[simp] theorem validHeadersA_length : validHeadersA.length = 22 := rfl
@[simp] theorem validHeadersB_length : validHeadersB.length = 22 := rfl
@[simp] theorem vbodyCode_length : vbodyCode.length = 53 := by simp [vbodyCode]
@[simp] theorem spqrVarLoop_length (oL : Nat) : (spqrVarLoop oL).length = 55 := by simp [spqrVarLoop]
@[simp] theorem spqrParseNonEmpty_length (oNE : Nat) : (spqrParseNonEmpty oNE).length = 145 := by simp [spqrParseNonEmpty]
@[simp] theorem spqrValidTail_length (dst oValid : Nat) : (spqrValidTail dst oValid).length = 92 := by simp [spqrValidTail]
@[simp] theorem spqrInnerIte_length (dst oInner : Nat) : (spqrInnerIte dst oInner).length = 98 := by simp [spqrInnerIte]
@[simp] theorem spqrPreambleFin_length (w dst oF : Nat) : (spqrPreambleFin w dst oF).length = 274 := by simp [spqrPreambleFin]

/-! ## 3. Deterministic block specifications -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def VarInv (w fp hp a S0 : Nat) (sl : List (BitVec 8)) (m : Nat → Nat) (q0 : Nat)
    (st : Nat × Nat × Nat × Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 10 ∧ st.1 < 2 ^ 64 ∧ st.2.1 ≤ sl.length ∧ st.2.2.1 + st.2.2.2 ≤ 1 ∧
  c.queries = q0 ∧ c.data.mem = m ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧ c.data.regs xE = 70 ∧
  c.data.regs xB = 511 ∧ c.data.regs xD = st.1 ∧ c.data.regs xS = S0 + 9 * st.2.1 ∧
  c.data.regs xP = 7 * (10 - k) ∧ c.data.regs xF = 2 * st.2.2.1 + st.2.2.2

@[expose] def vbodyG (c : RAMCfg numRegs) : RAMCfg numRegs := execs vfixB (execs vfixA (execs rdCode c))

private theorem fits_lt_pow64 {v : Nat} (hw : 64 ≤ w) (hv : v < 2 ^ 64) : Fits w v :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hw)

set_option linter.unusedSimpArgs false in
private theorem vfixA_det (o : Nat) (hb : BlockAt p o vfixA) (g act ok : Nat) (hw : 64 ≤ w) (hg : g < 2 ^ 9) (hao : act + ok ≤ 1) :
    DetB (spec := spec) w M p o 14 (fun c => c.data.regs u3 = g ∧ c.data.regs xF = 2 * act + ok) (execs vfixA)
      (fun c c' =>
        let pres := g &&& 1; let b := g >>> 1; let step := act * pres; let cont := b >>> 7; let doneNow := step * (1 - cont)
        c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u1 = 1 ∧ c'.data.regs u2 = step ∧ c'.data.regs u3 = b ∧
        c'.data.regs xF = 2 * (step * cont) + (ok + doneNow) ∧ ∀ r : Fin numRegs, r.val < 11 → r ≠ xF → c'.data.regs r = c.data.regs r) 14 := by
  have hw16 : 16 ≤ w := by omega
  have hpres : g &&& 1 ≤ 1 := Nat.and_le_right
  have hb256 : g >>> 1 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hcont : (g >>> 1) >>> 7 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hact_sh : (2 * act + ok) >>> 1 = act := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hok_and : (2 * act + ok) &&& 1 = ok := by rw [Nat.and_one_is_mod]; omega
  have hstep : act * (g &&& 1) ≤ 1 := by
    rcases (show act = 0 ∨ act = 1 by omega) with rfl | rfl
    · simp
    · simpa using hpres
  have hdone : (act * (g &&& 1)) * (1 - ((g >>> 1) >>> 7)) ≤ 1 := by rcases (show act * (g &&& 1) = 0 ∨ act * (g &&& 1) = 1 by omega) with h | h <;> (rw [h]; omega)
  have hnext : (act * (g &&& 1)) * ((g >>> 1) >>> 7) ≤ 1 := by rcases (show act * (g &&& 1) = 0 ∨ act * (g &&& 1) = 1 by omega) with h | h <;> (rw [h]; omega)
  exact det_straight_both vfixA o hb fun c ⟨hu3, hxF⟩ => by
    refine ⟨by exec_simp [vfixA, hu3, hxF, hact_sh, hok_and]; and_intros <;> exact fits_two_pow_le hw16 (by omega), ?_⟩
    exec_simp [vfixA, hu3, hxF, hact_sh, hok_and]
    refine ⟨by omega, fun r hr hne => ?_⟩
    have h11 : r ≠ u1 := fun h => by subst h; simp at hr
    have h12 : r ≠ u2 := fun h => by subst h; simp at hr
    have h13 : r ≠ u3 := fun h => by subst h; simp at hr
    have h14 : r ≠ u4 := fun h => by subst h; simp at hr
    have h15 : r ≠ u5 := fun h => by subst h; simp at hr
    exec_simp [vfixA, hne, h11, h12, h13, h14, h15]

set_option linter.unusedSimpArgs false in
private theorem vfixB_det (o : Nat) (hb : BlockAt p o vfixB) (out S i step b : Nat) (hw : 64 ≤ w)
    (hi : i < 10) (hout : out < 2 ^ 64) (hstep : step ≤ 1) (_hb256 : b < 256) (hfS : Fits w (S + 9)) :
    DetB (spec := spec) w M p o 20
      (fun c => c.data.regs u1 = 1 ∧ c.data.regs u2 = step ∧ c.data.regs u3 = b ∧ c.data.regs xD = out ∧ c.data.regs xS = S ∧ c.data.regs xP = 7 * i)
      (execs vfixB)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xD = out ||| (((b &&& pmaskAt i) * step) <<< (7 * i)) ∧ c'.data.regs xS = S + 9 * step ∧
        c'.data.regs xP = 7 * (i + 1) ∧ ∀ r : Fin numRegs, r.val < 11 → r ≠ xD → r ≠ xS → r ≠ xP → c'.data.regs r = c.data.regs r) 20 := by
  have hw16 : 16 ≤ w := by omega
  let is9 := 1 - (57 - 7 * i); have his9 : is9 ≤ 1 := by omega
  have hwid : 7 - 6 * is9 = 7 ∨ 7 - 6 * is9 = 1 := by omega
  have hshl_wid : 1 <<< (7 - 6 * is9) ≤ 128 := by rcases hwid with h | h <;> (rw [h]; decide)
  have hshl_pos : 1 ≤ 1 <<< (7 - 6 * is9) := by rcases hwid with h | h <;> (rw [h]; decide)
  have hpow_wid : 2 ^ (7 - 6 * (1 - (8 * 7 + 1 - 7 * i))) ≤ 128 := by change 2 ^ (7 - 6 * is9) ≤ 128; rcases hwid with h | h <;> (rw [h]; decide)
  have hpm : (1 <<< (7 - 6 * is9)) - 1 = pmaskAt i := rfl
  have hand_pm : b &&& pmaskAt i ≤ 127 := by
    by_cases hi9 : i < 9
    · rw [pmaskAt_lt_nine hi9]; exact Nat.and_le_right
    · obtain rfl : i = 9 := by omega
      rw [show pmaskAt 9 = 1 by decide]; exact le_trans Nat.and_le_right (by decide)
  have hmul_pm : (b &&& pmaskAt i) * step ≤ 127 := le_trans (Nat.mul_le_mul_left _ hstep) (by omega)
  have hchunk64 := chunk_lt_pow64 (b := b) hi hstep; have hor64 := Nat.or_lt_two_pow hout hchunk64
  exact det_straight_both vfixB o hb fun c ⟨hu1, hu2, hu3, hxD, hxS, hxP⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [vfixB, hu1, hu2, hu3, hxD, hxS, hxP]
      and_intros <;> first
        | exact fits_two_pow_le hw16 (by omega)
        | exact fits_mono hfS (by omega)
        | (rw [hpm]; exact fits_two_pow_le hw16 (by omega))
        | (rw [hpm]; exact fits_lt_pow64 hw hchunk64)
        | (rw [hpm]; exact fits_lt_pow64 hw hor64)
    · exec_simp [vfixB, hu1, hu2, hu3, hxD, hxS, hxP]
      refine ⟨rfl, by omega, fun r hr hD hS hP => ?_⟩
      have h11 : r ≠ u1 := fun h => by subst h; simp at hr
      have h12 : r ≠ u2 := fun h => by subst h; simp at hr
      have h13 : r ≠ u3 := fun h => by subst h; simp at hr
      have h14 : r ≠ u4 := fun h => by subst h; simp at hr
      have h15 : r ≠ u5 := fun h => by subst h; simp at hr
      exec_simp [vfixB, hD, hS, hP, h11, h12, h13, h14, h15]

theorem vbody_det (oB : Nat) (hb : BlockAt p oB vbodyCode) (fp hp a S0 : Nat)
    (sl : List (BitVec 8)) (m : Nat → Nat) (q0 : Nat) (st : Nat × Nat × Nat × Nat) (k : Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + (S0 + 9 * sl.length) / w + 1)) (hfS0 : Fits w (S0 + 9 * sl.length + 9))
    (hsb_sl : ∀ t (ht : t < 9 * sl.length + 1), sb w m a (S0 + t) = (BitCodec.encode sl)[t]'(by rw [enc_len]; exact ht)) :
    DetB (spec := spec) w M p oB 53 (VarInv w fp hp a S0 sl m q0 st (k + 1)) vbodyG
      (fun _ c' => VarInv w fp hp a S0 sl m q0 (vStep (10 - (k + 1)) sl st) k c') 53 := by
  have hw16 : 16 ≤ w := by omega
  have hw0 : 0 < w := by omega
  by_cases hk : k + 1 ≤ 10 ∧ st.1 < 2 ^ 64 ∧ st.2.1 ≤ sl.length ∧ st.2.2.1 + st.2.2.2 ≤ 1
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 53 53 vbodyG (fun _ _ => True)).mono'
      (fun _ hc => hk ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) (fun _ _ hc _ => (hk ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩).elim) le_rfl
  rcases st with ⟨out, used, act, ok⟩; obtain ⟨hk10, hout, hused, hao⟩ := hk; dsimp only at hout hused hao
  let i := 10 - (k + 1); have hi : i < 10 := by omega
  let S := S0 + 9 * used; let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hS_le : S ≤ S0 + 9 * sl.length := by omega
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa (by have := Nat.div_le_div_right (c := w) hS_le; omega)
  have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
  have hR := (rd_det (spec := spec) (M := M) oB hb.left a S hw16 hfa' (fits_mono hfS0 (by omega))).mono'
    (Pre' := VarInv w fp hp a S0 sl m q0 (out, used, act, ok) (k + 1))
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧ c'.data.regs u3 = g) ∧
      VarInv w fp hp a S0 sl m q0 (out, used, act, ok) (k + 1) c)
    (fun _ hc => ⟨hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun _ _ hc hq => ⟨⟨hq.1, hq.2.1, hq.2.2.1, by rw [hq.2.2.2, hc.2.2.2.2.2.1]⟩, hc⟩) le_rfl
  have hRA := det_seq hR (vfixA_det (spec := spec) (M := M) (oB + 19) hb.right.left g act ok hw hg9 hao)
    fun _ _ _ ⟨⟨_, _, hkeep, hu3⟩, hI⟩ => ⟨hu3, by rw [hkeep xF (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hstep_le : act * (g &&& 1) ≤ 1 := by
    rcases (show act = 0 ∨ act = 1 by omega) with rfl | rfl
    · simp
    · simpa using (Nat.and_le_right : g &&& 1 ≤ 1)
  have hb256 : g >>> 1 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hAll := det_seq hRA (vfixB_det (spec := spec) (M := M) (oB + 19 + 14) (hb.right.right : BlockAt p (oB + 19 + 14) vfixB) out S i
      (act * (g &&& 1)) (g >>> 1) hw hi hout hstep_le hb256 (fits_mono hfS0 (by omega)))
    fun _ _ _ ⟨⟨⟨_, _, hkeep1, _⟩, hI⟩, ⟨_, _, hu1, hu2, hu3, _, hkeep2⟩⟩ =>
      ⟨hu1, hu2, hu3,
       by rw [hkeep2 xD (by decide) (by decide), hkeep1 xD (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [hkeep2 xS (by decide) (by decide), hkeep1 xS (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [hkeep2 xP (by decide) (by decide), hkeep1 xP (by decide)]; exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine hAll.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨⟨hq1, hm1, hkeep1, _⟩, hI⟩, ⟨hq2, hm2, _, _, _, hxF2, hkeep2⟩⟩, ⟨hq3, hm3, hxD3, hxS3, hxP3, hkeep3⟩⟩ => ?_) le_rfl
  have hpres_eq : (g &&& 1) = (if used < sl.length then 1 else 0) := by
    rw [and_one_of_testBit, rdVal_sb hw0 m a S 9 0 (by omega) (by omega), show S + 0 = S0 + 9 * used by omega,
      hsb_sl (9 * used) (by omega), show (BitCodec.encode sl)[9 * used]'(by rw [enc_len]; omega) =
        (frameF sl.length (dB sl))[9 * used]'(by rw [frameF_length]; omega) by simp only [encode_bytes_dB], frameF_getElem]
    by_cases hu_lt : used < sl.length
    · simp [hu_lt, show 9 * used ≠ 9 * sl.length by omega]
    · obtain rfl : used = sl.length := by omega
      simp
  have hb_when : used < sl.length → g >>> 1 = (sl.getD used 0#8).toNat := fun hu_lt => by
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht8 : t < 8
    · rw [Nat.testBit_shiftRight, rdVal_sb hw0 m a S 9 (1 + t) (by omega) (by omega), show S + (1 + t) = S0 + (9 * used + 1 + t) by omega,
        hsb_sl (9 * used + 1 + t) (by omega), show (BitCodec.encode sl)[9 * used + 1 + t]'(by rw [enc_len]; omega) =
          (frameF sl.length (dB sl))[9 * used + 1 + t]'(by rw [frameF_length]; omega) by simp only [encode_bytes_dB], frameF_getElem]
      simp only [show 9 * used + 1 + t ≠ 9 * sl.length by omega, ite_false, show (9 * used + 1 + t) % 9 = t + 1 by omega,
        show (9 * used + 1 + t) / 9 = used by omega, show t + 1 ≠ 0 by omega, show 8 * used + (t + 1) - 1 = 8 * used + t by omega]
      unfold dB; rw [show (8 * used + t) / 8 = used by omega, show (8 * used + t) % 8 = t by omega]; rfl
    · have hpow : 256 ≤ 2 ^ t := le_trans (by norm_num : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb256 hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le (sl.getD used 0#8).isLt hpow)]
  have hvB := vStep_bounds hi sl hout hused hao
  have hkeep_all : ∀ r : Fin numRegs, r.val < 11 → r ≠ xD → r ≠ xS → r ≠ xP → r ≠ xF →
      (execs vfixB (execs vfixA (execs rdCode c))).data.regs r = c.data.regs r :=
    fun r hr h1 h2 h3 h4 => by rw [hkeep3 r hr h1 h2 h3, hkeep2 r hr h4, hkeep1 r hr]
  obtain ⟨_, _, _, _, hq0, hm0, hfp, hhp, hW', hM', hA', hE', hB', _, _, _, _⟩ := hI
  refine ⟨by omega, hvB.1, hvB.2.1, hvB.2.2, by show (execs vfixB (execs vfixA (execs rdCode c))).queries = q0; rw [hq3, hq2, hq1, hq0],
    by show (execs vfixB (execs vfixA (execs rdCode c))).data.mem = m; rw [hm3, hm2, hm1, hm0],
    by rw [hkeep_all regFp (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hfp,
    by rw [hkeep_all regHp (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hhp,
    by rw [hkeep_all xW (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hW',
    by rw [hkeep_all xMask (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM',
    by rw [hkeep_all xA (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hA',
    by rw [hkeep_all xE (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hE',
    by rw [hkeep_all xB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB',
    by show (execs vfixB (execs vfixA (execs rdCode c))).data.regs xD = _; rw [hxD3]; by_cases hu_lt : used < sl.length <;> simp [vStep, i, hpres_eq, hu_lt, hb_when],
    by show (execs vfixB (execs vfixA (execs rdCode c))).data.regs xS = _; rw [hxS3, hpres_eq]; dsimp only [vStep]; omega,
    by show (execs vfixB (execs vfixA (execs rdCode c))).data.regs xP = _; rw [hxP3, show 10 - k = i + 1 by omega],
    by show (execs vfixB (execs vfixA (execs rdCode c))).data.regs xF = _; rw [hkeep3 xF (by decide) (by decide) (by decide) (by decide), hxF2]
       by_cases hu_lt : used < sl.length <;> simp [vStep, hpres_eq, hu_lt, hb_when]⟩

theorem spqrVarLoop_det (oL : Nat) (hb : BlockAt p oL (spqrVarLoop oL))
    (fp hp a S0 : Nat) (sl : List (BitVec 8)) (m : Nat → Nat) (q0 act0 : Nat)
    (hw : 64 ≤ w) (_hact0 : act0 ≤ 1) (hfa : Fits w (a + (S0 + 9 * sl.length) / w + 1)) (hfS0 : Fits w (S0 + 9 * sl.length + 9))
    (hsb_sl : ∀ t (ht : t < 9 * sl.length + 1), sb w m a (S0 + t) = (BitCodec.encode sl)[t]'(by rw [enc_len]; exact ht)) :
    ∃ g, DetB (spec := spec) w M p oL 55 (VarInv w fp hp a S0 sl m q0 (0, 0, act0, 0) 10) g
      (fun _ c' => VarInv w fp hp a S0 sl m q0 (vIter 10 0 sl (0, 0, act0, 0)) 0 c') 551 := by
  have hbr : p[oL]? = some (.branch (.eq xP xE) (oL + 53 + 2)) := (hb.left (b₁ := [_]) (b₂ := vbodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 53]? = some (.jump oL) := by
    have := hb.get (i := 1 + vbodyCode.length) (by simp [spqrVarLoop]); rw [← Nat.add_assoc] at this
    simpa [spqrVarLoop, vbodyCode, rdCode, vfixA, vfixB] using this
  have hbody : BlockAt p (oL + 1) vbodyCode := (show BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 55)] ++ (vbodyCode ++ [.jump oL])) by simpa [spqrVarLoop] using hb).right.left
  let stAt (k : Nat) := vIter (10 - k) 0 sl (0, 0, act0, 0)
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (tB := 53) (.eq xP xE)
    (fun k c => VarInv w fp hp a S0 sl m q0 (stAt k) k c) (gB := vbodyG) hbr hj
    (fun _ _ _ hI => by simpa [VarInv, goto] using hI)
    (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ 10
      · rw [show stAt k = vStep (10 - (k + 1)) sl (stAt (k + 1)) by
          show vIter (10 - k) 0 sl _ = _; rw [show 10 - k = (10 - (k + 1)) + 1 by omega, vIter_succ_right, Nat.zero_add]]
        exact vbody_det (oL + 1) hbody fp hp a S0 sl m q0 (stAt (k + 1)) k hw hfa hfS0 hsb_sl
      · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 53 53 vbodyG (fun _ _ => True)).mono'
          (fun _ hc => hk hc.1) (fun _ _ hc _ => (hk hc.1).elim) le_rfl) 10⟩

@[expose] def ProloguePost (w fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xA = x + 1 ∧ c.data.regs u1 = fp + dst ∧ c.data.regs u2 = m0 x ∧ c.data.regs u3 = 1

set_option linter.unusedSimpArgs false in
theorem spqrPrologue_det (dst oF : Nat) (hb : BlockAt p oF (spqrPrologue w dst))
    (q0 fp hp x extra : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + extra)) (hdst : fp + dst + 2 ≤ hp) (hx : x + 1 ≤ hp) :
    DetB (spec := spec) w M p oF 16
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (spqrPrologue w dst)) (fun _ c' => ProloguePost w fp hp dst x m0 q0 c') 16 := by
  have hw16 : 16 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  exact det_straight_both (spqrPrologue w dst) oF hb fun _ ⟨hq, hfp, hhp, hm, hx0⟩ =>
    ⟨by exec_simp [spqrPrologue, hfp, hhp, hm, hfd1, hx0]
        exact ⟨fits_two_pow_le hw16 (by norm_num), fits_mono hfit (by omega), fits_mono hfit (by omega),
          fits_mono hfit (by omega), fits_mono hfit (by omega), hwfit, fits_mono hwfit (Nat.sub_le _ _),
          shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1,
          fits_two_pow_le hw16 (by norm_num), fits_two_pow_le hw16 (by decide), fits_two_pow_le hw16 (by decide), fits_two_pow_le hw16 (by norm_num)⟩,
     by exec_simp [ProloguePost, spqrPrologue, hq, hfp, hhp, hm, hfd1, hx0, shift_mask_full hw1]⟩

@[expose] def ParsedMid (w fp hp x : Nat) (msg : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = x + 1 ∧ c.data.regs u4 = 1 ∧
  (∀ a, a < hp → c.data.mem a = m0 a) ∧
  match msgPreamble msg with
  | .ok pr => c.data.regs u3 = 1 ∧ ∃ p0, p0 ≤ msg.length ∧ msg.drop p0 = pr.remaining ∧
      c.data.regs xS = 9 * p0 ∧ c.data.mem (hp + 1) = pr.version.toNat ∧ c.data.mem (hp + 3) = pr.epoch.toNat ∧ c.data.mem (hp + 5) = pr.index.toNat
  | .error _ => c.data.regs u3 = 0

set_option linter.unusedSimpArgs false in
theorem emptyPrep_det (oE : Nat) (hb : BlockAt p oE emptyPrep) (q0 fp hp dst x : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra 0)) :
    DetB (spec := spec) w M p oE 13 (ProloguePost w fp hp dst x m0 q0) (execs emptyPrep) (fun _ c' => ParsedMid w fp hp x [] m0 q0 c') 13 := by
  have hw16 : 16 ≤ w := by omega
  unfold spqrExtra at hfit
  exact det_straight_both emptyPrep oE hb fun _ ⟨hq, hfp, hhp, hm, hW', hM', hB', hA', _⟩ => by
    refine ⟨by exec_simp [emptyPrep, hhp]; det_fits, ?_⟩
    exec_simp [ParsedMid, emptyPrep, hq, hfp, hhp, hm, hW', hM', hB', hA']
    refine ⟨fun a ha => by simp only [show a ≠ hp + 5 by omega, show a ≠ hp + 3 by omega, show a ≠ hp + 1 by omega, ↓reduceIte], ?_⟩
    simp only [msgPreamble, msg_preamble, true_and]
    exact ⟨0, le_rfl, rfl, rfl,
      by simp only [show hp + 1 ≠ hp + 5 by omega, show hp + 1 ≠ hp + 3 by omega, ↓reduceIte]; rfl,
      by simp only [show hp + 3 ≠ hp + 5 by omega, ↓reduceIte]; rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem verAndInit1_det (oV : Nat) (hb : BlockAt p oV verAndInit1) (q0 fp hp dst x : Nat)
    (v : BitVec 8) (rest : List (BitVec 8)) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hfit : Fits w (hp + spqrExtra (v :: rest).length))
    (hunp : unpackWords w m0 (x + 1) (BitCodec.encode (v :: rest)).length = BitCodec.encode (v :: rest)) :
    DetB (spec := spec) w M p oV 13 (ProloguePost w fp hp dst x m0 q0) (execs verAndInit1)
      (fun _ c' => VarInv w fp hp (x + 1) 9 rest (Function.update m0 (hp + 1) v.toNat) q0 (0, 0, 1, 0) 10 c') 13 := by
  have hw16 : 16 ≤ w := by omega
  have hver := word0_ver hw16 m0 (x + 1) v rest hunp
  have hand : m0 (x + 1) &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hsh : (m0 (x + 1) &&& 511) >>> 1 < 256 := by rw [hver]; exact v.isLt
  unfold spqrExtra at hfit
  exact det_straight_both verAndInit1 oV hb fun _ ⟨hq, hfp, hhp, hm, hW', hM', hB', hA', _⟩ =>
    ⟨by exec_simp [verAndInit1, hhp, hm, hB', hA']; det_fits,
     by exec_simp [VarInv, verAndInit1, hq, hfp, hhp, hm, hW', hM', hB', hA', hver, Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_refl, Nat.zero_le]⟩

set_option linter.unusedSimpArgs false in
theorem betweenPasses_det (oB : Nat) (hb : BlockAt p oB betweenPasses) (fp hp a S1 : Nat)
    (sl2 : List (BitVec 8)) (m1 : Nat → Nat) (q0 : Nat) (st1 : Nat × Nat × Nat × Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + 4)) :
    DetB (spec := spec) w M p oB 11
      (fun c => st1.1 < 2 ^ 64 ∧ st1.2.2.1 + st1.2.2.2 ≤ 1 ∧ c.queries = q0 ∧ c.data.mem = m1 ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xE = 70 ∧ c.data.regs xB = 511 ∧ c.data.regs xD = st1.1 ∧
        c.data.regs xS = S1 ∧ c.data.regs xF = 2 * st1.2.2.1 + st1.2.2.2)
      (execs betweenPasses)
      (fun _ c' => let ok_ep := st1.2.2.2 * (if st1.1 = 0 then 0 else 1)
        VarInv w fp hp a S1 sl2 (Function.update m1 (hp + 3) st1.1) q0 (0, 0, ok_ep, 0) 10 c') 11 := by
  have hw16 : 16 ≤ w := by omega
  rcases st1 with ⟨ep, u_1, act1, ok1⟩
  exact det_straight_both betweenPasses oB hb fun _ ⟨hep, hao, hq, hm, hfp, hhp, hW', hM', hA', hE', hB', hxD, hxS, hxF⟩ => by
    dsimp only at hep hao hxD hxF ⊢
    have hok_and : (2 * act1 + ok1) &&& 1 = ok1 := by rw [Nat.and_one_is_mod]; omega
    have hnz : 1 - (1 - ep) = (if ep = 0 then 0 else 1) := by split <;> omega
    have hmul_ok : ok1 * (if ep = 0 then 0 else 1) ≤ 1 := by split <;> omega
    refine ⟨by exec_simp [betweenPasses, hhp, hxD, hxF, hok_and, hnz]; det_fits, ?_⟩
    exec_simp [VarInv, betweenPasses, hq, hm, hfp, hhp, hW', hM', hA', hE', hB', hxD, hxS, hxF, hok_and, hnz, Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_refl, Nat.zero_le]
    exact ⟨hmul_ok, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem checkPass2_det (oC : Nat) (hb : BlockAt p oC checkPass2) (fp hp a S2 : Nat)
    (m2 : Nat → Nat) (q0 : Nat) (st2 : Nat × Nat × Nat × Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + 6)) :
    DetB (spec := spec) w M p oC 11
      (fun c => st2.1 < 2 ^ 64 ∧ st2.2.2.1 + st2.2.2.2 ≤ 1 ∧ c.queries = q0 ∧ c.data.mem = m2 ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xB = 511 ∧ c.data.regs xD = st2.1 ∧ c.data.regs xS = S2 ∧ c.data.regs xF = 2 * st2.2.2.1 + st2.2.2.2)
      (execs checkPass2)
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = Function.update m2 (hp + 5) st2.1 ∧
        c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xB = 511 ∧ c'.data.regs xS = S2 ∧
        c'.data.regs u3 = st2.2.2.2 * (if st2.1 < 2 ^ 32 then 1 else 0) ∧ c'.data.regs u4 = 1) 11 := by
  have hw16 : 16 ≤ w := by omega
  rcases st2 with ⟨idx, u_2, act2, ok2⟩
  exact det_straight_both checkPass2 oC hb fun _ ⟨hidx, hao, hq, hm, hfp, hhp, hW', hM', hA', hB', hxD, hxS, hxF⟩ => by
    dsimp only at hidx hao hxD hxF ⊢
    have h48 : 4 * 8 = 32 := rfl; have hok_and : (2 * act2 + ok2) &&& 1 = ok2 := by rw [Nat.and_one_is_mod]; omega
    have hshr : idx >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hlt32 : 1 - (idx >>> 32) = (if idx < 2 ^ 32 then 1 else 0) := by rw [Nat.shiftRight_eq_div_pow]; split <;> omega
    have hmul : ok2 * (if idx < 2 ^ 32 then 1 else 0) ≤ 1 := by split <;> omega
    refine ⟨?_, by exec_simp [checkPass2, hq, hm, hfp, hhp, hW', hM', hA', hB', hxD, hxS, hxF, hok_and, h48, hlt32]⟩
    exec_simp [checkPass2, hhp, hxD, hxF, hok_and, h48, hlt32]
    and_intros <;> first | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfit (by omega) | exact fits_lt_pow64 hw (by omega)

theorem sb_slice_of_blob {m0 m : Nat → Nat} {hbase hp x p0 : Nat} {msg : List (BitVec 8)}
    (hw0 : 0 < w) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg)) (hlow : ∀ a, a < hp → m a = m0 a) (hp0 : p0 ≤ msg.length) :
    ∀ t (ht : t < 9 * (msg.drop p0).length + 1), sb w m (x + 1) (9 * p0 + t) = (BitCodec.encode (msg.drop p0))[t]'(by rw [enc_len]; exact ht) := by
  intro t ht
  have hdl : (msg.drop p0).length = msg.length - p0 := List.length_drop
  have htot : 9 * p0 + t < (BitCodec.encode msg).length := by rw [enc_len]; omega
  obtain ⟨_, _, hxp, hunp⟩ := hBlob
  have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) (BitCodec.encode msg)).mp hunp (9 * p0 + t) htot
  rw [show sb w m (x + 1) (9 * p0 + t) = sb w m0 (x + 1) (9 * p0 + t) by unfold sb; rw [hlow _ (by have := div_lt_wordsFor hw0 htot; omega)], hsrc]
  have ed := encode_drop_at msg p0 hp0
  rw [← (show ((BitCodec.encode msg).drop (9 * p0))[t]'(by rw [List.length_drop, enc_len]; omega) =
    (BitCodec.encode (msg.drop p0))[t]'(by rw [enc_len]; exact ht) by simp only [ed]), List.getElem_drop]

theorem spqrParseNonEmpty_det (oNE : Nat) (hb : BlockAt p oNE (spqrParseNonEmpty oNE))
    (q0 fp hp hbase dst x : Nat) (v : BitVec 8) (rest : List (BitVec 8)) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra (v :: rest).length)) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode (v :: rest))) :
    ∃ g, DetB (spec := spec) w M p oNE 145 (ProloguePost w fp hp dst x m0 q0) g (fun _ c' => ParsedMid w fp hp x (v :: rest) m0 q0 c') 1137 := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob
  have hfit' := hfit; unfold spqrExtra at hfit'; have hlen_vr : (v :: rest).length = rest.length + 1 := rfl
  rw [hlen_vr] at hLx hxh hfit'
  let m1 := Function.update m0 (hp + 1) v.toNat
  have hlow1 : ∀ a, a < hp → m1 a = m0 a := fun a ha => Function.update_of_ne (by omega) ..
  have hV := verAndInit1_det (spec := spec) (M := M) oNE hb.left q0 fp hp dst x v rest m0 hw hfit hBlob.2.2.2
  obtain ⟨gL1, hL1⟩ := spqrVarLoop_det (spec := spec) (M := M) (oNE + 13) hb.right.left fp hp (x + 1) 9 rest m1 q0 1 hw le_rfl
    (fits_mono hfit' (by rw [show 9 + 9 * rest.length = 9 * (rest.length + 1) by omega]; omega)) (fits_mono hfit' (by omega))
    (sb_slice_of_blob (m := m1) hw0 hBlob hlow1 (p0 := 1) (by simp))
  let st1 := vIter 10 0 rest (0, 0, 1, 0); let ok_ep := st1.2.2.2 * (if st1.1 = 0 then 0 else 1)
  let S1 := 9 + 9 * st1.2.1; let p1 := 1 + st1.2.1; let sl2 := (v :: rest).drop p1; let m2 := Function.update m1 (hp + 3) st1.1
  have hlow2 : ∀ a, a < hp → m2 a = m0 a := fun a ha => by dsimp only [m2]; rw [Function.update_of_ne (by omega)]; exact hlow1 a ha
  have hBp := betweenPasses_det (spec := spec) (M := M) (oNE + 68) hb.right.right.left fp hp (x + 1) S1 sl2 m1 q0 st1 hw (fits_mono hfit' (by omega))
  have hst1_bnds : st1.1 < 2 ^ 64 ∧ st1.2.1 ≤ rest.length ∧ st1.2.2.1 + st1.2.2.2 ≤ 1 := by
    suffices ∀ k i (s : Nat × Nat × Nat × Nat), i + k = 10 → s.1 < 2 ^ 64 → s.2.1 ≤ rest.length → s.2.2.1 + s.2.2.2 ≤ 1 →
        let r := vIter k i rest s; r.1 < 2 ^ 64 ∧ r.2.1 ≤ rest.length ∧ r.2.2.1 + r.2.2.2 ≤ 1 from
      this 10 0 (0, 0, 1, 0) rfl (by norm_num) (Nat.zero_le _) (by decide)
    intro k; induction k with
    | zero => intro _ _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    | succ k ih => intro i ⟨o0, u0, a0, k0⟩ hik h1 h2 h3; have hb0 := vStep_bounds (i := i) (by omega) rest h1 h2 h3; exact ih (i + 1) _ (by omega) hb0.1 hb0.2.1 hb0.2.2
  have hp1_le : p1 ≤ (v :: rest).length := by rw [hlen_vr]; omega
  have hS1_eq : S1 = 9 * p1 := by show 9 + 9 * st1.2.1 = 9 * (1 + st1.2.1); omega
  have hsl2_len : p1 + sl2.length = rest.length + 1 := by show p1 + ((v :: rest).drop p1).length = _; rw [List.length_drop, hlen_vr]; omega
  obtain ⟨gL2, hL2⟩ := spqrVarLoop_det (spec := spec) (M := M) (oNE + 79) hb.right.right.right.left fp hp (x + 1) S1 sl2 m2 q0 ok_ep hw
    (by have := hst1_bnds.2.2; show st1.2.2.2 * (if st1.1 = 0 then 0 else 1) ≤ 1; split <;> omega)
    (fits_mono hfit' (by rw [hS1_eq, show 9 * p1 + 9 * sl2.length = 9 * (rest.length + 1) by omega]; omega)) (fits_mono hfit' (by omega))
    (by rw [hS1_eq]; exact sb_slice_of_blob (m := m2) hw0 hBlob hlow2 hp1_le)
  let st2 := vIter 10 0 sl2 (0, 0, ok_ep, 0); let S2 := S1 + 9 * st2.2.1
  have hC2 := checkPass2_det (spec := spec) (M := M) (oNE + 134) hb.right.right.right.right fp hp (x + 1) S2 m2 q0 st2 hw (fits_mono hfit' (by omega))
  have h123 := det_seq (det_seq hV hL1 fun _ _ _ hq => hq) hBp fun _ _ _ ⟨_, hI⟩ =>
    ⟨hI.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1,
     hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hAll := det_seq (det_seq h123 hL2 fun _ _ _ hq => hq.2) hC2 fun _ _ _ ⟨_, hI⟩ =>
    ⟨hI.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1,
     hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ ⟨_, hq', hm', hfp', hhp', hW', hM', hA', hB', hxS', hu3', hu4'⟩ => ?_) (by omega)⟩
  refine ⟨hq', hfp', hhp', hW', hM', hB', hA', hu4', fun a ha => by rw [hm', Function.update_of_ne (by omega)]; exact hlow2 a ha, ?_⟩
  have hAct1 := vIter_active 10 0 rfl (by omega) rest 0#64 0 (Nat.zero_le _)
  simp only [List.drop_zero, BitVec.toNat_ofNat, Nat.zero_mod] at hAct1
  change match msg_preamble (v :: rest) with | .ok pr => _ | .error _ => _
  simp only [msg_preamble, decode_varint]
  cases hdec1 : decodeVarintLoop 0 0#64 rest with
  | none =>
    rw [hdec1] at hAct1; have hok_ep0 : ok_ep = 0 := by simp [ok_ep, show st1.2.2.2 = 0 from hAct1]
    simp [Bind.bind, Except.bind, hu3', show st2 = (0, 0, 0, 0) by show vIter 10 0 sl2 (0, 0, ok_ep, 0) = _; rw [hok_ep0, vIter_inactive]]
  | some p_ep =>
    rcases p_ep with ⟨ep, rest1⟩; rw [hdec1] at hAct1; obtain ⟨c1, hc1_le, hc1_drop, hst1_eq⟩ := hAct1
    simp only [Nat.zero_add] at hc1_le hc1_drop hst1_eq; simp only [Bind.bind, Except.bind]
    by_cases hep0 : ep = 0#64
    · subst hep0; simp only [↓reduceIte]
      have hok_ep0 : ok_ep = 0 := by simp [ok_ep, show st1.1 = 0 by change (vIter 10 0 rest _).1 = 0; rw [hst1_eq]; rfl]
      simp [hu3', show st2 = (0, 0, 0, 0) by show vIter 10 0 sl2 (0, 0, ok_ep, 0) = _; rw [hok_ep0, vIter_inactive]]
    · simp only [hep0, ↓reduceIte]
      have hep_nz : ep.toNat ≠ 0 := fun hz => hep0 (BitVec.eq_of_toNat_eq hz)
      have hst1_1 : st1.1 = ep.toNat := by change (vIter 10 0 rest _).1 = _; rw [hst1_eq]
      have hst1_2 : st1.2.1 = c1 := by change (vIter 10 0 rest _).2.1 = _; rw [hst1_eq]
      have hok_ep1 : ok_ep = 1 := by simp [ok_ep, show st1.2.2.2 = 1 by change (vIter 10 0 rest _).2.2.2 = _; rw [hst1_eq], hst1_1, hep_nz]
      have hsl2_eq : sl2 = rest1 := by show (v :: rest).drop (1 + st1.2.1) = rest1; rw [hst1_2, Nat.add_comm 1 c1, List.drop_succ_cons, hc1_drop]
      have hAct2 := vIter_active 10 0 rfl (by omega) sl2 0#64 0 (Nat.zero_le _)
      simp only [List.drop_zero, BitVec.toNat_ofNat, Nat.zero_mod, hsl2_eq] at hAct2
      cases hdec2 : decodeVarintLoop 0 0#64 rest1 with
      | none =>
        rw [hdec2] at hAct2
        simp [hu3', show st2.2.2.2 = 0 by show (vIter 10 0 sl2 (0, 0, ok_ep, 0)).2.2.2 = 0; rw [hok_ep1, hsl2_eq]; exact hAct2]
      | some p_idx =>
        rcases p_idx with ⟨idx64, rest2⟩; rw [hdec2] at hAct2; obtain ⟨c2, hc2_le, hc2_drop, hst2_eq⟩ := hAct2
        simp only [Nat.zero_add] at hc2_le hc2_drop hst2_eq
        have hst2' : st2 = (idx64.toNat, c2, 0, 1) := by show vIter 10 0 sl2 (0, 0, ok_ep, 0) = _; rw [hok_ep1, hsl2_eq, hst2_eq]
        by_cases hidx_lt : idx64.toNat < 2 ^ 32
        · simp only [hidx_lt, ↓reduceIte]
          refine ⟨by rw [hu3', hst2']; dsimp only; simp only [hidx_lt, ↓reduceIte, Nat.mul_one], 1 + c1 + c2,
            by rw [hlen_vr]; have : rest1.length = rest.length - c1 := (by rw [← hc1_drop, List.length_drop]); omega,
            by rw [show 1 + c1 + c2 = (c1 + 1) + c2 by omega, ← List.drop_drop, List.drop_succ_cons, hc1_drop, hc2_drop],
            by rw [hxS']; show 9 + 9 * st1.2.1 + 9 * st2.2.1 = _; rw [hst1_2, hst2']; dsimp only; omega,
            by rw [hm', Function.update_of_ne (by omega)]; show Function.update m1 (hp + 3) st1.1 (hp + 1) = _; rw [Function.update_of_ne (by omega)]; exact Function.update_self ..,
            by rw [hm', Function.update_of_ne (by omega)]; show Function.update m1 (hp + 3) st1.1 (hp + 3) = _; rw [Function.update_self, hst1_1],
            by rw [hm', Function.update_self, hst2']; symm; change (BitVec.setWidth 32 idx64).toNat = _; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hidx_lt]⟩
        · simp only [hidx_lt, ↓reduceIte]; rw [hu3', hst2']; dsimp only; simp only [hidx_lt, ↓reduceIte, Nat.mul_zero]

private def SpqrPost {ℓ : Nat} {Pt : Type} (w : Nat) (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (msg : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + spqrExtra msg.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem
    (.opt (.prod (.base .u8) (.prod (.base .u64) (.prod (.base .u32) (.base (.bytes 32))))))
    ((atomicPureOps ℓ Pt).eval .spqrParsePreamble msg) (c'.data.mem (fp + dst))

set_option linter.unusedSimpArgs false in
private theorem spqrInvalidArm_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (herr : ∀ pr, msgPreamble msg ≠ .ok pr) (dst oE : Nat) (hb : BlockAt p oE (spqrInvalidArm dst))
    (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra msg.length))
    (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) :
    DetB (spec := spec) w M p oE 4 (ParsedMid w fp hp x msg m0 q0) (execs (spqrInvalidArm dst))
      (fun _ c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0 c') 4 := by
  have hw16 : 16 ≤ w := by omega
  exact det_straight_both (spqrInvalidArm dst) oE hb fun _ ⟨hq, hfp, hhp, _, _, _, _, _, hlow, _⟩ => by
    refine ⟨by exec_simp [spqrInvalidArm, hfp]; det_fits, ?_⟩
    have hev : AtomicPureOp.eval ℓ Pt .spqrParsePreamble msg = none := by
      simp only [AtomicPureOp.eval]; cases hm : msgPreamble msg with | ok pr => exact (herr pr hm).elim | error _ => rfl
    exec_simp [SpqrPost, spqrInvalidArm, hq, hfp, hhp, le_refl]
    exact ⟨by omega, fun a ha hne => by rw [ite_eq_right hne]; exact hlow a ha, by rw [hev]; rfl⟩

set_option linter.unusedSimpArgs false in
private theorem validHeadersA_det (oA : Nat) (hb : BlockAt p oA validHeadersA) (fp hp a S : Nat)
    (m_in : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + 15)) :
    DetB (spec := spec) w M p oA 22
      (fun c => c.queries = q0 ∧ c.data.mem = m_in ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs validHeadersA)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xW = w ∧
        c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u4 = hp + 6 ∧ c'.data.regs u1 = hp + 8 ∧ (∀ y, y < hp → c'.data.mem y = m_in y) ∧
        c'.data.mem hp = 8 ∧ c'.data.mem (hp + 1) = m_in (hp + 1) ∧ c'.data.mem (hp + 2) = 64 ∧ c'.data.mem (hp + 3) = m_in (hp + 3) ∧
        c'.data.mem (hp + 4) = 32 ∧ c'.data.mem (hp + 5) = m_in (hp + 5) ∧ c'.data.mem (hp + 6) = hp + 4 ∧
        c'.data.mem (hp + 7) = hp + 13 ∧ c'.data.mem (hp + 8) = hp + 2) 22 := by
  have hw16 : 16 ≤ w := by omega
  exact det_straight_both validHeadersA oA hb fun _ ⟨hq, hm, hfp, hhp, hW', hM', hB', hA', hS'⟩ => by
    refine ⟨by exec_simp [validHeadersA, hhp]; det_fits, ?_⟩
    exec_simp [validHeadersA, hq, hm, hfp, hhp, hW', hM', hB', hA', hS']
    and_intros <;> first
      | (intro y hy; repeat rw [ite_eq_right (by omega)])
      | (repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])

set_option linter.unusedSimpArgs false in
private theorem validHeadersB_det (oB : Nat) (hb : BlockAt p oB validHeadersB) (fp hp x S Lx : Nat)
    (mA : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + 15)) (hx : x < hp) (hmLx : mA x = Lx) (hfLx : Fits w Lx) (hSLx : S < Lx) :
    DetB (spec := spec) w M p oB 22
      (fun c => c.queries = q0 ∧ c.data.mem = mA ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xS = S ∧ c.data.regs u4 = hp + 6 ∧ c.data.regs u1 = hp + 8)
      (execs validHeadersB)
      (fun _ c' =>
        let mB := Function.update (Function.update (Function.update (Function.update mA (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10)
        SegSt w fp (hp + 13) (Lx - S) mB q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = S ∧ c'.data.regs xE = Lx - 1 ∧ c'.data.regs xF = hp + 12) 22 := by
  have hw16 : 16 ≤ w := by omega
  have hx_sub : x + 1 - 1 = x := by omega
  have e13 : hp + 12 + 1 = hp + 13 := by omega
  have e14 : hp + 12 + 1 + 1 = hp + 14 := by omega
  exact det_straight_both validHeadersB oB hb fun _ ⟨hq, hm, hfp, hhp, hW', hM', hB', hA', hS', hu4, hu1⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [validHeadersB, hm, hhp, hA', hS', hu4, hu1, hx_sub, e13, e14,
        show x ≠ hp + 12 by omega, show x ≠ hp + 11 by omega, show x ≠ hp + 10 by omega, show x ≠ hp + 9 by omega, hmLx]
      and_intros <;> first | exact fits_two_pow_le hw16 (by omega) | exact fits_mono hfit (by omega) | exact fits_mono hfLx (by omega)
    · exec_simp [SegSt, validHeadersB, hq, hm, hfp, hhp, hW', hM', hB', hA', hS', hu4, hu1, hx_sub, e13, e14,
        show x ≠ hp + 12 by omega, show x ≠ hp + 11 by omega, show x ≠ hp + 10 by omega, show x ≠ hp + 9 by omega, hmLx]
      exact ⟨fun z hz => by repeat rw [ite_eq_right (by omega)],
        by repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)], fun _ hi => by omega, by simp⟩

theorem msgPreamble_rem_le (msg : List (BitVec 8)) {pr : MsgPreamble} (hok : msgPreamble msg = .ok pr) : pr.remaining.length ≤ msg.length := by
  cases msg with
  | nil => simp only [msgPreamble, msg_preamble, Except.ok.injEq] at hok; subst hok; simp
  | cons v rest =>
    simp only [msgPreamble, msg_preamble, decode_varint] at hok
    cases h1 : decodeVarintLoop 0 0#64 rest with
    | none => rw [h1] at hok; simp [Bind.bind, Except.bind] at hok
    | some p1 =>
      rcases p1 with ⟨ep, r1⟩; rw [h1] at hok; have := decodeVarintLoop_suffix 0 0#64 rest (ep, r1) rfl h1
      simp only [Bind.bind, Except.bind] at hok; split at hok
      · cases hok
      · cases h2 : decodeVarintLoop 0 0#64 r1 with
        | none => rw [h2] at hok; cases hok
        | some p2 =>
          rcases p2 with ⟨idx64, r2⟩; rw [h2] at hok; have := decodeVarintLoop_suffix 0 0#64 r1 (idx64, r2) rfl h2
          dsimp only [Except.bind] at hok
          by_cases hlt : idx64.toNat < 2 ^ 32
          · simp only [hlt, ↓reduceIte, Except.ok.injEq] at hok; subst hok; simp; omega
          · simp only [hlt, ↓reduceIte] at hok; cases hok

private theorem spqrParsePreamble_eval_ok (ℓ : Nat) (Pt : Type) (msg : List (BitVec 8))
    {pr : MsgPreamble} (hok : msgPreamble msg = .ok pr) :
    (atomicPureOps ℓ Pt).eval .spqrParsePreamble msg =
      some (pr.version, (pr.epoch, (pr.index, pr.remaining))) := by
  have hrem_le := msgPreamble_rem_le msg hok
  simp only [atomicPureOps, AtomicPureOp.eval, hok, List.take_of_length_le hrem_le]

private theorem spqrValidTail_repr (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr)
    {hbase fp hp dst x S p0 : Nat} {m0 mA' mf : Nat → Nat} (hw : 64 ≤ w)
    (hdst : fp + dst + 2 ≤ hbase) (_hb0 : 0 < hbase) (hbh : hbase ≤ hp)
    (hfit' : Fits w (hp + (38 * msg.length + 1350))) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg))
    (hp0_drop : msg.drop p0 = pr.remaining) (hS_eq : S = 9 * p0)
    (hrem_len : p0 + pr.remaining.length = msg.length)
    (hsrc : ∀ i, i < S + 9 * pr.remaining.length → x + 1 + i / w < hp)
    (hlowA : ∀ y, y < hp → mA' y = m0 y)
    (hmA0 : mA' hp = 8) (hmA1 : mA' (hp + 1) = pr.version.toNat) (hmA2 : mA' (hp + 2) = 64)
    (hmA3 : mA' (hp + 3) = pr.epoch.toNat) (hmA4 : mA' (hp + 4) = 32) (hmA5 : mA' (hp + 5) = pr.index.toNat)
    (hmA6 : mA' (hp + 6) = hp + 4) (hmA7 : mA' (hp + 7) = hp + 13) (hmA8 : mA' (hp + 8) = hp + 2)
    (hlow1 : ∀ z, z < hp + 13 → mf z =
      Function.update (Function.update (Function.update (Function.update mA' (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10) z)
    (hhd1 : mf (hp + 13) = 9 * pr.remaining.length + 1)
    (hbits1 : ∀ i, i < 0 + 9 * pr.remaining.length → sb w mf (hp + 13 + 1) i =
      if i < 0 then false else sb w (Function.update (Function.update (Function.update (Function.update mA' (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10)) (x + 1) (S + (i - 0)))
    (hinv1 : mf (hp + 13 + 1 + (0 + 9 * pr.remaining.length) / w) < 2 ^ ((0 + 9 * pr.remaining.length) % w)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (hp + 13 + 1 + wordsFor w (9 * pr.remaining.length + 1))
      (Function.update mf (fp + dst) (hp + 12))
      (.opt (.prod (.base .u8) (.prod (.base .u64) (.prod (.base .u32) (.base (.bytes 32))))))
      ((atomicPureOps ℓ Pt).eval .spqrParsePreamble msg) (Function.update mf (fp + dst) (hp + 12) (fp + dst)) := by
  let rem := pr.remaining; let Lb := 9 * rem.length + 1
  have hrem_eq : rem.length = pr.remaining.length := rfl
  let mB := Function.update (Function.update (Function.update (Function.update mA' (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10)
  have hw0 : 0 < w := by omega
  have hWl1 : 1 ≤ wordsFor w Lb := by unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  have hLb_enc : (BitCodec.encode rem).length = Lb := enc_len rem
  have hlowB : ∀ y, y < hp → mB y = m0 y := fun y hy => by
    simp [mB, show y ≠ hp + 12 by omega, show y ≠ hp + 11 by omega, show y ≠ hp + 10 by omega, show y ≠ hp + 9 by omega, hlowA y hy]
  have hm_low : ∀ k, k < 13 → Function.update mf (fp + dst) (hp + 12) (hp + k) = mB (hp + k) :=
    fun k hk => by rw [Function.update_of_ne (by omega), hlow1 (hp + k) (by omega)]
  have heval := spqrParsePreamble_eval_ok ℓ Pt msg hok
  have hu8 : @sEnc (atomicSig ℓ Pt) _ .u8 pr.version = BitCodec.encode (BitVec.ofNat 8 pr.version.toNat) := by change BitCodec.encode pr.version = _; simp
  have hu64 : @sEnc (atomicSig ℓ Pt) _ .u64 pr.epoch = BitCodec.encode (BitVec.ofNat 64 pr.epoch.toNat) := by change BitCodec.encode pr.epoch = _; simp
  have hu32 : @sEnc (atomicSig ℓ Pt) _ .u32 pr.index = BitCodec.encode (BitVec.ofNat 32 pr.index.toNat) := by change BitCodec.encode pr.index = _; simp
  rw [heval, Function.update_self]; simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
  rw [show Function.update mf (fp + dst) (hp + 12) (hp + 12) = hp + 10 by rw [hm_low 12 (by omega)]; simp [mB]]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 10) = hp by rw [hm_low 10 (by omega)]; simp [mB]]
       exact wordBlob_repr hu8 (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) (by omega) hbh (by omega)
         (by rw [Function.update_of_ne (by omega), hlow1 hp (by omega)]; simp [hmA0]) (by rw [hm_low 1 (by omega)]; simp [mB, hmA1]),
    by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 11) = hp + 8 by rw [hm_low 11 (by omega)]; simp [mB]]
       refine ⟨by omega, by omega, by omega,
         by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 8) = hp + 2 by rw [hm_low 8 (by omega)]; simp [mB, hmA8]]
            exact wordBlob_repr hu64 (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) (by omega) (by omega) (by omega)
              (by rw [hm_low 2 (by omega)]; simp [mB, hmA2]) (by rw [hm_low 3 (by omega)]; simp [mB, hmA3]),
         by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 9) = hp + 6 by rw [hm_low 9 (by omega)]; simp [mB]]
            refine ⟨by omega, by omega, by omega,
              by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 6) = hp + 4 by rw [hm_low 6 (by omega)]; simp [mB, hmA6]]
                 exact wordBlob_repr hu32 (by norm_num) (by omega) (fits_of_le64 hw (by norm_num)) (by omega) (by omega) (by omega)
                   (by rw [hm_low 4 (by omega)]; simp [mB, hmA4]) (by rw [hm_low 5 (by omega)]; simp [mB, hmA5]),
              by rw [show Function.update mf (fp + dst) (hp + 12) (hp + 7) = hp + 13 by rw [hm_low 7 (by omega)]; simp [mB, hmA7]]
                 change 0 < _ ∧ Fits w (BitCodec.encode rem).length ∧ BlobAt w _ hbase _ _ (BitCodec.encode rem)
                 refine ⟨by omega, by rw [hLb_enc]; exact fits_mono hfit' (by omega), by rw [Function.update_of_ne (by omega), hhd1, hLb_enc], by omega, by rw [hLb_enc], ?_⟩
                 rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
                 have hsbm : sb w (Function.update mf (fp + dst) (hp + 12)) ((hp + 13) + 1) i = sb w mf ((hp + 13) + 1) i := by
                   unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < (hp + 13) + 1 by omega) (Nat.le_add_right _ _)))]
                 have hgd : (BitCodec.encode rem)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode rem).getD i false := by
                   simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
                 rw [hsbm, hgd]
                 by_cases hi9 : i < 9 * rem.length
                 · rw [hbits1 i (by omega), ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero,
                     show sb w mB (x + 1) (S + i) = sb w m0 (x + 1) (S + i) by unfold sb; rw [hlowB _ (hsrc (S + i) (by omega))],
                     sb_blob_fl hw0 hBlob (S + i) (by omega), hS_eq, ← gD_drop, ← fl_drop, hp0_drop, enc_gD_fl rem hi9]
                 · obtain rfl : i = 9 * rem.length := by omega
                   rw [enc_gD_last rem]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl⟩⟩⟩

private theorem spqrValidTail_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr) (dst oValid : Nat) (hb : BlockAt p oValid (spqrValidTail dst oValid))
    (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hfit : Fits w (hp + spqrExtra msg.length))
    (hdst : fp + dst + 2 ≤ hbase) (hb0 : 0 < hbase) (hbh : hbase ≤ hp) (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode msg)) :
    ∃ g, DetB (spec := spec) w M p oValid 92 (ParsedMid w fp hp x msg m0 q0) g
      (fun _ c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0 c')
      (44 + (pr.remaining.length * 38 + 1) + 10) := by
  have hw16 : 16 ≤ w := by omega
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob; have hz_src := Nat.zero_le (9 * msg.length / w)
  have hfit' := hfit; unfold spqrExtra at hfit'
  refine det_param _ (fun c => (c.data.mem, c.data.regs xS))
    (fun ⟨m_in, S⟩ c => ParsedMid w fp hp x msg m0 q0 c ∧ c.data.mem = m_in ∧ c.data.regs xS = S)
    _ (fun _ hc => ⟨hc, rfl, rfl⟩) fun ⟨m_in, S⟩ => ?_
  by_cases hV : ∃ c, ParsedMid w fp hp x msg m0 q0 c ∧ c.data.mem = m_in ∧ c.data.regs xS = S
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oValid 92 _ id (fun _ _ => False)).mono' (fun c hc => hV ⟨c, hc⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨c_wit, ⟨_, _, _, _, _, _, _, _, hlow_wit, hpm_wit⟩, rfl, rfl⟩ := hV
  rw [hok] at hpm_wit; obtain ⟨_, p0, hp0_le, hp0_drop, hS_eq, hm1_v, hm3_e, hm5_i⟩ := hpm_wit
  set m_in := c_wit.data.mem; set S := c_wit.data.regs xS; let rem := pr.remaining
  have hrem_len : p0 + rem.length = msg.length := by show p0 + pr.remaining.length = _; rw [← hp0_drop, List.length_drop]; omega
  let Lb := 9 * rem.length + 1; have hLx_in : m_in x = 9 * msg.length + 1 := by rw [hlow_wit x (by omega), hLx]
  have hHA := validHeadersA_det (spec := spec) (M := M) oValid hb.left.left fp hp (x + 1) S m_in q0 hw (fits_mono hfit' (by omega))
  refine det_param _ (fun c => (execs validHeadersA c).data.mem)
    (fun mA' c => (ParsedMid w fp hp x msg m0 q0 c ∧ c.data.mem = m_in ∧ c.data.regs xS = S) ∧ (execs validHeadersA c).data.mem = mA')
    _ (fun _ hc => ⟨hc, rfl⟩) fun mA' => ?_
  by_cases hmA_ok : mA' x = 9 * msg.length + 1 ∧ (∀ y, y < hp → mA' y = m0 y) ∧
      mA' hp = 8 ∧ mA' (hp + 1) = pr.version.toNat ∧ mA' (hp + 2) = 64 ∧ mA' (hp + 3) = pr.epoch.toNat ∧
      mA' (hp + 4) = 32 ∧ mA' (hp + 5) = pr.index.toNat ∧ mA' (hp + 6) = hp + 4 ∧ mA' (hp + 7) = hp + 13 ∧ mA' (hp + 8) = hp + 2
  swap
  · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oValid 92 _ id (fun _ _ => False)).mono
      (fun c ⟨hpc, ⟨hc, hm_eq, hS_c⟩, hmA_eq⟩ => ⟨hpc, hmA_ok ?_⟩) (fun _ _ _ ⟨_, _, h⟩ => h.elim) le_rfl⟩
    have hpostA := (hHA.facts hpc ⟨hc.1, hm_eq, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hS_c⟩).2.1
    rw [hmA_eq] at hpostA; obtain ⟨_, _, _, _, _, _, _, _, _, _, hlowA, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpostA
    exact ⟨by rw [hlowA x (by omega), hLx_in], fun y hy => by rw [hlowA y hy, hlow_wit y hy], h0, by rw [h1, hm1_v], h2, by rw [h3, hm3_e], h4, by rw [h5, hm5_i], h6, h7, h8⟩
  obtain ⟨hmAx, hlowA, hmA0, hmA1, hmA2, hmA3, hmA4, hmA5, hmA6, hmA7, hmA8⟩ := hmA_ok
  have hHB := validHeadersB_det (spec := spec) (M := M) (oValid + 22) hb.left.right fp hp x S (9 * msg.length + 1) mA' q0 hw
    (fits_mono hfit' (by omega)) (by omega) hmAx (fits_mono hfit' (by omega)) (by omega)
  rw [show (9 * msg.length + 1) - S = Lb by omega, show (9 * msg.length + 1) - 1 = S + 9 * rem.length by omega] at hHB
  let mB := Function.update (Function.update (Function.update (Function.update mA' (hp + 9) (hp + 6)) (hp + 10) hp) (hp + 11) (hp + 8)) (hp + 12) (hp + 10)
  have hlowB : ∀ y, y < hp → mB y = m0 y := fun y hy => by simp [mB, show y ≠ hp + 12 by omega, show y ≠ hp + 11 by omega, show y ≠ hp + 10 by omega, show y ≠ hp + 9 by omega, hlowA y hy]
  have hsrc : ∀ i, i < S + 9 * rem.length → x + 1 + i / w < hp := fun i hi => by have := Nat.div_le_div_right (c := w) (show i ≤ 9 * msg.length by omega); omega
  have hd_rem := Nat.div_le_self (9 * rem.length) w
  obtain ⟨gL, hLoop⟩ := seg_loop (spec := spec) (M := M) (oValid + 44) hb.right.left fp (hp + 13) Lb mB q0 (fun _ => false) 0 (x + 1) S rem.length (hp + 12) hw16
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [show S + 9 * rem.length = 9 * msg.length by omega]; omega))
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; omega)) (fun i hi => by have := hsrc i hi; omega)
  have hFin := whisperFinOpt_det (spec := spec) (M := M) (oValid + 44 + 38) dst hb.right.right fp (hp + 13) Lb (hp + 12) hw16
    (by omega) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by show (hp + 13) + (9 * rem.length) / w + 1 + 1 ≤ _; omega))
  have hHA' := hHA.mono'
    (Pre' := fun c => (ParsedMid w fp hp x msg m0 q0 c ∧ c.data.mem = m_in ∧ c.data.regs xS = S) ∧ (execs validHeadersA c).data.mem = mA')
    (Q' := fun _ c' => c'.queries = q0 ∧ c'.data.mem = mA' ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
      c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xA = x + 1 ∧
      c'.data.regs xS = S ∧ c'.data.regs u4 = hp + 6 ∧ c'.data.regs u1 = hp + 8)
    (fun _ ⟨⟨hc, hm_eq, hS_c⟩, _⟩ => ⟨hc.1, hm_eq, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hS_c⟩)
    (fun _ _ ⟨_, hmA_eq⟩ hpost => ⟨hpost.1, hmA_eq, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1⟩) le_rfl
  have hAll := det_seq (det_seq (det_seq hHA' hHB fun _ _ _ hq => hq) hLoop fun _ _ _ hq => hq.2) hFin
    fun _ _ _ ⟨_, ⟨_, hF', hH', hW', _, _, _, _, _, hhd, _, _⟩, hxF'⟩ => ⟨hF', hH', hW', hxF', hhd⟩
  refine ⟨_, hAll.mono' (fun _ h => h) (fun c _ _ ⟨⟨_, ⟨hq1, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hm2⟩ _ _ => ?_) le_rfl⟩
  have hWl := wordsFor_le_self (w := w) (L := Lb) hw0
  refine ⟨by rw [hq2, hq1], hF2, by rw [hH2]; omega, by rw [hH2]; show (hp + 13) + 1 + wordsFor w Lb ≤ hp + spqrExtra msg.length; unfold spqrExtra; omega,
    fun a ha hne => by rw [hm2, Function.update_of_ne hne, hlow1 a (by omega), hlowB a ha],
    by rw [hH2, hm2]; exact spqrValidTail_repr ℓ Pt msg pr hok hw hdst hb0 hbh hfit' hBlob hp0_drop hS_eq hrem_len hsrc hlowA hmA0 hmA1 hmA2 hmA3 hmA4 hmA5 hmA6 hmA7 hmA8 hlow1 hhd1 hbits1 hinv1⟩

private theorem spqrPreambleFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (msg : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (spqrPreambleFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 274
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + spqrExtra msg.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode msg)) g
      (fun c c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase (c.data.regs regFp) (c.data.regs regHp) dst msg c.data.mem c.queries c')
      (spqrExtra msg.length) := by
  have hw0 : 0 < w := by omega
  have h1 : BlockAt p oF (spqrPrologue w dst ++ ([RAMInstr.branch (.eq u2 u3) (oF + 163)] ++
      (spqrParseNonEmpty (oF + 17) ++ ([RAMInstr.jump (oF + 176)] ++ emptyPrep)))) := hblk.left
  have h2 : BlockAt p (oF + 176) ([RAMInstr.branch (.eq u3 u4) (oF + 176 + 6)] ++
      (spqrInvalidArm dst ++ ([RAMInstr.jump (oF + 176 + 98)] ++ spqrValidTail dst (oF + 176 + 6)))) :=
    blk_r 176 hblk (by simp [spqrPrologue, emptyPrep])
  have hBr1 : p[oF + 16]? = some (.branch (.eq u2 u3) (oF + 16 + 145 + 2)) := h1.right.left.singleton
  have hJmp1 : p[oF + 16 + 1 + 145]? = some (.jump (oF + 16 + (145 + 2 + 13))) := h1.right.right.right.left.singleton
  have hBr2 : p[oF + 176]? = some (.branch (.eq u3 u4) (oF + 176 + 4 + 2)) := h2.left.singleton
  have hJmp2 : p[oF + 176 + 1 + 4]? = some (.jump (oF + 176 + (4 + 2 + 92))) := h2.right.right.left.singleton
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + spqrExtra msg.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode msg))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + spqrExtra msg.length)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode msg)
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 274 _ id (fun _ _ => False)).mono'
      (fun _ hc => hValid ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩) (fun _ _ _ h => h.elim) le_rfl⟩
  obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ := hValid
  obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob; have hz_src := Nat.zero_le (9 * msg.length / w)
  have hPro := spqrPrologue_det (spec := spec) (M := M) dst oF h1.left q0 fp hp x (spqrExtra msg.length) m0 hw hfit (by omega) (by omega)
  have hPhase1 : ∃ g1, DetB (spec := spec) w M p oF 176
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      g1 (fun _ c' => ParsedMid w fp hp x msg m0 q0 c') 1155 := by
    cases msg with
    | nil =>
      have hm1 : m0 x = 1 := by simpa using hLx
      exact ⟨_, (det_seq hPro (det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 145) (lt := 13)
        (.eq u2 u3) (Pre := ProloguePost w fp hp dst x m0 q0) hBr1 hJmp1
        (emptyPrep_det (spec := spec) (M := M) (oF + 16 + 145 + 2) h1.right.right.right.right q0 fp hp dst x m0 hw hfit)
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2, hm1])
        (fun _ _ hc => by simpa [ProloguePost, goto] using hc)) fun _ _ _ hq => hq).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) (by omega)⟩
    | cons v rest =>
      have hm_ne1 : m0 x ≠ 1 := by simp at hLx; omega
      obtain ⟨_, hNE⟩ := spqrParseNonEmpty_det (spec := spec) (M := M) (oF + 17) h1.right.right.left q0 fp hp hbase dst x v rest m0 hw hfit hBlob
      exact ⟨_, (det_seq hPro ((det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 145) (lt := 13)
        (.eq u2 u3) (Pre := ProloguePost w fp hp dst x m0 q0) hBr1 hJmp1 hNE
        (fun _ _ hc => by simp only [condHolds, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2, decide_eq_false_iff_not]; exact hm_ne1)
        (fun _ _ hc => by simpa [ProloguePost, goto] using hc)).mono' (Q' := fun _ c' => ParsedMid w fp hp x (v :: rest) m0 q0 c')
        (fun _ h => h) (fun _ _ _ hq => hq) le_rfl) fun _ _ _ hq => hq).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) (by omega)⟩
  obtain ⟨g1, hg1⟩ := hPhase1
  cases hpm : msgPreamble msg with
  | ok pr =>
    have hrem_le := msgPreamble_rem_le msg hpm
    obtain ⟨_, hgV⟩ := spqrValidTail_det (spec := spec) (M := M) ℓ Pt msg pr hpm dst (oF + 176 + 6) h2.right.right.right hbase q0 fp hp x m0 hw hfit (by omega) hb0 hbh hBlob
    have hIte2 := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oF + 176) (le := 4) (lt := 92)
      (.eq u3 u4) (Pre := ParsedMid w fp hp x msg m0 q0) hBr2 hJmp2 hgV
      (fun _ _ hc => by have hpm' := hc.2.2.2.2.2.2.2.2.2; rw [hpm] at hpm'; simp [condHolds, hpm'.1, hc.2.2.2.2.2.2.2.1])
      (fun _ _ hc => by simpa [ParsedMid, goto] using hc)
    exact ⟨_, (det_seq hg1 hIte2 fun _ _ _ hq => hq).mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
      (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2) (by unfold spqrExtra; omega)⟩
  | error e =>
    have herr : ∀ pr, msgPreamble msg ≠ .ok pr := by rw [hpm]; intro _ h; cases h
    have hIte2 := (det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oF + 176) (le := 4) (lt := 92)
      (.eq u3 u4) (Pre := ParsedMid w fp hp x msg m0 q0) hBr2 hJmp2
      (spqrInvalidArm_det (spec := spec) (M := M) ℓ Pt msg herr dst (oF + 176 + 1) h2.right.left hbase q0 fp hp x m0 hw hfit (by omega) hbh)
      (fun _ _ hc => by have hpm' := hc.2.2.2.2.2.2.2.2.2; rw [hpm] at hpm'; simp [condHolds, hpm', hc.2.2.2.2.2.2.2.1])
      (fun _ _ hc => by simpa [ParsedMid, goto] using hc)).mono'
      (Q' := fun _ c' => SpqrPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst msg m0 q0 c')
      (fun _ h => h) (fun _ _ _ hq => hq) le_rfl
    exact ⟨_, (det_seq hg1 hIte2 fun _ _ _ hq => hq).mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
      (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2) (by unfold spqrExtra; omega)⟩

end Det

/-! ## 4. Zero wide bits (`wideSum N = 0`), `GenOK`, and `InlineTbl` -/

section Table

set_option linter.unusedSimpArgs false in
private theorem sp_spqrPreambleFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : oF + 274 ≤ N) :
    SmallP N (spqrPreambleFin w dst oF) := by smallp_auto

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeSpqrPreamble (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrPreambleFin w dst oF)

private theorem gen_spqrPreamble [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrParsePreamble))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrPreamble w ga la) (la + 274) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrParsePreamble a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqrPreamble, codeUn, List.length_append, hlA, spqrPreambleFin_length],
    fun ρ => tA ρ + spqrExtra (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrPreamble, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrParsePreamble a) a
    offs dst room oP la 274 tA (fun ρ => spqrExtra (a.eval ρ).length) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := spqrPreambleFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def spqrParsePreambleOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .spqrParsePreamble where
  code := codeSpqrPreamble w; len := (· + 274); req := opReq; x msg := spqrExtra msg.length

@[expose] def atomicSpqrPreambleTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrParsePreamble => some (spqrParsePreambleOp ℓ Pt w)
  | _ => none

private theorem atomicSpqrPreambleTbl_supp (w : Nat) :
    ∀ o io, atomicSpqrPreambleTbl ℓ Pt w o = some io → ∃ h : o = .spqrParsePreamble, h ▸ io = spqrParsePreambleOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicSpqrPreambleTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrPreambleTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrPreambleTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_spqrPreamble ℓ Pt hw a ga la ra Xa hA

theorem atomicSpqrPreambleTbl_covers_spqrParsePreamble (w : Nat) :
    (atomicSpqrPreambleTbl ℓ Pt w).Covers AtomicPureOp.spqrParsePreamble := by simp [InlineTbl.Covers, atomicSpqrPreambleTbl]

theorem atomicSpqrPreambleTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v ≤ s .spqrParsePreamble v) :
    TblBnd (atomicSpqrPreambleTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 274 N (fun _ => 0) :=
  singleTbl_bnd (atomicSpqrPreambleTbl_supp ℓ Pt w)
    (fun v => by
      have := hs v; have hio : (v.length + 31) / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v := by
        unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; omega
      show spqrExtra v.length ≤ 1377 * 4 + 1377 * s .spqrParsePreamble v; unfold spqrExtra; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by
      rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨spqrPreambleFin_length .., (wideSum_of_smallP hN (sp_spqrPreambleFin hN hwN (by omega) ho)).le⟩) le_rfl)

theorem atomicSpqrPreambleTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrParsePreamble v ≤ s .spqrParsePreamble v) :
    TblBnd (atomicSpqrPreambleTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 274 N (fun _ => 88) :=
  (atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _)

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
