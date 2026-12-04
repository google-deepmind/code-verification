/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `spqrStateSplit` output materializer (`Templates/SpqrStateSplitOut`, lane L1c)

Untrusted. Standalone relocatable Word-RAM output materializer `spqrSplitOut rHpBase w dst oOut`
(`2571` instructions, `0` wide bits / `SmallP N` at `64 ≤ N, w ≤ N`) for
`AtomicPureOp.spqrStateSplit` (`B 32 → .opt spqrStatePartsT`), consuming `FlatSpqrSlots` at
`64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty AtomicSort atomicSig B U32 U64 BV256 spqrParamsT spqrVnT
  spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT spqrStatePartsT spqrParamsToV spqrVnToV
  spqrDirToV spqrChainToV e2eReadU32BE splitSpqrPrev)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB
  ChainEpochPB ChainPB)
open _root_.CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey
  encodeUint32Field encodeUint64Field encodeBoolField encodeBytesUncond encodeBytesField
  encodeRepeatedBytes encodeMessage)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries AgreeOn Repr_mono Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  rdVal_testBit mask_shr memW memW_other sb_memW_lt sb_memW_field memW_inv wr_fits
  unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode wrCode_length stepCode bodyCode copyLoop copyLoop_length CopyInv
  copyLoop_det Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append fl_length
  fl_take fl_drop encode_eq_fl enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl gD_take gD_drop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ vbyte_lt
  frame_lt frame_testBit_zero frame_testBit_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_true_det ite_false_det fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (det_seq_ex ite_else_blk
  ite_then_blk ite_true_ex ite_false_ex)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (VSpec)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (leb leb_facts leb_len_u32
  leb_len_u64 leb_len_mod64 encU32Field encU64Field encBytesUncond encBytesField encSubMsg)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (encodeVarint_eq_leb)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (wrK_det lebLen leb_lt128
  leb_ge128 lebLen_pos lebLen_step lebLenCode lebLen_det sp_wrCode sp_rdCode sp_lebLen sp_ite)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (Repr_mono_hb TailListInv
  tailListInv_tail_lt tailListInv_init tailListInv_transfer tailListInv_snoc tailListInv_finish
  encode_bytesToKey32_eq_deframe)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatParams FlatVn
  FlatDir FlatLink FlatChain v1MaxBytesTag v1EncTag v1DecTag FlatV1 FlatPqState readDirAt
  readLinkAt slotsToFlat rSpqrOk SliceChain FlatSpqrSlots)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs blkSplit detLiftEx
  detLoopDone detLoopStep detMonoEx detParamEx detParamWit detSeqEx detStraightLen detVacEx detWhileEx
  execs_avoidRegs execs_noStore execs_regOnly loopParts RegOnlyAvoid reg_upd_apply repr_congr_ptr
  repr_congr_val repr_of_mem_eq repr_upd_outside upd_at_ne upd_ne_eq upd_self_eq)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteFalse iteTrue iteTrueNil)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len (sliceRef_bytes_length
  sliceRef_bytes_take blk_split seq_ex lift_ex det_param_ex scr_ne det_straight_len sb_slice_eq
  bytes_repr repr_some_mk outInv_goto bitRegs_goto bitRegs_of_eq outInv_regOnly bitRegs_avoid
  outInv_of_upd outInv_of_scr_keep outInv_of_keep outInv_of_scr_hp ldScr_det stScr_det ldSlotHi_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (v1HeapEnd v1HeapEnd_bounds)

/-! ## 1. Step/heap bound & pure `toParts` / wire / bit-packing characterizations -/

/-- Step and heap-growth upper bound for `spqrSplitOut` on `rSpqrOk = 1`. -/
@[expose] def spqrOutBound (st : FlatPqState) : Nat :=
  17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
  (st.v1.encPts.map SliceRef.len).sum +
  (st.v1.encPolys.map SliceRef.len).sum +
  (st.v1.decPts.map SliceRef.len).sum +
  14000000

section PureSplit

theorem splitSpqrPrev_eq (fuel : Nat) (pbs : Bytes) :
    let m := min fuel (pbs.length / 36)
    splitSpqrPrev fuel pbs =
      (List.ofFn (fun i : Fin m =>
        (e2eReadU32BE ((pbs.drop (36 * i.val)).take 4),
         bytesToKey32 ((pbs.drop (36 * i.val + 4)).take 32))),
       (pbs.drop (36 * m)).take 35) := by
  induction fuel generalizing pbs with
  | zero =>
    simp [splitSpqrPrev]
  | succ fuel ih =>
    by_cases hlt : pbs.length < 36
    · have hdiv : pbs.length / 36 = 0 := Nat.div_eq_of_lt hlt
      simp only [splitSpqrPrev, hlt, ↓reduceIte, hdiv, Nat.min_zero, Nat.mul_zero, List.drop_zero,
        List.ofFn_zero, Prod.mk.injEq, true_and]
      exact (List.take_of_length_le (by omega)).symm
    · have hge : 36 ≤ pbs.length := by omega
      have hlen_drop : (pbs.drop 36).length = pbs.length - 36 := List.length_drop
      have hdiv : pbs.length / 36 = 1 + (pbs.drop 36).length / 36 := by
        rw [hlen_drop]
        conv_lhs => rw [show pbs.length = (pbs.length - 36) + 36 by omega]
        rw [Nat.add_div_right _ (by decide), Nat.add_comm]
      have hmin : min (fuel + 1) (pbs.length / 36) = 1 + min fuel ((pbs.drop 36).length / 36) := by
        rw [hdiv, Nat.add_comm fuel 1, Nat.add_min_add_left]
      set m' := min fuel ((pbs.drop 36).length / 36)
      have ih' := ih (pbs.drop 36)
      dsimp only at ih'
      simp only [splitSpqrPrev, hlt, ↓reduceIte]
      rw [ih']
      dsimp only
      ext1
      · refine List.ext_getElem (by simp [hmin]; omega) fun k hk1 hk2 => ?_
        rcases k with _ | k'
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_ofFn, List.drop_drop]
          congr 2 <;> congr 2 <;> omega
      · simp only [hmin, List.drop_drop]
        congr 2
        omega

theorem slice_sub_eq {s : SliceRef} {bs : Bytes} (_hs : s.Valid bs.length)
    {off k : Nat} (hk : off + k ≤ s.len) :
    ((s.bytes bs).drop off).take k = (bs.drop (s.pos + off)).take k := by
  unfold SliceRef.bytes
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem slice_tail35_eq {s : SliceRef} {bs : Bytes} (_hs : s.Valid bs.length)
    {off : Nat} (_hoff : off ≤ s.len) :
    ((s.bytes bs).drop off).take 35 = (bs.drop (s.pos + off)).take (min (s.len - off) 35) := by
  unfold SliceRef.bytes
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_comm]

/-- Big-endian 32-bit word extracted from 4 framed bytes in `g < 2 ^ 36`. -/
@[expose] def packBE32 (g : Nat) : Nat :=
  let b0 := (g >>> 1) &&& 255
  let b1 := (g >>> 10) &&& 255
  let b2 := (g >>> 19) &&& 255
  let b3 := g >>> 28
  (((b0 <<< 24) ||| (b1 <<< 16)) ||| (b2 <<< 8)) ||| b3

/-- Little-endian 32-bit word extracted from 4 framed bytes in `g < 2 ^ 36`. -/
@[expose] def packLE32 (g : Nat) : Nat :=
  let b0 := (g >>> 1) &&& 255
  let b1 := (g >>> 10) &&& 255
  let b2 := (g >>> 19) &&& 255
  let b3 := g >>> 28
  ((b0 ||| (b1 <<< 8)) ||| (b2 <<< 16)) ||| (b3 <<< 24)

theorem packBE32_lt {g : Nat} (hg : g < 2 ^ 36) : packBE32 g < 2 ^ 32 := by
  unfold packBE32
  have hb0 : ((g >>> 1) &&& 255) <<< 24 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    have : (g >>> 1) &&& 255 ≤ 255 := Nat.and_le_right
    omega
  have hb1 : ((g >>> 10) &&& 255) <<< 16 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    have : (g >>> 10) &&& 255 ≤ 255 := Nat.and_le_right
    omega
  have hb2 : ((g >>> 19) &&& 255) <<< 8 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    have : (g >>> 19) &&& 255 ≤ 255 := Nat.and_le_right
    omega
  have hb3 : g >>> 28 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow hb0 hb1) hb2) hb3

theorem packLE32_lt {g : Nat} (hg : g < 2 ^ 36) : packLE32 g < 2 ^ 32 := by
  unfold packLE32
  have hb0 : (g >>> 1) &&& 255 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb1 : ((g >>> 10) &&& 255) <<< 8 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; have : (g >>> 10) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb2 : ((g >>> 19) &&& 255) <<< 16 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; have : (g >>> 19) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb3 : (g >>> 28) <<< 24 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow hb0 hb1) hb2) hb3

private theorem fl4_byte_bit (b0 b1 b2 b3 : BitVec 8) (q r : Nat) (hq : q < 4) (hr : r < 8) :
    (fl [b0, b1, b2, b3])[9 * q + 1 + r]'(by rw [fl_length]; simp; omega) =
      ([b0, b1, b2, b3][q]'(by simp; omega)).toNat.testBit r := by
  have hb_enc : ∀ (b : BitVec 8) j (hj : j < 8), (BitCodec.encode b)[j]'(by rw [enc8_length]; exact hj) = b.toNat.testBit j := fun b j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitCodec.encode, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  have hlen : ∀ b : BitVec 8, (true :: BitCodec.encode b).length = 9 := fun b => by rw [List.length_cons, enc8_length]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [fl_cons, Nat.mul_zero, Nat.zero_add]; rw [List.getElem_append_left (by rw [hlen]; omega)]
    simpa only [show 1 + r = r + 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] using hb_enc b0 r hr
  · simp only [fl_cons]; rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    rw [List.getElem_append_left (by rw [hlen]; omega)]
    simpa only [show 9 * 1 + 1 + r - 9 = r + 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] using hb_enc b1 r hr
  · simp only [fl_cons]; rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    rw [List.getElem_append_left (by rw [hlen]; omega)]
    simpa only [show 9 * 2 + 1 + r - 9 - 9 = r + 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] using hb_enc b2 r hr
  · simp only [fl_cons, fl_nil, List.append_nil]
    rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
    simpa only [show 9 * 3 + 1 + r - 9 - 9 - 9 = r + 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] using hb_enc b3 r hr

theorem extract4_bytes {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36), g.testBit t =
      (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; omega)) :
    (g >>> 1) &&& 255 = b0.toNat ∧
    (g >>> 10) &&& 255 = b1.toNat ∧
    (g >>> 19) &&& 255 = b2.toNat ∧
    g >>> 28 = b3.toNat := by
  have hex : ∀ q (hq : q < 4), (g >>> (9 * q + 1)) &&& 255 =
      ([b0, b1, b2, b3][q]'(by simp; omega)).toNat := by
    intro q hq
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : Nat) = 2 ^ 8 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 8
    · simp only [hi, decide_true, Bool.and_true]
      rw [hbits (9 * q + 1 + i) (by omega), fl4_byte_bit b0 b1 b2 b3 q i hq hi]
    · simp only [hi, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ([b0, b1, b2, b3][q]).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have h3_lt : g >>> 28 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3_mask : (g >>> 28) &&& 255 = g >>> 28 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, and_two_pow_sub_one]
    exact Nat.mod_eq_of_lt h3_lt
  exact ⟨hex 0 (by decide), hex 1 (by decide), hex 2 (by decide),
    h3_mask.symm.trans (hex 3 (by decide))⟩

theorem packBE32_eq_e2eReadU32BE {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36), g.testBit t =
      (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; omega)) :
    BitVec.ofNat 32 (packBE32 g) = e2eReadU32BE [b0, b1, b2, b3] := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extract4_bytes hg hbits
  have hlt := packBE32_lt hg
  apply BitVec.eq_of_toNat_eq
  unfold packBE32 e2eReadU32BE
  dsimp only
  rw [hb0, hb1, hb2, hb3, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold packBE32 at hlt; rw [hb0, hb1, hb2, hb3] at hlt; exact hlt)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have m0 : b0.toNat % 4294967296 = b0.toNat := Nat.mod_eq_of_lt (lt_trans b0.isLt (by decide))
  have m1 : b1.toNat % 4294967296 = b1.toNat := Nat.mod_eq_of_lt (lt_trans b1.isLt (by decide))
  have m2 : b2.toNat % 4294967296 = b2.toNat := Nat.mod_eq_of_lt (lt_trans b2.isLt (by decide))
  have m3 : b3.toNat % 4294967296 = b3.toNat := Nat.mod_eq_of_lt (lt_trans b3.isLt (by decide))
  have s0 : (b0.toNat * 2 ^ 24) % 4294967296 = b0.toNat * 2 ^ 24 :=
    Nat.mod_eq_of_lt (by have := b0.isLt; omega)
  have s1 : (b1.toNat * 2 ^ 16) % 4294967296 = b1.toNat * 2 ^ 16 :=
    Nat.mod_eq_of_lt (by have := b1.isLt; omega)
  have s2 : (b2.toNat * 2 ^ 8) % 4294967296 = b2.toNat * 2 ^ 8 :=
    Nat.mod_eq_of_lt (by have := b2.isLt; omega)
  rw [m0, m1, m2, m3, s0, s1, s2]

theorem packLE32_testBit {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36), g.testBit t =
      (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; omega))
    (t : Nat) (ht : t < 32) :
    (packLE32 g).testBit t = dB [b0, b1, b2, b3] t := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extract4_bytes hg hbits
  unfold packLE32 dB
  dsimp only
  rw [hb0, hb1, hb2, hb3]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.getLsbD]
  rcases (show t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ (16 ≤ t ∧ t < 24) ∨ (24 ≤ t ∧ t < 32) by omega) with
    h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · have : t / 8 = 0 := by omega
    simp [this, show ¬(t ≥ 8) by omega, show ¬(t ≥ 16) by omega, show ¬(t ≥ 24) by omega,
      Nat.mod_eq_of_lt h0]
  · have hq : t / 8 = 1 := by omega
    have hr : t - 8 = t % 8 := by omega
    have f0 : b0.toNat.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) h1a))
    simp [hq, hr, f0, h1a, show ¬(t ≥ 16) by omega, show ¬(t ≥ 24) by omega]
  · have hq : t / 8 = 2 := by omega
    have hr : t - 16 = t % 8 := by omega
    have f0 : b0.toNat.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have f1 : b1.toNat.testBit (t - 8) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hq, hr, f0, f1, show t ≥ 8 by omega, h2a, show ¬(t ≥ 24) by omega]
  · have hq : t / 8 = 3 := by omega
    have hr : t - 24 = t % 8 := by omega
    have f0 : b0.toNat.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have f1 : b1.toNat.testBit (t - 8) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have f2 : b2.toNat.testBit (t - 16) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b2.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hq, hr, f0, f1, f2, show t ≥ 8 by omega, show t ≥ 16 by omega, h3a]

end PureSplit

local macro:65 a:term:65 " +++ " b:term:66 : term => `(($a : List (RAMInstr numRegs)) ++ ($b : List (RAMInstr numRegs)))

/-! ## 2. Scratch-slot map, relocatable code blocks, `@[simp]` lengths, and `sp_spqrSplitOut` -/

section Code

abbrev sRem    : Nat := 0
abbrev sCur    : Nat := 1
abbrev sPtsFwd : Nat := 2
abbrev sPolFwd : Nat := 3
abbrev sDecFwd : Nat := 4
abbrev sPtsSum : Nat := 5
abbrev sPolSum : Nat := 6
abbrev sDecSum : Nat := 7
abbrev sAuthL  : Nat := 8
abbrev sUcL    : Nat := 9
abbrev sEncL   : Nat := 10
abbrev sDecL   : Nat := 11
abbrev sChkL   : Nat := 12
abbrev sTmp0   : Nat := 13
abbrev sTmp1   : Nat := 14
abbrev sTmp2   : Nat := 15
abbrev sTmp3   : Nat := 16
abbrev sTmp4   : Nat := 17
abbrev sDirPtr : Nat := 18
abbrev sDirCtr : Nat := 19
abbrev sDirNxt : Nat := 20
abbrev sEntHdr : Nat := 21
abbrev sEntTl  : Nat := 22
abbrev sEntCnt : Nat := 23
abbrev sEntRem : Nat := 24
abbrev sCurPos : Nat := 25
abbrev sLnkHdr : Nat := 26
abbrev sLnkTl  : Nat := 27
abbrev sLnkIdx : Nat := 28
abbrev sSide   : Nat := 29
abbrev sSndOpt : Nat := 30
abbrev sRes    : Nat := 31

@[expose] def v1CapBytes : Nat := 64000

@[expose] def ldScr (s : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 s, .bin .add u5 xF u5, .load d u5]

@[expose] def stScr (s : Nat) (src : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 s, .bin .add u5 xF u5, .store u5 src]

@[expose] def ldSlotHi (k : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 (128 - k), .bin .sub u5 xF u5, .load d u5]

@[expose] def ldSlotLo (k : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 64, .bin .sub u5 xF u5, .const u4 (64 - k), .bin .sub u5 u5 u4, .load d u5]

@[expose] def spqrOutNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0, .const u2 dst, .bin .add u2 regFp u2, .store u2 u1]

@[expose] def initSomeCode : List (RAMInstr numRegs) :=
  [.const u4 64, .bin .add xF xF u4, .bin .add xF xF u4] +++
  stScr sRes regHp +++
  [.const u1 1, .bin .add u2 regHp u1, .store regHp u2,
   .const u1 2, .bin .add u2 regHp u1, .const u1 3, .bin .add u3 regHp u1, .store u2 u3,
   .const u1 5, .bin .add regHp regHp u1]

@[expose] def mask64XACode : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 63, .bin .shiftLeft u5 u4 u3,
   .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .and xA xA u3]

@[expose] def addMod64Code (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 63, .bin .shiftLeft u5 u4 u3,
   .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .sub u2 u3 xA] +++
    iteCode (.lt u2 xS)
      [.bin .add xA xA xS]
      [.bin .sub u5 xS u2, .const u4 1, .bin .sub xA u5 u4]
      (o + 6)

/-! ### Stage 1a: `revAll3Code` -/

@[expose] def revSlowInner (oI : Nat) : List (RAMInstr numRegs) :=
  [.branch (.eq xS u4) (oI + 4),
   .bin .add xP xP u5,
   .bin .shiftRight xS xS xE,
   .jump oI]

@[expose] def revSlowCode (oS : Nat) : List (RAMInstr numRegs) :=
  [.const u1 63, .bin .shiftLeft u3 u5 u1, .bin .sub u1 u3 u5, .bin .add u1 u3 u1,
   .bin .and xS u2 u1, .const xE 7, .bin .shiftRight xS xS xE] +++
  revSlowInner (oS + 7)

@[expose] def revNodeBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.load u1 xA,
   .bin .add u3 xA u5, .load u2 u3,
   .bin .add u3 xA xW, .load xA u3,
   .store regHp u1,
   .bin .add u3 regHp u5, .store u3 u2,
   .bin .add u3 regHp xW, .store u3 xD,
   .copy xD regHp, .bin .add regHp regHp xMask,
   .bin .add xP xP u2, .bin .add xP xP xW,
   .branch (.lt u2 xB) (oB + 26)] +++
  revSlowCode (oB + 15)

@[expose] def revAndSumLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xA u4) (oL + 28) :: (revNodeBody (oL + 1) +++ [.jump oL])

@[expose] def rev3Body (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++
  [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
   .const u4 0, .const u5 1, .const xW 2, .const xMask 3,
   .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0] +++
  revAndSumLoop (oB + 15) +++
  ldScr sCur u2 +++
  [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
   .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP,
   .const u4 1, .bin .add u2 u2 u4] +++
  stScr sCur u2 +++ [.const u4 3]

@[expose] def rev3Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 62) :: (rev3Body (oL + 1) +++ [.jump oL])

@[expose] def revAll3Code (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 97 u1 +++ stScr sTmp0 u1 +++
  ldSlotHi 98 u1 +++ stScr sTmp1 u1 +++
  ldSlotHi 102 u1 +++ stScr sTmp2 u1 +++
  [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3] +++
  rev3Loop (o + 23)

/-! ### Stage 1b: Submessage byte-length computation -/

@[expose] def u64FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++
    iteCode (.eq xA u1)
      (lebLenCode (o + 2) +++ [.const u4 1, .bin .add u3 u3 u4])
      [.const u3 0]
      (o + 1)

@[expose] def bytesFldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++
    iteCode (.eq xA u1)
      ([.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 9) +++
        [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS])
      [.const u3 0]
      (o + 1)

@[expose] def add5BytesLenBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++
  [.bin .add u3 u2 u2, .const u4 42, .bin .sub u3 u4 u3, .bin .sub u5 xF u3, .load xA u5] +++
  bytesFldLenCode (oB + 8) +++
  ldScr sCur u2 +++ [.const u4 2] +++
  iteCode (.lt u2 u4)
    (ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1)
    (ldScr sAuthL u1 +++ [.bin .add u1 u1 u3] +++ stScr sAuthL u1)
    (oB + 36) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++
  [.const u4 5]

@[expose] def add5BytesLenLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 63) :: (add5BytesLenBody (oL + 1) +++ [.jump oL])

@[expose] def calcAuthAndUcLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ stScr sAuthL u1 +++
  ldSlotHi 83 xA +++ u64FldLenCode (o + 7) +++ stScr sUcL u3 +++
  [.const u2 0] +++ stScr sCur u2 +++ [.const u4 5] +++
  add5BytesLenLoop (o + 31) +++
  ldSlotHi 84 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sAuthL xA +++ [.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 109) +++
      [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] +++
      ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1)
    []
    (o + 98)

@[expose] def calcEncDecLenCode (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 96 xA +++ u64FldLenCode (o + 3) +++
  ldScr sPtsSum u1 +++ [.bin .add u3 u3 u1] +++
  ldScr sPolSum u1 +++ [.bin .add u3 u3 u1] +++ stScr sEncL u3 +++
  ldSlotHi 100 xA +++ u64FldLenCode (o + 33) +++ stScr sDecL u3 +++
  ldSlotHi 101 xA +++ u64FldLenCode (o + 55) +++
  ldScr sDecL u1 +++ [.bin .add u3 u1 u3] +++
  ldScr sDecSum u1 +++ [.bin .add u3 u3 u1] +++
  ldSlotHi 103 u1 +++ [.bin .add u1 u1 u1, .bin .add u3 u3 u1] +++ stScr sDecL u3

@[expose] def calcChkBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++
  [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
   .const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sCur u2 +++
     [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5] +++
     mask64XACode +++ [.copy xE xA] +++ lebLenCode (oB + 23) +++
     [.const u4 1, .bin .add xA u3 u4, .copy xS xE] +++ addMod64Code (oB + 36) +++
     [.copy xS xA] +++ ldScr sChkL xA +++ addMod64Code (oB + 52) +++ stScr sChkL xA)
    []
    (oB + 8) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++
  [.const u4 3]

@[expose] def calcChkLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 79) :: (calcChkBody (oL + 1) +++ [.jump oL])

@[expose] def calcChkLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ stScr sChkL u1 +++
  ldSlotHi 82 u1 +++ stScr sTmp0 u1 +++
  ldSlotHi 95 u1 +++ stScr sTmp1 u1 +++
  ldSlotHi 99 u1 +++ stScr sTmp2 u1 +++
  [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3] +++
  calcChkLoop (o + 27)

/-! ### Stage 1c: Clamped `64000`-byte `V1OutSt` emitter -/

@[expose] def openV1OutCode (w : Nat) : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++
  [.const u4 1, .bin .add u2 u2 u4, .store u2 regHp,
   .bin .add u3 regHp u4, .store regHp u3,
   .bin .add xD u3 u4, .const xP 0, .store xD xP,
   .const xW w,
   .bin .sub xMask xW u4, .bin .shiftLeft u2 u4 xMask,
   .bin .sub xMask u2 u4, .bin .add xMask u2 xMask,
   .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4,
   .const u1 64, .const u5 25, .bin .mul u1 u1 u5,
   .const u5 40, .bin .mul u1 u1 u5, .store xF u1]

@[expose] def closeBytesBlobCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u2 xD u4, .bin .add u3 xP u4, .store u2 u3,
   .bin .div u3 xP xW, .bin .add regHp xD u3, .bin .add regHp regHp u4]

@[expose] def emitCByteWriteArm : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u1 u1 u4, .store xF u1,
   .bin .add u3 xE xE, .bin .add u3 u3 u4] +++ wrCode +++ [.const u5 9, .bin .add xP xP u5]

@[expose] def emitCByteReg (o : Nat) : List (RAMInstr numRegs) :=
  [.load u1 xF, .const u4 0] +++ iteCode (.eq u1 u4) emitCByteWriteArm [] (o + 2)

@[expose] def emitCLit (tagVal : Nat) (o : Nat) : List (RAMInstr numRegs) :=
  [.const xE tagVal] +++ emitCByteReg (o + 1)

@[expose] def emitCVarStep : List (RAMInstr numRegs) :=
  [.const u1 64, .bin .add u1 u1 u1,
   .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2,
   .bin .mul u2 u2 u1, .bin .add xE xE u2, .copy xS xA]

@[expose] def emitCVarBody (oB : Nat) : List (RAMInstr numRegs) :=
  emitCVarStep +++ emitCByteReg (oB + 10) +++ [.const u4 0]

@[expose] def emitCVarLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS u4) (oL + 38) :: (emitCVarBody (oL + 1) +++ [.jump oL])

@[expose] def emitCVar (o : Nat) : List (RAMInstr numRegs) :=
  [.const xS 1, .const u4 0] +++ emitCVarLoop (o + 2)

@[expose] def emitCU64RegTag (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++
    iteCode (.eq xA u1)
      (emitCByteReg (o + 2) +++ emitCVar (o + 27))
      []
      (o + 1)

@[expose] def emitCSubHdr (tagVal sLen : Nat) (o : Nat) : List (RAMInstr numRegs) :=
  emitCLit tagVal o +++ ldScr sLen xA +++ mask64XACode +++ emitCVar (o + 35)

@[expose] def emitCFramedPrep : List (RAMInstr numRegs) :=
  [.load u1 xF, .bin .sub u2 u1 xE, .bin .sub u3 u1 u2,
   .bin .sub u1 u1 u3, .store xF u1,
   .const u4 9, .bin .mul u3 u3 u4, .bin .add xE xS u3]

@[expose] def emitCFramedBytes (o : Nat) : List (RAMInstr numRegs) :=
  emitCFramedPrep +++ copyLoop (o + 8)

@[expose] def emitCSliceUncond (o : Nat) : List (RAMInstr numRegs) :=
  emitCByteReg o +++
  ldScr sTmp1 xA +++ mask64XACode +++
  emitCVar (o + 34) +++
  ldSlotLo 0 xA +++
  ldScr sTmp0 xS +++
  [.const u4 9, .bin .mul xS xS u4] +++
  ldScr sTmp1 xE +++
  emitCFramedBytes (o + 87)

@[expose] def emitUc5BytesBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++
  [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
   .bin .sub u5 xF u4, .load u1 u5,
   .const u4 1, .bin .add u5 u5 u4, .load xA u5] +++
  stScr sTmp0 u1 +++ stScr sTmp1 xA +++
  [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sCur u2 +++
      [.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4,
       .const u4 2, .bin .add xE xE u4] +++
      emitCSliceUncond (oB + 28))
    []
    (oB + 18) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++
  [.const u4 5]

@[expose] def emitUc5BytesLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 173) :: (emitUc5BytesBody (oL + 1) +++ [.jump oL])

@[expose] def emitV1OuterHdr (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 81 u2 +++
  [.const u4 8, .bin .mul xE u2 u4, .const u4 2, .bin .add xE xE u4] +++
  emitCByteReg (o + 7) +++
  ldScr sChkL xA +++ emitCVar (o + 35)

@[expose] def emitV1UcCode (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 82 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (emitCSubHdr 0x0a sUcL (o + 5) +++
     ldSlotHi 83 xA +++ [.const xE 0x08] +++ emitCU64RegTag (o + 84) +++
     ldSlotHi 84 xA +++ [.const u1 0] +++
     iteCode (.eq xA u1)
       (emitCSubHdr 0x12 sAuthL (o + 157) +++ [.const u2 0] +++ stScr sCur u2)
       ([.const u2 2] +++ stScr sCur u2)
       (o + 156) +++
     [.const u4 5] +++
     emitUc5BytesLoop (o + 242))
    []
    (o + 4)

@[expose] def repActiveProbe : List (RAMInstr numRegs) :=
  [.load u1 xF] +++ ldScr sCur u2 +++
  [.const u4 1,
   .bin .sub u1 u4 u1, .bin .sub u1 u4 u1,
   .bin .sub u2 u4 u2, .bin .sub u2 u4 u2,
   .bin .mul u3 u1 u2, .const u4 0]

@[expose] def emitCRepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++
  [.load u1 u2,
   .const u4 1, .bin .add u3 u2 u4, .load xA u3,
   .bin .add u3 u3 u4, .load u3 u3] +++
  stScr sCur u3 +++ stScr sTmp0 u1 +++ stScr sTmp1 xA +++
  ldScr sTmp2 xE +++
  emitCSliceUncond (oB + 21) +++
  repActiveProbe

@[expose] def emitCRepLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 167) :: (emitCRepBody (oL + 1) +++ [.jump oL])

@[expose] def emitCRepSlices (o : Nat) : List (RAMInstr numRegs) :=
  stScr sCur xA +++ stScr sTmp2 xE +++ repActiveProbe +++ emitCRepLoop (o + 17)

@[expose] def loadDecKeyByte : List (RAMInstr numRegs) :=
  ldSlotHi 81 u1 +++
  [.const u2 3, .bin .sub u3 u1 u2, .bin .sub u4 u2 u1, .bin .add u3 u3 u4,
   .const u2 5, .bin .sub u4 u1 u2, .bin .sub u5 u2 u1, .bin .add u4 u4 u5, .bin .mul u3 u3 u4,
   .const u2 8, .bin .sub u4 u1 u2, .bin .sub u5 u2 u1, .bin .add u4 u4 u5, .bin .mul u3 u3 u4,
   .const u4 1, .bin .sub u3 u4 u3,
   .const u2 8, .bin .mul u3 u3 u2, .const xE 18, .bin .add xE xE u3]

@[expose] def emitPhaseScBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp3 u2 +++ ldScr sSndOpt u3 +++
  [.bin .sub u3 u3 u2, .bin .sub u5 xF u3, .load xA u5,
   .const u4 8, .bin .mul xE u2 u4, .bin .add xE xE u4] +++
  emitCU64RegTag (oB + 12) +++
  ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++
  ldScr sSide u4

@[expose] def emitPhaseScLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 93) :: (emitPhaseScBody (oL + 1) +++ [.jump oL])

@[expose] def emitPhaseRepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp3 u2 +++
  [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
   .const u4 1, .bin .sub u3 u4 u2, .bin .sub u3 u4 u3,
   .const u4 8, .bin .mul u3 u3 u4, .const xE 18, .bin .add xE xE u3] +++
  emitCRepSlices (oB + 14) +++
  ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++
  ldScr sSide u4

@[expose] def emitPhaseRepLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 211) :: (emitPhaseRepBody (oL + 1) +++ [.jump oL])

@[expose] def emitEncDecPhaseBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp4 u1 +++ [.const u4 0] +++
  iteCode (.eq u1 u4)
    (ldSlotHi 99 xA +++ loadDecKeyByte +++ ldScr sDecL u3 +++ stScr sTmp0 u3 +++
     [.const u2 28] +++ stScr sSndOpt u2 +++
     [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++
     [.const u2 3] +++ stScr sLnkTl u2)
    (ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3 +++
     [.const u2 32] +++ stScr sSndOpt u2 +++
     [.const u2 1] +++ stScr sSide u2 +++
     [.const u2 0] +++ stScr sLnkIdx u2 +++
     [.const u2 2] +++ stScr sLnkTl u2)
    (oB + 4) +++
  [.const u1 0] +++
  iteCode (.eq xA u1)
    (emitCByteReg (oB + 81) +++
     ldScr sTmp0 xA +++ mask64XACode +++ emitCVar (oB + 115) +++
     [.const u2 0] +++ stScr sTmp3 u2 +++ ldScr sSide u4 +++
     emitPhaseScLoop (oB + 162) +++
     ldScr sLnkIdx u2 +++ stScr sTmp3 u2 +++ ldScr sLnkTl u4 +++ stScr sSide u4 +++
     emitPhaseRepLoop (oB + 267) +++
     ldScr sTmp4 u1 +++ [.const u4 0] +++
     iteCode (.eq u1 u4)
       (ldSlotHi 103 xA +++ [.const u1 0] +++
         iteCode (.eq xA u1)
           (emitCLit 0x20 (oB + 488) +++ emitCLit 0x01 (oB + 514))
           []
           (oB + 487))
       []
       (oB + 482))
    []
    (oB + 80) +++
  ldScr sTmp4 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp4 u2 +++
  [.const u4 2]

@[expose] def emitEncDecPhaseLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 554) :: (emitEncDecPhaseBody (oL + 1) +++ [.jump oL])

@[expose] def emitV1EncDecCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 0] +++ stScr sTmp4 u2 +++ [.const u4 2] +++
  emitEncDecPhaseLoop (o + 5)

@[expose] def v1NonZeroArm (w o : Nat) : List (RAMInstr numRegs) :=
  revAll3Code o +++
  calcAuthAndUcLenCode (o + 85) +++
  calcEncDecLenCode (o + 215) +++
  calcChkLenCode (o + 302) +++
  openV1OutCode w +++
  emitV1OuterHdr (o + 433) +++
  emitV1UcCode (o + 508) +++
  emitV1EncDecCode (o + 924) +++
  closeBytesBlobCode

@[expose] def v1EmptyArm : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++
  [.const u4 1, .bin .add u2 u2 u4, .store u2 regHp,
   .bin .add u3 regHp u4, .store regHp u3,
   .store u3 u4,
   .bin .add u2 u3 u4, .const u1 0, .store u2 u1,
   .const u4 3, .bin .add regHp regHp u4]

@[expose] def v1NoneArm : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++ [.const u4 1, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]

@[expose] def buildOptV1Code (w o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 80 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotHi 81 xA +++ [.const u1 0] +++
      iteCode (.eq xA u1)
        (v1NonZeroArm w (o + 10))
        v1EmptyArm
        (o + 9))
    v1NoneArm
    (o + 4)

/-! ### Shared helpers for Stage 2 (`vn?`) and Stage 3 (`ch?`) -/

@[expose] def initBitRegsCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const xW w,
   .bin .sub xMask xW u4, .bin .shiftLeft u2 u4 xMask,
   .bin .sub xMask u2 u4, .bin .add xMask u2 xMask,
   .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4]

@[expose] def allocWordBlobCode (L : Nat) : List (RAMInstr numRegs) :=
  [.copy u2 regHp, .const u3 L, .store u2 u3,
   .const u4 1, .bin .add u3 u2 u4, .store u3 xA,
   .const u4 2, .bin .add regHp regHp u4]

@[expose] def allocClampedSliceCode (capVal o : Nat) : List (RAMInstr numRegs) :=
  ldSlotLo 0 xA +++
  [.const u1 capVal, .bin .sub u2 xE u1, .bin .sub u3 xE u2,
   .const u4 9, .bin .mul xS xS u4, .bin .mul u3 u3 u4, .bin .add xE xS u3,
   .const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP] +++
  copyLoop (o + 16) +++
  closeBytesBlobCode

@[expose] def buildOptParamsCode (slotPres o : Nat) : List (RAMInstr numRegs) :=
  ldSlotLo slotPres xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo (slotPres + 1) xA +++ allocWordBlobCode 32 +++ stScr sTmp3 u2 +++
     ldSlotLo (slotPres + 2) xA +++ allocWordBlobCode 32 +++
     ldScr sTmp3 u1 +++
     [.copy u3 regHp, .const u4 1, .bin .add u4 u3 u4, .store u3 u4,
      .store u4 u1, .const u5 1, .bin .add u4 u4 u5, .store u4 u2,
      .const u5 3, .bin .add regHp regHp u5, .copy u2 u3])
    [.const u2 0]
    (o + 6)

/-! ### Stage 2: `buildOptVnCode` -/

@[expose] def buildOptVnCode (w o : Nat) : List (RAMInstr numRegs) :=
  initBitRegsCode w +++
  ldSlotLo 1 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo 2 xS +++ ldSlotLo 3 xE +++ allocClampedSliceCode 64 (o + 26) +++ stScr sTmp0 u2 +++
     ldSlotLo 4 xA +++ allocWordBlobCode 32 +++ stScr sTmp1 u2 +++
     ldSlotLo 5 xA +++ allocWordBlobCode 32 +++ stScr sTmp2 u2 +++
     buildOptParamsCode 6 (o + 122) +++
     [.copy u3 regHp,
      .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sTmp0 u4 +++ [.store u1 u4,
      .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp1 u1 +++ [.store u4 u1,
      .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp2 u1 +++ [.store u4 u1,
      .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 7, .bin .add regHp u3 u4] +++
     ldScr sRes u2 +++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3])
    (ldScr sRes u2 +++ [.const u4 3, .bin .add u2 u2 u4, .const u1 0, .store u2 u1])
    (o + 15)

/-! ### Stage 3: `buildOptChCode` -/

@[expose] def rd36FastCode : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW,
   .bin .mod u2 xS xW,
   .bin .add u1 xA u1,
   .load u3 u1,
   .bin .and u3 u3 xMask,
   .bin .shiftRight u3 u3 u2,
   .const u4 1,
   .bin .add u1 u1 u4,
   .load u1 u1,
   .bin .shiftLeft u5 u4 u2,
   .bin .sub u5 u5 u4,
   .bin .and u1 u1 u5,
   .bin .sub u5 xW u2,
   .bin .shiftLeft u1 u1 u5,
   .bin .or u3 u3 u1,
   .bin .and u3 u3 xE]

@[expose] def packBE32Code : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 u3 u4, .bin .and u1 u1 xB,
   .const u5 24, .bin .shiftLeft u1 u1 u5,
   .const u5 10, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB,
   .const u5 16, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 19, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB,
   .const u5 8, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 28, .bin .shiftRight u2 u3 u5, .bin .or u1 u1 u2]

@[expose] def packLE32Code : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 u3 u4, .bin .and u1 u1 xB,
   .const u5 10, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB,
   .const u5 8, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 19, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB,
   .const u5 16, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 28, .bin .shiftRight u2 u3 u5,
   .const u5 24, .bin .shiftLeft u2 u2 u5, .bin .or u3 u1 u2]

@[expose] def bv256Body : List (RAMInstr numRegs) :=
  rd36FastCode +++ packLE32Code +++ wrCode +++
  [.const u5 32, .bin .add xP xP u5,
   .const u5 36, .bin .add xS xS u5]

@[expose] def bv256Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP regHp) (oL + 55) :: (bv256Body +++ [.jump oL])

@[expose] def prevEntryBody (oB : Nat) : List (RAMInstr numRegs) :=
  rd36FastCode +++ packBE32Code +++
  [.const u5 36, .bin .add xS xS u5,
   .copy u2 regHp, .const u3 32, .store u2 u3,
   .const u4 1, .bin .add u3 u2 u4, .store u3 u1,
   .const u4 2, .bin .add regHp regHp u4] +++
  stScr sTmp3 u2 +++
  [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP,
   .bin .add regHp xB u4] +++
  bv256Loop (oB + 53) +++
  [.const u4 1, .bin .sub u2 xD u4, .store u2 xP,
   .bin .div u3 xB xW, .bin .add regHp xD u3, .bin .add regHp regHp u4] +++
  ldScr sTmp3 u1 +++
  [.copy u3 regHp, .store u3 u1,
   .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
   .const u4 2, .bin .add u2 u3 u4, .store u2 u3,
   .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
  ldScr sEntTl u4 +++ [.store u4 u2] +++
  stScr sEntTl u1 +++
  [.const u4 4, .bin .add regHp u3 u4] +++
  ldScr sEntRem u3 +++ [.const u4 1, .bin .sub u3 u3 u4] +++ stScr sEntRem u3 +++
  [.const u4 0]

@[expose] def prevEntryLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 149) :: (prevEntryBody (oL + 1) +++ [.jump oL])

@[expose] def buildOptDirCode (o : Nat) : List (RAMInstr numRegs) :=
  ldScr sDirPtr u2 +++ [.load xA u2, .const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sDirPtr u2 +++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] +++
     allocWordBlobCode 32 +++ stScr sDirCtr u2 +++
     [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
     ldScr sDirPtr u2 +++
     [.const u4 2, .bin .add u3 u2 u4, .load xS u3,
      .const u4 3, .bin .add u3 u2 u4, .load xE u3] +++
     allocClampedSliceCode 64 (o + 36) +++ stScr sDirNxt u2 +++
     ldScr sDirPtr u2 +++
     [.const u4 4, .bin .add u3 u2 u4, .load xS u3,
      .const u4 5, .bin .add u3 u2 u4, .load xE u3] +++
     stScr sTmp0 xS +++ stScr sTmp1 xE +++
     [.const u4 36, .bin .div u1 xE u4,
      .const u2 36, .const u5 61, .bin .mul u2 u2 u5, .const u5 5, .bin .add u2 u2 u5,
      .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] +++
     stScr sEntCnt u3 +++ stScr sEntRem u3 +++
     [.copy u1 regHp, .const u4 0, .store u1 u4,
      .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
      .const u5 2, .bin .add regHp u1 u5] +++
     stScr sEntHdr u1 +++ stScr sEntTl u2 +++
     ldSlotLo 0 xA +++
     [.const u4 9, .bin .mul xS xS u4,
      .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5, .bin .add xB u2 xB,
      .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] +++
     ldScr sEntRem u3 +++ [.const u4 0] +++
     prevEntryLoop (o + 163) +++
     ldScr sEntHdr u1 +++ ldScr sEntCnt u2 +++ [.store u1 u2] +++
     [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
     ldScr sTmp0 u1 +++ ldScr sEntCnt u2 +++
     [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] +++
     ldScr sTmp1 u1 +++ [.bin .sub xE u1 u2] +++
     allocClampedSliceCode 35 (o + 336) +++
     [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sDirCtr u4 +++ [.store u1 u4,
      .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sDirNxt u1 +++ [.store u4 u1,
      .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sEntHdr u1 +++ [.store u4 u1,
      .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 7, .bin .add regHp u3 u4, .copy u2 u3])
    [.const u2 0]
    (o + 5)

@[expose] def linkSideBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sLnkIdx u1 +++ ldScr sSide u2 +++
  [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4,
   .bin .add u1 u1 u2, .const u4 20, .bin .add u1 u1 u4,
   .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] +++
  stScr sDirPtr u3 +++
  buildOptDirCode (oB + 20) +++
  ldScr sSide xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sSndOpt u1 +++
     [.copy u3 regHp, .store u3 u1,
      .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
      .const u4 2, .bin .add u2 u3 u4, .store u2 u3,
      .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
     ldScr sLnkTl u4 +++ [.store u4 u2] +++ stScr sLnkTl u1 +++
     [.const u4 4, .bin .add regHp u3 u4])
    (stScr sSndOpt u2)
    (oB + 455) +++
  ldScr sSide u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sSide u2 +++
  [.const u4 2]

@[expose] def linkSideLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 495) :: (linkSideBody (oL + 1) +++ [.jump oL])

@[expose] def linksOuterBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.const u2 0] +++ stScr sSide u2 +++ [.const u4 2] +++
  linkSideLoop (oB + 5) +++
  ldScr sLnkIdx u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sLnkIdx u2 +++
  ldSlotLo 19 u4

@[expose] def linksOuterLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 515) :: (linksOuterBody (oL + 1) +++ [.jump oL])

@[expose] def buildOptChCode (w o : Nat) : List (RAMInstr numRegs) :=
  initBitRegsCode w +++
  ldSlotLo 10 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo 11 xA +++ allocWordBlobCode 32 +++ stScr sTmp0 u2 +++
     ldSlotLo 12 xA +++ allocWordBlobCode 64 +++ stScr sTmp1 u2 +++
     ldSlotLo 13 xS +++ ldSlotLo 14 xE +++ allocClampedSliceCode 64 (o + 58) +++ stScr sTmp2 u2 +++
     ldSlotLo 15 xA +++ allocWordBlobCode 64 +++ stScr sTmp4 u2 +++
     buildOptParamsCode 16 (o + 138) +++
     [.copy u3 regHp,
      .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sTmp0 u4 +++ [.store u1 u4,
      .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp1 u1 +++ [.store u4 u1,
      .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
      .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp2 u1 +++ [.store u4 u1,
      .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp4 u1 +++ [.store u4 u1,
      .const u1 10, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 11, .bin .add regHp u3 u4] +++
     ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3] +++
     [.copy u1 regHp, .const u4 0, .store u1 u4,
      .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
      .const u5 2, .bin .add regHp u1 u5,
      .const u5 5, .bin .add u3 u3 u5, .store u3 u1] +++
     stScr sLnkHdr u1 +++ stScr sLnkTl u2 +++
     [.const u2 0] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4 +++
     linksOuterLoop (o + 267) +++
     ldScr sLnkHdr u1 +++ ldSlotLo 19 u2 +++ [.store u1 u2])
    (ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .const u1 0, .store u2 u1])
    (o + 15)

@[expose] def finishOutCode (dst : Nat) : List (RAMInstr numRegs) :=
  ldScr sRes u1 +++ [.const u2 dst, .bin .add u2 regFp u2, .store u2 u1]

@[expose] def spqrOutSome (w dst oS : Nat) : List (RAMInstr numRegs) :=
  initSomeCode +++
  buildOptV1Code w (oS + 16) +++
  buildOptVnCode w (oS + 1539) +++
  buildOptChCode w (oS + 1758) +++
  finishOutCode dst

@[expose] def spqrSplitOutLen : Nat := 2571

@[expose] def spqrSplitOut (rHpBase : Fin numRegs) (w dst oOut : Nat) : List (RAMInstr numRegs) :=
  [.copy xF rHpBase, .const u4 1] ++
    iteCode (.eq rSpqrOk u4)
      (spqrOutNone dst)
      (spqrOutSome w dst (oOut + 8))
      (oOut + 2)

/-! ### `@[simp]` block lengths -/

@[simp] theorem ldScr_length (s : Nat) (d : Fin numRegs) : (ldScr s d).length = 3 := rfl
@[simp] theorem stScr_length (s : Nat) (src : Fin numRegs) : (stScr s src).length = 3 := rfl
@[simp] theorem ldSlotHi_length (k : Nat) (d : Fin numRegs) : (ldSlotHi k d).length = 3 := rfl
@[simp] theorem ldSlotLo_length (k : Nat) (d : Fin numRegs) : (ldSlotLo k d).length = 5 := rfl
@[simp] theorem spqrOutNone_length (dst : Nat) : (spqrOutNone dst).length = 4 := rfl
@[simp] theorem initSomeCode_length : initSomeCode.length = 16 := rfl
@[simp] theorem mask64XACode_length : mask64XACode.length = 6 := rfl
@[simp] theorem addMod64Code_length (o : Nat) : (addMod64Code o).length = 12 := by
  simp [addMod64Code]
@[simp] theorem revSlowInner_length (oI : Nat) : (revSlowInner oI).length = 4 := rfl
@[simp] theorem revSlowCode_length (oS : Nat) : (revSlowCode oS).length = 11 := rfl
@[simp] theorem revNodeBody_length (oB : Nat) : (revNodeBody oB).length = 26 := by
  simp [revNodeBody]
@[simp] theorem revAndSumLoop_length (oL : Nat) : (revAndSumLoop oL).length = 28 := by
  simp [revAndSumLoop]
@[simp] theorem rev3Body_length (oB : Nat) : (rev3Body oB).length = 60 := by
  simp [rev3Body]
@[simp] theorem rev3Loop_length (oL : Nat) : (rev3Loop oL).length = 62 := by
  simp [rev3Loop]
@[simp] theorem revAll3Code_length (o : Nat) : (revAll3Code o).length = 85 := by
  simp [revAll3Code]
@[simp] theorem u64FldLenCode_length (o : Nat) : (u64FldLenCode o).length = 16 := by
  simp [u64FldLenCode]
@[simp] theorem bytesFldLenCode_length (o : Nat) : (bytesFldLenCode o).length = 24 := by
  simp [bytesFldLenCode]
@[simp] theorem add5BytesLenBody_length (oB : Nat) : (add5BytesLenBody oB).length = 61 := by
  simp [add5BytesLenBody]
@[simp] theorem add5BytesLenLoop_length (oL : Nat) : (add5BytesLenLoop oL).length = 63 := by
  simp [add5BytesLenLoop]
@[simp] theorem calcAuthAndUcLenCode_length (o : Nat) :
    (calcAuthAndUcLenCode o).length = 130 := by
  simp [calcAuthAndUcLenCode]
@[simp] theorem calcEncDecLenCode_length (o : Nat) : (calcEncDecLenCode o).length = 87 := by
  simp [calcEncDecLenCode]
@[simp] theorem calcChkBody_length (oB : Nat) : (calcChkBody oB).length = 77 := by
  simp [calcChkBody]
@[simp] theorem calcChkLoop_length (oL : Nat) : (calcChkLoop oL).length = 79 := by
  simp [calcChkLoop]
@[simp] theorem calcChkLenCode_length (o : Nat) : (calcChkLenCode o).length = 106 := by
  simp [calcChkLenCode]
@[simp] theorem openV1OutCode_length (w : Nat) : (openV1OutCode w).length = 25 := rfl
@[simp] theorem closeBytesBlobCode_length : closeBytesBlobCode.length = 7 := rfl
@[simp] theorem emitCByteWriteArm_length : emitCByteWriteArm.length = 21 := rfl
@[simp] theorem emitCByteReg_length (o : Nat) : (emitCByteReg o).length = 25 := by
  simp [emitCByteReg]
@[simp] theorem emitCLit_length (t o : Nat) : (emitCLit t o).length = 26 := by
  simp [emitCLit]
@[simp] theorem emitCVarStep_length : emitCVarStep.length = 10 := rfl
@[simp] theorem emitCVarBody_length (oB : Nat) : (emitCVarBody oB).length = 36 := by
  simp [emitCVarBody]
@[simp] theorem emitCVarLoop_length (oL : Nat) : (emitCVarLoop oL).length = 38 := by
  simp [emitCVarLoop]
@[simp] theorem emitCVar_length (o : Nat) : (emitCVar o).length = 40 := by
  simp [emitCVar]
@[simp] theorem emitCU64RegTag_length (o : Nat) : (emitCU64RegTag o).length = 68 := by
  simp [emitCU64RegTag]
@[simp] theorem emitCSubHdr_length (t s o : Nat) : (emitCSubHdr t s o).length = 75 := by
  simp [emitCSubHdr]
@[simp] theorem emitCFramedPrep_length : emitCFramedPrep.length = 8 := rfl
@[simp] theorem emitCFramedBytes_length (o : Nat) : (emitCFramedBytes o).length = 46 := by
  simp [emitCFramedBytes, copyLoop_length]
@[simp] theorem emitCSliceUncond_length (o : Nat) : (emitCSliceUncond o).length = 133 := by
  simp [emitCSliceUncond]
@[simp] theorem emitUc5BytesBody_length (oB : Nat) : (emitUc5BytesBody oB).length = 171 := by
  simp [emitUc5BytesBody]
@[simp] theorem emitUc5BytesLoop_length (oL : Nat) : (emitUc5BytesLoop oL).length = 173 := by
  simp [emitUc5BytesLoop]
@[simp] theorem emitV1OuterHdr_length (o : Nat) : (emitV1OuterHdr o).length = 75 := by
  simp [emitV1OuterHdr]
@[simp] theorem emitV1UcCode_length (o : Nat) : (emitV1UcCode o).length = 416 := by
  simp only [emitV1UcCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldSlotHi_length, emitCSubHdr_length, emitCU64RegTag_length, stScr_length,
    emitUc5BytesLoop_length]
@[simp] theorem repActiveProbe_length : repActiveProbe.length = 11 := rfl
@[simp] theorem emitCRepBody_length (oB : Nat) : (emitCRepBody oB).length = 165 := by
  simp [emitCRepBody]
@[simp] theorem emitCRepLoop_length (oL : Nat) : (emitCRepLoop oL).length = 167 := by
  simp [emitCRepLoop]
@[simp] theorem emitCRepSlices_length (o : Nat) : (emitCRepSlices o).length = 184 := by
  simp [emitCRepSlices]
@[simp] theorem loadDecKeyByte_length : loadDecKeyByte.length = 23 := rfl
@[simp] theorem emitPhaseScBody_length (oB : Nat) : (emitPhaseScBody oB).length = 91 := by
  simp [emitPhaseScBody]
@[simp] theorem emitPhaseScLoop_length (oL : Nat) : (emitPhaseScLoop oL).length = 93 := by
  simp [emitPhaseScLoop]
@[simp] theorem emitPhaseRepBody_length (oB : Nat) : (emitPhaseRepBody oB).length = 209 := by
  simp [emitPhaseRepBody]
@[simp] theorem emitPhaseRepLoop_length (oL : Nat) : (emitPhaseRepLoop oL).length = 211 := by
  simp [emitPhaseRepLoop]
@[simp] theorem emitEncDecPhaseBody_length (oB : Nat) :
    (emitEncDecPhaseBody oB).length = 552 := by
  simp only [emitEncDecPhaseBody, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, ldScr_length, ldSlotHi_length, loadDecKeyByte_length, stScr_length,
    emitCByteReg_length, mask64XACode_length, emitCVar_length, emitPhaseScLoop_length,
    emitPhaseRepLoop_length, emitCLit_length]
@[simp] theorem emitEncDecPhaseLoop_length (oL : Nat) :
    (emitEncDecPhaseLoop oL).length = 554 := by
  simp [emitEncDecPhaseLoop]
@[simp] theorem emitV1EncDecCode_length (o : Nat) : (emitV1EncDecCode o).length = 559 := by
  simp [emitV1EncDecCode]
@[simp] theorem v1NonZeroArm_length (w o : Nat) : (v1NonZeroArm w o).length = 1490 := by
  simp only [v1NonZeroArm, List.length_append, revAll3Code_length, calcAuthAndUcLenCode_length,
    calcEncDecLenCode_length, calcChkLenCode_length, openV1OutCode_length, emitV1OuterHdr_length,
    emitV1UcCode_length, emitV1EncDecCode_length, closeBytesBlobCode_length]
@[simp] theorem v1EmptyArm_length : v1EmptyArm.length = 14 := rfl
@[simp] theorem v1NoneArm_length : v1NoneArm.length = 7 := rfl
@[simp] theorem buildOptV1Code_length (w o : Nat) : (buildOptV1Code w o).length = 1523 := by
  simp only [buildOptV1Code, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldSlotHi_length, v1NonZeroArm_length, v1EmptyArm_length, v1NoneArm_length]
@[simp] theorem initBitRegsCode_length (w : Nat) : (initBitRegsCode w).length = 9 := rfl
@[simp] theorem allocWordBlobCode_length (L : Nat) : (allocWordBlobCode L).length = 8 := rfl
@[simp] theorem allocClampedSliceCode_length (c o : Nat) :
    (allocClampedSliceCode c o).length = 61 := by
  simp [allocClampedSliceCode, copyLoop_length]
@[simp] theorem buildOptParamsCode_length (s o : Nat) : (buildOptParamsCode s o).length = 52 := by
  simp [buildOptParamsCode]
@[simp] theorem buildOptVnCode_length (w o : Nat) : (buildOptVnCode w o).length = 219 := by
  simp only [buildOptVnCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    initBitRegsCode_length, ldSlotLo_length, allocClampedSliceCode_length, stScr_length,
    allocWordBlobCode_length, buildOptParamsCode_length, ldScr_length]
@[simp] theorem rd36FastCode_length : rd36FastCode.length = 16 := rfl
@[simp] theorem packBE32Code_length : packBE32Code.length = 19 := rfl
@[simp] theorem packLE32Code_length : packLE32Code.length = 19 := rfl
@[simp] theorem bv256Body_length : bv256Body.length = 53 := by
  simp [bv256Body, wrCode_length]
@[simp] theorem bv256Loop_length (oL : Nat) : (bv256Loop oL).length = 55 := by
  simp [bv256Loop]
@[simp] theorem prevEntryBody_length (oB : Nat) : (prevEntryBody oB).length = 147 := by
  simp only [prevEntryBody, List.length_append, List.length_cons, List.length_nil,
    ldScr_length, rd36FastCode_length, packBE32Code_length, stScr_length,
    bv256Loop_length]
@[simp] theorem prevEntryLoop_length (oL : Nat) : (prevEntryLoop oL).length = 149 := by
  simp [prevEntryLoop]
@[simp] theorem buildOptDirCode_length (o : Nat) : (buildOptDirCode o).length = 431 := by
  simp only [buildOptDirCode, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, ldScr_length, allocWordBlobCode_length, stScr_length,
    allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length]
@[simp] theorem linkSideBody_length (oB : Nat) : (linkSideBody oB).length = 493 := by
  simp only [linkSideBody, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldScr_length, stScr_length, buildOptDirCode_length]
@[simp] theorem linkSideLoop_length (oL : Nat) : (linkSideLoop oL).length = 495 := by
  simp [linkSideLoop]
@[simp] theorem linksOuterBody_length (oB : Nat) : (linksOuterBody oB).length = 513 := by
  simp [linksOuterBody]
@[simp] theorem linksOuterLoop_length (oL : Nat) : (linksOuterLoop oL).length = 515 := by
  simp [linksOuterLoop]
@[simp] theorem buildOptChCode_length (w o : Nat) : (buildOptChCode w o).length = 799 := by
  simp only [buildOptChCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    initBitRegsCode_length, ldSlotLo_length, allocWordBlobCode_length, stScr_length,
    allocClampedSliceCode_length, buildOptParamsCode_length, ldScr_length, linksOuterLoop_length]
@[simp] theorem finishOutCode_length (dst : Nat) : (finishOutCode dst).length = 6 := rfl
@[simp] theorem spqrOutSome_length (w dst oS : Nat) : (spqrOutSome w dst oS).length = 2563 := by
  simp only [spqrOutSome, List.length_append, initSomeCode_length, buildOptV1Code_length,
    buildOptVnCode_length, buildOptChCode_length, finishOutCode_length]
@[simp] theorem spqrSplitOut_length (rHpBase : Fin numRegs) (w dst oOut : Nat) :
    (spqrSplitOut rHpBase w dst oOut).length = spqrSplitOutLen := by
  simp only [spqrSplitOut, spqrSplitOutLen, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, spqrOutNone_length, spqrOutSome_length]

theorem spqrSplitOutLen_le : spqrSplitOutLen ≤ 2600 := by decide

/-! ### `SmallP N` proof (`0` wide bits for `64 ≤ N`, `w ≤ N`, `dst ≤ N`, `oOut + 2586 ≤ N`) -/

section SmallPProofs

private theorem sp_ldScr {N s : Nat} {d : Fin numRegs} (hs : s ≤ N) : SmallP N (ldScr s d) := by smallP_auto
private theorem sp_stScr {N s : Nat} {src : Fin numRegs} (hs : s ≤ N) : SmallP N (stScr s src) := by smallP_auto
private theorem sp_ldSlotHi {N k : Nat} {d : Fin numRegs} (hk : 128 - k ≤ N) : SmallP N (ldSlotHi k d) := by smallP_auto
private theorem sp_ldSlotLo {N k : Nat} {d : Fin numRegs} (hN : 64 ≤ N) : SmallP N (ldSlotLo k d) := by smallP_auto
private theorem sp_allocWordBlob {N L : Nat} (hN : 64 ≤ N) (hL : L ≤ N) : SmallP N (allocWordBlobCode L) := by smallP_auto
private theorem sp_allocClampedSlice {N c o : Nat} (hN : 64 ≤ N) (hc : c ≤ N) (ho : o + 61 ≤ N) : SmallP N (allocClampedSliceCode c o) := by
  smallP_auto [sp_ldSlotLo, sp_wrCode, sp_rdCode, copyLoop_length, wrCode_length]
private theorem sp_buildOptParams {N s o : Nat} (hN : 64 ≤ N) (ho : o + 52 ≤ N) : SmallP N (buildOptParamsCode s o) := by
  smallP_auto [sp_ldSlotLo, sp_allocWordBlob, sp_stScr, sp_ldScr]
private theorem sp_emitCByteReg {N o : Nat} (hN : 64 ≤ N) (ho : o + 25 ≤ N) : SmallP N (emitCByteReg o) := by
  smallP_auto [sp_ldScr, sp_stScr, sp_wrCode, wrCode_length]
private theorem sp_emitCLit {N t o : Nat} (hN : 64 ≤ N) (ht : t ≤ N) (ho : o + 26 ≤ N) : SmallP N (emitCLit t o) := by
  smallP_auto [sp_emitCByteReg]
private theorem sp_emitCVar {N o : Nat} (hN : 64 ≤ N) (ho : o + 40 ≤ N) : SmallP N (emitCVar o) := by
  smallP_auto [sp_emitCByteReg]
private theorem sp_emitCU64RegTag {N o : Nat} (hN : 64 ≤ N) (ho : o + 68 ≤ N) : SmallP N (emitCU64RegTag o) := by
  smallP_auto [sp_emitCByteReg, sp_emitCVar]
private theorem sp_emitCSubHdr {N t s o : Nat} (hN : 64 ≤ N) (ht : t ≤ N) (hs : s ≤ N) (ho : o + 75 ≤ N) : SmallP N (emitCSubHdr t s o) := by
  smallP_auto [sp_ldScr, sp_emitCLit, sp_emitCVar]
private theorem sp_emitCFramedBytes {N o : Nat} (hN : 64 ≤ N) (ho : o + 46 ≤ N) : SmallP N (emitCFramedBytes o) := by
  smallP_auto [sp_ldScr, sp_stScr, sp_wrCode, sp_rdCode, copyLoop_length, wrCode_length]
private theorem sp_emitCSliceUncond {N o : Nat} (hN : 64 ≤ N) (ho : o + 133 ≤ N) : SmallP N (emitCSliceUncond o) := by
  smallP_auto [sp_ldScr, sp_stScr, sp_ldSlotLo, sp_emitCByteReg, sp_emitCVar, sp_emitCFramedBytes]
private theorem sp_emitCRepSlices {N o : Nat} (hN : 64 ≤ N) (ho : o + 184 ≤ N) : SmallP N (emitCRepSlices o) := by
  smallP_auto [sp_ldScr, sp_stScr, sp_emitCSliceUncond]
private theorem sp_revAll3 {N o : Nat} (hN : 64 ≤ N) (ho : o + 85 ≤ N) : SmallP N (revAll3Code o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr]
private theorem sp_calcAuthAndUcLen {N o : Nat} (hN : 64 ≤ N) (ho : o + 130 ≤ N) : SmallP N (calcAuthAndUcLenCode o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_lebLen]
private structure SP (N : Nat) (xs : List (RAMInstr numRegs)) : Prop where out : SmallP N xs
private theorem sp_calcEncDecLen {N o : Nat} (hN : 64 ≤ N) (ho : o + 87 ≤ N) : SP N (calcEncDecLenCode o) :=
  ⟨by smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_lebLen]⟩
private theorem sp_calcChkLen {N o : Nat} (hN : 64 ≤ N) (ho : o + 106 ≤ N) : SmallP N (calcChkLenCode o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_lebLen]
private theorem sp_emitV1Uc {N o : Nat} (hN : 64 ≤ N) (ho : o + 416 ≤ N) : SmallP N (emitV1UcCode o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_emitCSubHdr, sp_emitCU64RegTag, sp_emitCSliceUncond]
private theorem sp_emitV1EncDec {N o : Nat} (hN : 64 ≤ N) (ho : o + 559 ≤ N) : SmallP N (emitV1EncDecCode o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_emitCByteReg, sp_emitCLit, sp_emitCVar, sp_emitCRepSlices]
private theorem sp_v1NonZeroArm {N w o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (ho : o + 1490 ≤ N) :
    SmallP N (v1NonZeroArm w o) := by
  have spA : ∀ {a b}, SP N a → SP N b → SP N (a ++ b) := fun ha hb => ⟨smallP_append.mpr ⟨ha.out, hb.out⟩⟩
  exact (spA (spA (spA (spA (spA (spA (spA (spA ⟨sp_revAll3 hN (by omega)⟩ ⟨sp_calcAuthAndUcLen hN (by omega)⟩)
    (sp_calcEncDecLen hN (by omega))) ⟨sp_calcChkLen hN (by omega)⟩)
    ⟨by smallP_auto [sp_ldScr]⟩) ⟨by smallP_auto [sp_ldSlotHi, sp_ldScr, sp_emitCByteReg, sp_emitCVar]⟩)
    ⟨sp_emitV1Uc hN (by omega)⟩) ⟨sp_emitV1EncDec hN (by omega)⟩) ⟨by smallP_auto⟩).out
private theorem sp_buildOptV1 {N w o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (ho : o + 1523 ≤ N) :
    SmallP N (buildOptV1Code w o) := by
  smallP_auto [sp_ldSlotHi, sp_ldScr, sp_stScr, sp_v1NonZeroArm]
private theorem sp_buildOptVn {N w o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (ho : o + 219 ≤ N) :
    SmallP N (buildOptVnCode w o) := by
  smallP_auto [sp_ldSlotLo, sp_ldScr, sp_stScr, sp_allocWordBlob, sp_allocClampedSlice, sp_buildOptParams]
private theorem sp_buildOptDir {N o : Nat} (hN : 64 ≤ N) (ho : o + 431 ≤ N) :
    SmallP N (buildOptDirCode o) := by
  smallP_auto [sp_ldSlotLo, sp_ldScr, sp_stScr, sp_allocWordBlob, sp_allocClampedSlice, sp_wrCode, wrCode_length]
private theorem sp_buildOptCh {N w o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (ho : o + 799 ≤ N) :
    SmallP N (buildOptChCode w o) := by
  smallP_auto [sp_ldSlotLo, sp_ldScr, sp_stScr, sp_allocWordBlob, sp_allocClampedSlice, sp_buildOptParams, sp_buildOptDir]

/-- Zero wide bits (`SmallP N`) for `spqrSplitOut` at `64 ≤ N`, `w ≤ N`, `dst ≤ N`,
`oOut + spqrSplitOutLen ≤ N`. -/
theorem sp_spqrSplitOut {N : Nat} (rHpBase : Fin numRegs) {w dst oOut : Nat}
    (hN : 64 ≤ N) (hwN : w ≤ N) (hdst : dst ≤ N) (ho : oOut + spqrSplitOutLen ≤ N) :
    SmallP N (spqrSplitOut rHpBase w dst oOut) := by
  unfold spqrSplitOutLen at ho
  smallP_auto [sp_buildOptV1, sp_buildOptVn, sp_buildOptCh, sp_ldScr, sp_stScr]

end SmallPProofs
end Code

/-! ## 3. Deterministic execution (`spqrSplitOut_none_det` and `spqrSplitOut_some_det`) -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false

/-! ### 3a. Composition helpers, `spqrSplitOut_none_det`, `OutInv`, shared allocators, & Stage 2 -/

local syntax "⟪" term,+ "⟫" : term
local macro_rules
  | `(⟪ $x ⟫) => `($x)
  | `(⟪ $x, $xs,* ⟫) => `(And.intro $x ⟪ $xs,* ⟫)

private theorem u32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (hw : 64 ≤ w) (mem : Nat → Nat) (hbase hp_cur p_ptr : Nat) (v : BitVec 32)
    (hp0 : 0 < p_ptr) (hbp : hbase ≤ p_ptr) (hp2 : p_ptr + 2 ≤ hp_cur)
    (hm0 : mem p_ptr = 32) (hm1 : mem (p_ptr + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp_cur mem U32 v p_ptr := by
  have henc : @sEnc (atomicSig ℓ Pt) _ .u32 v = BitCodec.encode (BitVec.ofNat 32 v.toNat) := by
    show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp
  exact wordBlob_repr henc (by norm_num) (by omega) (fits_of_le64 hw (by norm_num))
    hp0 hbp hp2 hm0 hm1

private theorem u64_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (hw : 64 ≤ w) (mem : Nat → Nat) (hbase hp_cur p_ptr : Nat) (v : BitVec 64)
    (hp0 : 0 < p_ptr) (hbp : hbase ≤ p_ptr) (hp2 : p_ptr + 2 ≤ hp_cur)
    (hm0 : mem p_ptr = 64) (hm1 : mem (p_ptr + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp_cur mem U64 v p_ptr := by
  have henc : @sEnc (atomicSig ℓ Pt) _ .u64 v = BitCodec.encode (BitVec.ofNat 64 v.toNat) := by
    show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 64 v.toNat); simp
  exact wordBlob_repr henc (by norm_num) (by omega) (fits_of_le64 hw (by norm_num))
    hp0 hbp hp2 hm0 hm1

private theorem repr_prod_mk {S : Sig} {hb hp_cur p_ptr x1 x2 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {mem : Nat → Nat}
    {t u : Ty S} {a : t.denote} {b : u.denote}
    (h1 : Repr w enc hb hp_cur mem t a x1) (h2 : Repr w enc hb hp_cur mem u b x2)
    (hm1 : mem p_ptr = x1) (hm2 : mem (p_ptr + 1) = x2)
    (hp0 : 0 < p_ptr) (hbp : hb ≤ p_ptr) (hp2 : p_ptr + 2 ≤ hp_cur) :
    Repr w enc hb hp_cur mem (.prod t u) (a, b) p_ptr :=
  ⟨hp0, hbp, hp2, hm1 ▸ h1, hm2 ▸ h2⟩

private theorem repr_transfer {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp1 hp2 : Nat} {m1 m2 : Nat → Nat} (hle : hp1 ≤ hp2)
    (hag : AgreeOn hb hp1 m1 m2) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr (S := S) w enc hb hp1 m1 t val ptr) :
    Repr (S := S) w enc hb hp2 m2 t val ptr :=
  Repr_mono w enc m2 hle t val ptr (Repr_stable w enc hag t val ptr hR)

private theorem repr_lift {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb1 hb2 hp1 hp2 : Nat} {m1 m2 : Nat → Nat} (hhb : hb1 ≤ hb2) (hhp : hp1 ≤ hp2)
    (hag : AgreeOn hb2 hp1 m1 m2) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr (S := S) w enc hb2 hp1 m1 t val ptr) :
    Repr (S := S) w enc hb1 hp2 m2 t val ptr :=
  Repr_mono_hb hhb t val ptr (repr_transfer hhp hag t val ptr hR)

private theorem repr_keep_ne {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp1 hp2 a : Nat} {m m' : Nat → Nat} (hle : hp1 ≤ hp2) (ha : a < hb)
    (hkeep : ∀ z, z < hp1 → z ≠ a → m' z = m z)
    (t : Ty S) (val : t.denote) (ptr : Nat) (hR : Repr w enc hb hp1 m t val ptr) :
    Repr w enc hb hp2 m' t val ptr :=
  repr_transfer hle (fun z hz1 hz2 => hkeep z hz2 (by omega)) t val ptr hR

private theorem agreeOn_keep_ne {lo hi hp_cur a : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hle : hi ≤ hp_cur) (ha : a < lo)
    (hkeep : ∀ z, z < hp_cur → z ≠ a → m' z = m z) :
    AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => (hkeep z (lt_of_lt_of_le hz2 hle) (by omega)).trans (hag z hz1 hz2)

private theorem keep_of_avoid {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hA : AvoidRegs [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF] code = true) :
    Keep c (execs code c) := fun i hi =>
  execs_avoidRegs [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF] code c hA i (by
    fin_cases i <;> simp_all [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF])

/-- **`rSpqrOk = 0` specification of `spqrSplitOut`**: writes `mem[fp + dst] = 0`
(`Repr … (.opt spqrStatePartsT) none`) in `≤ 10` steps with `+0` heap growth, for **any**
`rHpBase : Fin numRegs`. -/
theorem spqrSplitOut_none_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (rHpBase : Fin numRegs) (dst oOut hb0 fp hp q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut))
    (_hdst : fp + dst < hp) (hfDst : Fits w (fp + dst)) :
    ∃ g, DetB (spec := spec) w M p oOut spqrSplitOutLen
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rSpqrOk = 0 ∧
        ∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a)
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) none (c'.data.mem (fp + dst)))
      10 := by
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := oOut + 2) hb
  have hPre : ∃ g, DetB (spec := spec) w M p oOut 2
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rSpqrOk = 0 ∧ ∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a) g
      (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs rSpqrOk = 0 ∧ c1.data.regs u4 = 1 ∧
        ∀ a, a < hp → a ≠ fp + dst → c1.data.mem a = m0 a) 2 := by
    det_blk hbPre [rSpqrOk]
  have hNoneBlk : ∃ g, DetB (spec := spec) w M p (oOut + 3) 4
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        ∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) none (c'.data.mem (fp + dst))) 4 := by
    have hbE := ite_else_blk hbIte
    det_blk hbE [spqrOutNone]
    show (execs (spqrOutNone dst) _).data.mem (fp + dst) = 0
    det_simp [spqrOutNone, *]
  have hIte : ∃ g, DetB (spec := spec) w M p (oOut + 2) 2569
      (fun c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs rSpqrOk = 0 ∧ c1.data.regs u4 = 1 ∧
        ∀ a, a < hp → a ≠ fp + dst → c1.data.mem a = m0 a) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) none (c'.data.mem (fp + dst))) 6 :=
    ite_false_ex (.eq rSpqrOk u4) (spqrOutNone dst) (spqrOutSome w dst (oOut + 8))
      (oOut + 2) hbIte (fun _ _ h => h) hNoneBlk
      (fun c _ ⟨_, _, _, hok, hu4, _⟩ => by simp [condHolds, hok, hu4])
      (fun _ _ ⟨hq, hfp, hhp, _, _, hlow⟩ => ⟨hq, hfp, hhp, hlow⟩)
      (hoE := rfl) (hle := rfl) (hL := by simp only [spqrOutNone_length, spqrOutSome_length])
  exact seq_ex (l := spqrSplitOutLen) hPre hIte (hl := by unfold spqrSplitOutLen; omega)

/-- Shared memory/register invariant across `spqrOutSome`:
- `xF = hp + 128` (base of 32 scratch words `[hp + 128, hp + 160)`),
- `mem[hp + 128 + sRes] = hpDyn` (`sRes = 31`),
- `mem[hpDyn] = hpDyn + 1` and `mem[hpDyn + 2] = hpDyn + 3` (5-word output spine at `hpDyn..hpDyn+4`),
- `[0, hp + 128)` (frame, input `bs` blob, and parser slots `0..103`) and `[hp + 256, hpDyn)`
  (reverse `SliceChain`s) are untouched since entry `m_in`. -/
@[expose] def OutInv (fp hp hpDyn q0 : Nat) (m_in : Nat → Nat) (hp_cur : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  c.data.regs regFp = fp ∧
  c.data.regs regHp = hp_cur ∧
  c.data.regs xF = hp + 128 ∧
  hp + 256 ≤ hpDyn ∧
  hpDyn + 5 ≤ hp_cur ∧
  c.data.mem (hp + 128 + sRes) = hpDyn ∧
  c.data.mem hpDyn = hpDyn + 1 ∧
  c.data.mem (hpDyn + 2) = hpDyn + 3 ∧
  (∀ z, z < hp + 128 → c.data.mem z = m_in z) ∧
  (∀ z, hp + 256 ≤ z → z < hpDyn → c.data.mem z = m_in z)

/-- Bit-stream register invariant (`xW = w`, `xMask = 2^w - 1`, `xB = 511`). -/
@[expose] def BitRegs (w : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511

local macro_rules
  | `(tactic| det_frame) => `(tactic| first
      | exact outInv_regOnly (by assumption) (by first | rfl | decide)
      | exact bitRegs_avoid (by assumption) (by first | rfl | decide))

private theorem ldSlotLo_det (o k : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldSlotLo k d))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hk : k ≤ 64) (hd_ne : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xF ∧ d ≠ u4 ∧ d ≠ u5)
    (hfh : Fits w hp_cur) :
    DetB (spec := spec) w M p o 5 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (ldSlotLo k d))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = m_in (hp + k) ∧
        ∀ r : Fin numRegs, r ≠ d → r ≠ u4 → r ≠ u5 → c'.data.regs r = c.data.regs r) 5 := by
  have haddr : hp + 128 - 64 - (64 - k) = hp + k := by omega
  det_blk hb [ldSlotLo, haddr] unfolding [OutInv]

private theorem initSome_det (o : Nat) (hb : BlockAt p o initSomeCode)
    (fp hp hpDyn q0 : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hhd : hp + 256 ≤ hpDyn) (hfh : Fits w (hpDyn + 5)) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs xF = hp ∧ c.data.mem = m_in) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in (hpDyn + 5) c') 16 := by
  det_blk hb [initSomeCode, stScr, sRes] unfolding [OutInv]

private theorem finishOut_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (dst o : Nat) (hb : BlockAt p o (finishOutCode dst))
    (hb0 fp hp hpDyn hp_end q0 : Nat) (m0 m_in : Nat → Nat)
    (v1Opt : Option Bytes) (vnOpt : Option (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (chOpt : Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hw : 64 ≤ w) (hhb0 : hb0 ≤ hp) (hdst : fp + dst < hp)
    (hfDst : Fits w (fp + dst)) (hfh : Fits w hpDyn)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a) :
    ∃ g, DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_end c ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp_end c.data.mem
          (.opt (B 32)) v1Opt (c.data.mem (hpDyn + 1)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp_end c.data.mem
          (.opt spqrVnT) vnOpt (c.data.mem (hpDyn + 3)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp_end c.data.mem
          (.opt spqrChainT) chOpt (c.data.mem (hpDyn + 4))) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp_end ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (v1Opt, (vnOpt, chOpt)))
          (c'.data.mem (fp + dst))) 6 := by
  det_blk hb [finishOutCode, ldScr, sRes, hlow0] unfolding [OutInv]
  rename_i c _ _ hV1 hVn hCh _ _ _ _ _ _ _ hm0 hm2 _ _
  set c' := execs (finishOutCode dst) c
  have hmem_upd : ∀ z, z ≠ fp + dst → c'.data.mem z = c.data.mem z := fun z hne => by
    det_simp [c', finishOutCode, ldScr, sRes, *]
  have hmdst : c'.data.mem (fp + dst) = hpDyn := by det_simp [c', finishOutCode, ldScr, sRes, *]
  have hhp' : c'.data.regs regHp = hp_end := by det_simp [c', finishOutCode, ldScr, sRes, *]
  rw [hhp', hmdst]
  have hag : AgreeOn (hpDyn + 5) hp_end c.data.mem c'.data.mem := fun z hz1 _ => hmem_upd z (by omega)
  have liftR : ∀ {t : Ty (atomicSig ℓ Pt)} {val : t.denote} {off : Nat}, off < 5 →
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp_end c.data.mem t val
        (c.data.mem (hpDyn + off)) →
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hpDyn hp_end c'.data.mem t val
        (c'.data.mem (hpDyn + off)) := fun {t val off} hoff hR => by
    rw [hmem_upd (hpDyn + off) (by omega)]
    exact Repr_mono_hb (by omega : hpDyn ≤ hpDyn + 5) t val _
      (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag t val _ hR)
  have hP2 := repr_prod_mk (liftR (off := 3) (by omega) hVn) (liftR (off := 4) (by omega) hCh)
    rfl rfl (by omega) (by omega) (by omega)
  have hP1 := repr_prod_mk (liftR (off := 1) (by omega) hV1) hP2 rfl
    (by rw [hmem_upd (hpDyn + 2) (by omega), hm2]) (by omega) (by omega) (by omega)
  exact Repr_mono_hb (by omega : hb0 ≤ hpDyn) (.opt spqrStatePartsT) _ hpDyn
    (repr_some_mk hP1 (by rw [hmem_upd hpDyn (by omega), hm0]) (by omega) le_rfl (by omega))

private theorem initBitRegs_det (o : Nat) (hb : BlockAt p o (initBitRegsCode w))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 9 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (initBitRegsCode w))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ BitRegs w c' ∧
        c'.data.mem = c.data.mem) 9 := by
  have hw1 : 1 ≤ w := by omega
  det_blk hb [initBitRegsCode, shift_mask_full hw1] unfolding [OutInv, BitRegs]
  · exact shift_one_lt (by omega)
  · exact fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _)

private theorem allocWordBlob_det (o L val : Nat) (hb : BlockAt p o (allocWordBlobCode L))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hL : L ≤ 64) (hfh : Fits w (hp_cur + 2)) :
    DetB (spec := spec) w M p o 8
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.regs xA = val)
      (execs (allocWordBlobCode L))
      (fun c c' => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = hp_cur ∧ c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧
        ∀ z, z < hp_cur → c'.data.mem z = c.data.mem z) 8 := by
  det_blk hb [allocWordBlobCode, sRes] unfolding [OutInv, BitRegs]

private theorem allocClampedSlice_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (capVal o : Nat) (hb : BlockAt p o (allocClampedSliceCode capVal o))
    (bs : Bytes) (s : SliceRef) (hb0 fp dst hp hpDyn x q0 hp_cur : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hcap : capVal ≤ 64)
    (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1) (hval : s.Valid bs.length)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_cur + (9 * min s.len capVal) / w + 2)) :
    let k := min s.len capVal
    let hp_next := hp_cur + (9 * k) / w + 2
    ∀ m_pre : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 61
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.regs xS = s.pos ∧ c.data.regs xE = s.len ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = hp_cur ∧
        (∀ z, z < hp_cur → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
          (B 32) ((s.bytes bs).take capVal) hp_cur)
      (capVal * 38 + 25) := by
  intro k hp_next m_pre
  have hk_div0 : 0 ≤ (9 * k) / w := Nat.zero_le _
  have hk_div_le : (9 * k) / w ≤ 9 * k := Nat.div_le_self _ _
  change Fits w (hp_cur + (9 * k) / w + 2) at hfh
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  unfold SliceRef.Valid at hval
  have hk_le_len : k ≤ s.len := Nat.min_le_left _ _
  have hk_le_cap : k ≤ capVal := Nat.min_le_right _ _
  obtain ⟨rCl2, hbClose⟩ := blk_split (oB := o + 54) hb
  obtain ⟨rCl1, hbCopy⟩ := blk_split (oB := o + 16) rCl2
  obtain ⟨hbLd, hbPrep⟩ := blk_split (oB := o + 5) rCl1
  let slice := (bs.drop s.pos).take k
  have hsl_eq : (s.bytes bs).take capVal = slice := sliceRef_bytes_take bs capVal
  have hsl_len : slice.length = k := by
    dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
  have hsrc_lt_hp : ∀ i, i < 9 * s.pos + 9 * k → x + 1 + i / w < hp := fun i hi => by
    have hbl : (BitCodec.encode bs).length = 9 * bs.length + 1 := enc_len bs
    have hdiv : i / w < wordsFor w (BitCodec.encode bs).length := div_lt_wordsFor hw0 (by rw [hbl]; omega)
    have hbw := hBlob.2.2.1; generalize i / w = q at hdiv ⊢; omega
  by_cases hM : (∀ z, z < hp + 128 → m_pre z = m_in z) ∧ m_pre (hp + 128 + sRes) = hpDyn ∧
      m_pre hpDyn = hpDyn + 1 ∧ m_pre (hpDyn + 2) = hpDyn + 3 ∧
      (∀ z, hp + 256 ≤ z → z < hpDyn → m_pre z = m_in z) ∧ hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_cur
  swap
  · exact detVacEx fun _ ⟨⟨_, _, _, _, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩, _, _, _, hm⟩ =>
      hM ⟨hm ▸ hlo, hm ▸ hsR, hm ▸ hm0, hm ▸ hm2, hm ▸ hch, hhd, hcur⟩
  obtain ⟨hlo_p, hsR_p, hm0_p, hm2_p, hch_p, hhd_p, hcur_p⟩ := hM
  let m_mid := Function.update m_pre (hp_cur + 1) 0
  let rs0 : Fin numRegs → Nat := fun r =>
    if r = regFp then fp else if r = regHp then hp_cur else if r = xW then w
    else if r = xMask then 2 ^ w - 1 else if r = xA then x + 1 else if r = xD then hp_cur + 1
    else if r = xE then 9 * s.pos + 9 * k else if r = xB then 511
    else if r = xF then hp + 128 else 0
  have h1 : ∃ g, DetB (spec := spec) w M p o 16
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.regs xS = s.pos ∧ c.data.regs xE = s.len ∧ c.data.mem = m_pre) g
      (fun _ c1 => CopyInv w (x + 1) (hp_cur + 1) (9 * s.pos) 0 k m_mid rs0 q0 k c1) 16 := by
    have dLd := ldSlotLo_det (spec := spec) (M := M) o 0 xA hbLd fp hp hpDyn q0 hp_cur m_in hw
      (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩ (fits_mono hfh (by omega))
    have hk_eq : s.len - (s.len - capVal) = k := by dsimp only [k]; omega
    have dPr : ∃ g, DetB (spec := spec) w M p (o + 5) 11
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
          c.data.regs xA = x + 1 ∧ c.data.regs xS = s.pos ∧ c.data.regs xE = s.len ∧
          c.data.mem = m_pre) g
        (fun _ c1 => CopyInv w (x + 1) (hp_cur + 1) (9 * s.pos) 0 k m_mid rs0 q0 k c1) 11 := by
      let clPrep : List (RAMInstr numRegs) :=
        [.const u1 capVal, .bin .sub u2 xE u1, .bin .sub u3 xE u2,
         .const u4 9, .bin .mul xS xS u4, .bin .mul u3 u3 u4, .bin .add xE xS u3,
         .const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP]
      refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) clPrep (o + 5) hbPrep).mono'
        (fun c ⟨⟨_, _, hhp, _⟩, _, _, hxS, hxE, _⟩ => by
          det_simp [clPrep, hhp, hxS, hxE, hk_eq]; and_intros <;> fits_close)
        (fun c _ ⟨⟨hq, hfp, hhp, hxF, _⟩, ⟨hW, hM', hB⟩, hxA, hxS, hxE, hm⟩ _ => ?_) le_rfl⟩
      have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xA, xB, xF] clPrep c (by rfl)
      have hD' : (execs clPrep c).data.regs xD = hp_cur + 1 := by det_simp [clPrep, hhp]
      have hE' : (execs clPrep c).data.regs xE = 9 * s.pos + 9 * k := by det_simp [clPrep, hxS, hxE, hk_eq]; omega
      have hS' : (execs clPrep c).data.regs xS = 9 * s.pos := by det_simp [clPrep, hxS]; omega
      have hP' : (execs clPrep c).data.regs xP = 0 := by det_simp [clPrep]
      have hmem' : (execs clPrep c).data.mem = m_mid := by det_simp [clPrep, m_mid, hhp, hm]
      refine ⟨le_rfl, by simp [execs_queries, hq],
        (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM',
        (hav xA (by decide)).trans hxA, hD', hE', (hav xB (by decide)).trans hB,
        by rw [hS']; omega, by rw [hP']; omega, ?_,
        fun z _ => congrFun hmem' z, fun _ hi => by omega, fun _ ht => by simp at ht,
        by rw [hmem']; simp [m_mid]⟩
      intro r hr hneS hneP
      rcases (show r = regFp ∨ r = regHp ∨ r = xW ∨ r = xMask ∨ r = xD ∨ r = xP ∨ r = xA ∨ r = xS ∨
          r = xE ∨ r = xB ∨ r = xF by
          rcases r with ⟨rv, hrv⟩; dsimp only at hr
          rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 ∨ rv = 7 ∨
              rv = 8 ∨ rv = 9 ∨ rv = 10 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [Fin.ext_iff]; decide)) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hav regFp (by decide)).trans hfp
      · exact (hav regHp (by decide)).trans hhp
      · exact (hav xW (by decide)).trans hW
      · exact (hav xMask (by decide)).trans hM'
      · exact hD'
      · exact absurd rfl hneP
      · exact (hav xA (by decide)).trans hxA
      · exact absurd rfl hneS
      · exact hE'
      · exact (hav xB (by decide)).trans hB
      · exact (hav xF (by decide)).trans hxF
    exact seq_ex (lift_ex dLd (fun _ h => h.1)
      (fun _ c1 ⟨_, hB', hxS, hxE, hm⟩ ⟨hI', hmem', hxA', hregs⟩ =>
        ⟪hI', bitRegs_of_eq hB' (hregs xW (by decide) (by decide) (by decide))
            (hregs xMask (by decide) (by decide) (by decide))
            (hregs xB (by decide) (by decide) (by decide)),
          hxA'.trans (by simpa using hs0),
          (hregs xS (by decide) (by decide) (by decide)).trans hxS,
          (hregs xE (by decide) (by decide) (by decide)).trans hxE, hmem'.trans hm⟫)) dPr
  have hfa : Fits w (x + 1 + (9 * s.pos + 9 * k) / w + 1) := by
    by_cases hzero : 9 * s.pos + 9 * k = 0
    · rw [hzero, Nat.zero_div]; have := hBlob.2.2.1; exact fits_mono hfh (by omega)
    · have hlt := hsrc_lt_hp (9 * s.pos + 9 * k - 1) (by omega)
      have hle_q : (9 * s.pos + 9 * k) / w ≤ (9 * s.pos + 9 * k - 1) / w + 1 := by
        by_contra hgt
        have hmul := Nat.mul_le_mul_left w (show (9 * s.pos + 9 * k - 1) / w + 2 ≤ (9 * s.pos + 9 * k) / w by omega)
        have hA := Nat.div_add_mod (9 * s.pos + 9 * k) w
        have hB := Nat.div_add_mod (9 * s.pos + 9 * k - 1) w
        have hrB := Nat.mod_lt (9 * s.pos + 9 * k - 1) hw0
        rw [Nat.mul_add, Nat.mul_two] at hmul; omega
      exact fits_mono hfh (by generalize (9 * s.pos + 9 * k - 1) / w = q at hlt hle_q; omega)
  have h2 := copyLoop_det (spec := spec) (M := M) (o + 16) hbCopy (x + 1) (hp_cur + 1)
    (9 * s.pos) 0 k m_mid rs0 q0 hw16 (fits_mono hfBs (by omega)) hfa
    (fits_two_pow_le hw16 (by omega)) (fits_mono hfh (by simp only [Nat.zero_add]; omega))
    (fun i hi => lt_of_lt_of_le (hsrc_lt_hp i hi) (by omega))
  have h3 : ∃ g, DetB (spec := spec) w M p (o + 54) 7
      (CopyInv w (x + 1) (hp_cur + 1) (9 * s.pos) 0 k m_mid rs0 q0 0) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = hp_cur ∧ (∀ z, z < hp_cur → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
          (B 32) ((s.bytes bs).take capVal) hp_cur) 7 := by
    refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) closeBytesBlobCode (o + 54)
      hbClose).mono'
      (fun c hI => by
        obtain ⟨-, -, hW, -, -, hD, -, -, -, hP, -⟩ := hI
        simp only [Nat.sub_zero, Nat.zero_add] at hP
        det_simp [closeBytesBlobCode, hW, hD, hP]
        and_intros <;> fits_close)
      (fun c _ hI _ => ?_) le_rfl⟩
    obtain ⟨-, hq, hW, hM', -, hD, -, hB, -, hP, hrs, hlow_d, -, hcopy, hinv⟩ := hI
    simp only [Nat.sub_zero, Nat.zero_add] at hP hcopy hinv
    set c' := execs closeBytesBlobCode c
    have hfp_c : c.data.regs regFp = fp := hrs regFp (by decide) (by decide) (by decide)
    have hxF_c : c.data.regs xF = hp + 128 := hrs xF (by decide) (by decide) (by decide)
    have hmem_c' : c'.data.mem = Function.update c.data.mem hp_cur (9 * k + 1) := by
      det_simp [c', closeBytesBlobCode, hD, hP]; rw [show hp_cur + 1 - 1 = hp_cur by omega]
    have hkeep_pre : ∀ z, z < hp_cur → c'.data.mem z = m_pre z := fun z hz => by
      rw [hmem_c', Function.update_of_ne (by omega), hlow_d z (by omega)]
      exact Function.update_of_ne (by omega) 0 m_pre
    have hhp_c' : c'.data.regs regHp = hp_next := by
      det_simp [c', hp_next, closeBytesBlobCode, hD, hP, hW]; generalize (9 * k) / w = q; omega
    refine ⟨⟨by simp [c', closeBytesBlobCode, execs_queries, hq],
      by det_simp [c', closeBytesBlobCode, hfp_c], hhp_c',
      by det_simp [c', closeBytesBlobCode, hxF_c], hhd_p, by dsimp only [hp_next]; omega,
      (hkeep_pre _ (by unfold sRes; omega)).trans hsR_p, (hkeep_pre _ (by omega)).trans hm0_p,
      (hkeep_pre _ (by omega)).trans hm2_p, fun z hz => (hkeep_pre z (by omega)).trans (hlo_p z hz),
      fun z hz1 hz2 => (hkeep_pre z (by omega)).trans (hch_p z hz1 hz2)⟩,
      bitRegs_avoid ⟨hW, hM', hB⟩ (by decide),
      by det_simp [c', closeBytesBlobCode, hD]; omega, hkeep_pre, ?_⟩
    rw [hsl_eq]
    apply bytes_repr slice (by omega) (by rw [hsl_len]; exact fits_two_pow_le hw16 (by omega))
    have hLb : (BitCodec.encode slice).length = 9 * k + 1 := by rw [enc_len, hsl_len]
    have hwf : wordsFor w (BitCodec.encode slice).length = (9 * k) / w + 1 := by
      rw [hLb, wordsFor_eq hw0 (by omega)]; simp
    refine ⟨by rw [hmem_c', Function.update_self, hLb], le_rfl,
      by rw [hwf]; dsimp only [hp_next]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi
    have hgd : (BitCodec.encode slice)[i]'(by rw [hLb]; exact hi) =
        (BitCodec.encode slice).getD i false := by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLb]; exact hi)]
    have hsb_upd : sb w c'.data.mem (hp_cur + 1) i = sb w c.data.mem (hp_cur + 1) i := by
      unfold sb; rw [hmem_c', Function.update_of_ne (by generalize i / w = q; omega)]
    rw [hsb_upd, hgd]
    by_cases hi9 : i < 9 * k
    · rw [hcopy i hi9]
      have hsbm : sb w m_mid (x + 1) (9 * s.pos + i) = sb w m0 (x + 1) (9 * s.pos + i) := by
        unfold sb
        have hlt_hp := hsrc_lt_hp (9 * s.pos + i) (by omega)
        have hge_hb0 : hb0 ≤ x + 1 + (9 * s.pos + i) / w := by
          have := hBlob.2.1; generalize (9 * s.pos + i) / w = q; omega
        dsimp only [m_mid]; rw [Function.update_of_ne (by omega), hlo_p _ (by omega), hlow0 _ hlt_hp (by omega)]
      rw [hsbm, sb_slice_eq hw0 hBlob (by rw [hsl_len]; omega)
        (by dsimp only [slice]; rw [hsl_len]) (by rw [hsl_len]; exact hi9)]
    · obtain rfl : i = 9 * k := by omega
      rw [show 9 * k = 9 * slice.length by rw [hsl_len], enc_gD_last slice]
      unfold sb; rw [hsl_len]; exact testBit_false_of_lt_pow hinv le_rfl
  exact seq_ex (seq_ex (t := k * 38 + 17) h1 h2) h3
    (ht := by have := Nat.mul_le_mul_right 38 hk_le_cap; omega)

/-! #### Reusable allocator & spine micro-templates (shared by `buildOptParams`, `buildOptVn`, `buildOptDir`, `buildOptCh`) -/

/-- `ldSlotLo slot xA +++ allocWordBlobCode L` (13 instrs): allocates a 2-word `L`-bit blob at `hp_cur`. -/
private theorem allocSlotWordNoSt_det (o slot L val : Nat)
    (hb : BlockAt p o (ldSlotLo slot xA +++ allocWordBlobCode L))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hslot : slot ≤ 64) (hL : L ≤ 64) (hms : m_in (hp + slot) = val) (hfh : Fits w (hp_cur + 2)) :
    ∃ g, DetB (spec := spec) w M p o 13
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c) g
      (fun c c' => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = hp_cur ∧ c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧
        ∀ z, z < hp_cur → c'.data.mem z = c.data.mem z) 13 := by
  have haddr : hp + 128 - 64 - (64 - slot) = hp + slot := by omega
  det_blk hb [ldSlotLo, allocWordBlobCode, sRes, haddr, hms] unfolding [OutInv, BitRegs]

/-- `ldSlotLo slot xA +++ allocWordBlobCode L +++ stScr sDst u2` (16 instrs): allocates a 2-word
`L`-bit blob at `hp_cur` and saves its pointer into scratch `sDst`. -/
private theorem allocSlotWord_det (o slot L sDst val : Nat)
    (hb : BlockAt p o (ldSlotLo slot xA +++ allocWordBlobCode L +++ stScr sDst u2))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hslot : slot ≤ 64) (hL : L ≤ 64) (hsDst : sDst < 31)
    (hms : m_in (hp + slot) = val) (hfh : Fits w (hp_cur + 2)) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c) g
      (fun c c' => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c' ∧ BitRegs w c' ∧
        c'.data.mem (hp + 128 + sDst) = hp_cur ∧
        c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧
        ∀ z, z < hp_cur → z ≠ hp + 128 + sDst → c'.data.mem z = c.data.mem z) 16 := by
  have haddr : hp + 128 - 64 - (64 - slot) = hp + slot := by omega
  det_blk hb [ldSlotLo, allocWordBlobCode, stScr, sRes, haddr, hms] unfolding [OutInv, BitRegs]

/-- `initBitRegsCode w +++ ldSlotLo slot xA +++ [.const u1 0]` (15 instrs): shared preamble of
`buildOptVn` and `buildOptCh`. -/
private theorem initPresCheck_det (o slot pres : Nat)
    (hb : BlockAt p o (initBitRegsCode w +++ ldSlotLo slot xA +++ [.const u1 0]))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hslot : slot ≤ 64) (hms : m_in (hp + slot) = pres) (hfh : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p o 15
      (OutInv fp hp hpDyn q0 m_in hp_cur) g
      (fun c c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem = c.data.mem ∧ c1.data.regs xA = pres ∧ c1.data.regs u1 = 0) 15 := by
  have hw1 : 1 ≤ w := by omega
  have haddr : hp + 128 - 64 - (64 - slot) = hp + slot := by omega
  det_blk hb [initBitRegsCode, ldSlotLo, shift_mask_full hw1, haddr, hms] unfolding [OutInv, BitRegs]
  · exact shift_one_lt (by omega)
  · exact fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _)

/-- `ldScr sRes rP +++ [.const u4 off, .bin .add rP rP u4, .const rZ 0, .store rP rZ]` (7 instrs):
writes `0` (`none`) into `mem[hpDyn + off]` for `off ∈ {1, 3, 4}`, `(rP, rZ) ∈ {(u1, u2), (u2, u1)}`. -/
private theorem writeResNone_det (o off : Nat) (rP rZ : Fin numRegs)
    (hb : BlockAt p o (ldScr sRes rP +++ [.const u4 off, .bin .add rP rP u4, .const rZ 0, .store rP rZ]))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hoff : off = 1 ∨ off = 3 ∨ off = 4)
    (hr : (rP = u1 ∧ rZ = u2) ∨ (rP = u2 ∧ rZ = u1)) (hfh : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p o 7
      (OutInv fp hp hpDyn q0 m_in hp_cur) g
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hpDyn + off) = 0 ∧
        ∀ z, z ≠ hpDyn + off → c'.data.mem z = c.data.mem z) 7 := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hoff with rfl | rfl | rfl <;> det_blk hb [ldScr, sRes] unfolding [OutInv]

/-- `ldSlotLo sPos xS +++ ldSlotLo sLen xE +++ allocClampedSliceCode capVal (o+10) +++ stScr sDst u2`
(74 instrs): allocates a clamped slice blob at `hp_cur` and stores its pointer in scratch `sDst`. -/
private theorem allocSlotSlice_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (sPos sLen capVal sDst o : Nat)
    (hb : BlockAt p o (ldSlotLo sPos xS +++ (ldSlotLo sLen xE +++
      (allocClampedSliceCode capVal (o + 10) +++ stScr sDst u2))))
    (bs : Bytes) (s : SliceRef) (hb0 fp dst hp hpDyn x q0 hp_cur : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hsPos : sPos ≤ 64) (hsLen : sLen ≤ 64) (hcap : capVal ≤ 64) (hsDst : sDst < 31)
    (hdst_hb0 : fp + dst < hb0) (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hs0 : m_in hp = x + 1)
    (hmPos : m_in (hp + sPos) = s.pos) (hmLen : m_in (hp + sLen) = s.len)
    (hval : s.Valid bs.length) (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_cur + (9 * min s.len capVal) / w + 2)) :
    let hp_next := hp_cur + (9 * min s.len capVal) / w + 2
    ∀ m_pre : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 74
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
        c'.data.mem (hp + 128 + sDst) = hp_cur ∧
        (∀ z, z < hp_cur → z ≠ hp + 128 + sDst → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
          (B 32) ((s.bytes bs).take capVal) hp_cur)
      (capVal * 38 + 38) := by
  intro hp_next m_pre
  by_cases hbd : hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_cur
  swap
  · exact detVacEx fun _ ⟨hI, _, _⟩ => hbd ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  obtain ⟨hhd, hcur⟩ := hbd
  obtain ⟨hbPL, r2⟩ := blk_split (oB := o + 10)
    (by simpa only [List.append_assoc] using hb :
      BlockAt p o ((ldSlotLo sPos xS +++ ldSlotLo sLen xE) +++
        (allocClampedSliceCode capVal (o + 10) +++ stScr sDst u2)))
    (ho := by simp only [List.length_append, ldSlotLo_length])
  obtain ⟨hbSl, hbSt⟩ := blk_split (oB := o + 71) r2
  have dPL : DetB (spec := spec) w M p o 10
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c)
      (execs (ldSlotLo sPos xS +++ ldSlotLo sLen xE))
      (fun c c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem = c.data.mem ∧ c1.data.regs xS = s.pos ∧ c1.data.regs xE = s.len) 10 := by
    have hfh0 : Fits w hp_cur := fits_mono hfh (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have ha1 : hp + 128 - 64 - (64 - sPos) = hp + sPos := by omega
    have ha2 : hp + 128 - 64 - (64 - sLen) = hp + sLen := by omega
    det_blk hbPL [ldSlotLo, ha1, ha2, hmPos, hmLen] unfolding [OutInv, BitRegs]
  have hPL : ∃ g, DetB (spec := spec) w M p o 10
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = s.pos ∧ c1.data.regs xE = s.len ∧ c1.data.mem = m_pre) 10 :=
    lift_ex dPL (fun _ h => ⟨h.1, h.2.1⟩)
      (fun _ _ ⟨_, _, hm⟩ ⟨hI, hB, hmem, hxS, hxE⟩ => ⟪hI, hB, hxS, hxE, hmem.trans hm⟫)
  have dSl := allocClampedSlice_det (spec := spec) (M := M) ℓ Pt capVal (o + 10) hbSl bs s
    hb0 fp dst hp hpDyn x q0 hp_cur m0 m_in hw hcap hdst_hb0 hlow0 hBlob hs0 hval hfBs hfh m_pre
  have dSt := stScr_det (spec := spec) (M := M) (o + 71) sDst u2 hbSt fp hp hpDyn q0 hp_next
    m_in hw hsDst (by decide) hfh
  refine seq_ex hPL (seq_ex dSl (lift_ex dSt (fun _ h => h.1)
    (fun _ _ ⟨_, hB, hu2, hkeep, hR⟩ ⟨hI', hmem, hregs⟩ =>
      ⟪hI', bitRegs_of_eq hB (hregs xW (by decide)) (hregs xMask (by decide)) (hregs xB (by decide)),
       upd_self_eq hmem hu2,
       fun z hz hne => upd_ne_eq hmem hne (hkeep z hz),
       repr_upd_outside hmem (.inl (by omega)) (B 32) _ hp_cur hR⟫)))

private theorem buildOptParams_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (slotPres o : Nat) (hb : BlockAt p o (buildOptParamsCode slotPres o))
    (cpPres : Nat) (cp : FlatParams)
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hs : slotPres + 2 ≤ 64)
    (hcp01 : cpPres ≤ 1) (hcpV : cp.Valid)
    (hms0 : m_in (hp + slotPres) = cpPres)
    (hms1 : m_in (hp + (slotPres + 1)) = cp.maxJump)
    (hms2 : m_in (hp + (slotPres + 2)) = cp.maxOoo)
    (hfh : Fits w (hp_cur + 7)) :
    let hp_next := hp_cur + if cpPres = 1 then 7 else 0
    let optV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote :=
      (if cpPres = 1 then some cp.toPB else none).map spqrParamsToV
    ∀ m_pre : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 52
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
        (∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
          (.opt spqrParamsT) optV (c'.data.regs u2))
      55 := by
  intro hp_next optV m_pre
  obtain ⟨hJ_lt, hO_lt⟩ := hcpV
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 6)
    (by simpa only [buildOptParamsCode, List.append_assoc] using hb :
      BlockAt p o ((ldSlotLo slotPres xA +++ [.const u1 0]) +++
        iteCode (.eq xA u1)
          (ldSlotLo (slotPres + 1) xA +++ allocWordBlobCode 32 +++ stScr sTmp3 u2 +++
           ldSlotLo (slotPres + 2) xA +++ allocWordBlobCode 32 +++
           ldScr sTmp3 u1 +++
           [.copy u3 regHp, .const u4 1, .bin .add u4 u3 u4, .store u3 u4,
            .store u4 u1, .const u5 1, .bin .add u4 u4 u5, .store u4 u2,
            .const u5 3, .bin .add regHp regHp u5, .copy u2 u3])
          [.const u2 0] (o + 6)))
  have dPre : DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c)
      (execs (ldSlotLo slotPres xA +++ [.const u1 0]))
      (fun c c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧ c1.data.mem = c.data.mem ∧
        c1.data.regs xA = cpPres ∧ c1.data.regs u1 = 0) 6 := by
    have ha : hp + 128 - 64 - (64 - slotPres) = hp + slotPres := by omega
    det_blk hbPre [ldSlotLo, ha, hms0] unfolding [OutInv, BitRegs]
  have hPre : ∃ g, DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = cpPres ∧ c1.data.regs u1 = 0) 6 :=
    lift_ex dPre (fun _ h => ⟨h.1, h.2.1⟩)
      (fun _ _ ⟨_, _, hm⟩ ⟨hI, hB, hmem, hxA, hu1⟩ => ⟪hI, hB, hmem.trans hm, hxA, hu1⟫)
  rcases (show cpPres = 0 ∨ cpPres = 1 by omega) with rfl | rfl
  · have hThen : ∃ g, DetB (spec := spec) w M p (o + 51) 1
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
          (∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c'.data.mem z = m_pre z) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
            (.opt spqrParamsT) optV (c'.data.regs u2)) 1 := by
      have hp_eq : hp_next = hp_cur := by simp [hp_next]
      have hopt_eq : optV = none := by simp [optV]
      rw [hp_eq, hopt_eq]
      have hbT := ite_then_blk hbIte
      det_blk hbT [] unfolding [OutInv, BitRegs]
      show (execs [.const u2 0] _).data.regs u2 = 0; det_simp []
    exact seq_ex hPre (iteTrue hbIte hThen
      (fun c _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1])
      (fun _ _ ⟨hI, hB, hm, _, _⟩ => ⟨hI, hB, hm⟩))
  · have hbElse := ite_else_blk hbIte
    obtain ⟨rE2, hbTail⟩ := blk_split (oB := o + 36) (by simpa only [List.append_assoc] using hbElse :
      BlockAt p (o + 7)
        (((ldSlotLo (slotPres + 1) xA +++ allocWordBlobCode 32 +++ stScr sTmp3 u2) +++
          (ldSlotLo (slotPres + 2) xA +++ allocWordBlobCode 32)) +++
         (ldScr sTmp3 u1 +++ [.copy u3 regHp, .const u4 1, .bin .add u4 u3 u4, .store u3 u4,
           .store u4 u1, .const u5 1, .bin .add u4 u4 u5, .store u4 u2,
           .const u5 3, .bin .add regHp regHp u5, .copy u2 u3])))
    obtain ⟨hb1, hb2⟩ := blk_split (oB := o + 23) rE2
    have hp_eq : hp_next = hp_cur + 7 := by simp [hp_next]
    have hopt_eq : optV = some (BitVec.ofNat 32 cp.maxJump, BitVec.ofNat 32 cp.maxOoo) := by
      simp [optV, FlatParams.toPB, spqrParamsToV]
    obtain ⟨g1, d1⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 7) (slotPres + 1) 32 sTmp3
      cp.maxJump hb1 fp hp hpDyn q0 hp_cur m_in hw (by omega) (by decide) (by decide) hms1
      (fits_mono hfh (by omega))
    obtain ⟨g2, d2⟩ := allocSlotWordNoSt_det (spec := spec) (M := M) (o + 23) (slotPres + 2) 32
      cp.maxOoo hb2 fp hp hpDyn q0 (hp_cur + 2) m_in hw (by omega) (by decide) hms2
      (fits_mono hfh (by omega))
    have s12 : ∃ g, DetB (spec := spec) w M p (o + 7) 29
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
        (fun _ c3 => OutInv fp hp hpDyn q0 m_in (hp_cur + 4) c3 ∧ BitRegs w c3 ∧
          c3.data.regs u2 = hp_cur + 2 ∧ c3.data.mem (hp + 128 + sTmp3) = hp_cur ∧
          c3.data.mem hp_cur = 32 ∧ c3.data.mem (hp_cur + 1) = cp.maxJump ∧
          c3.data.mem (hp_cur + 2) = 32 ∧ c3.data.mem (hp_cur + 3) = cp.maxOoo ∧
          ∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c3.data.mem z = m_pre z) 29 :=
      seq_ex
        (Mid := fun c2 => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c2 ∧ BitRegs w c2 ∧
          c2.data.mem (hp + 128 + sTmp3) = hp_cur ∧ c2.data.mem hp_cur = 32 ∧
          c2.data.mem (hp_cur + 1) = cp.maxJump ∧
          ∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c2.data.mem z = m_pre z)
        (lift_ex d1 (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩)
          (fun _ _ ⟨_, _, hm⟩ ⟨hI, hB, hs3, hm0, hm1, hk⟩ =>
            ⟪hI, hB, hs3, hm0, hm1, fun z hz hne => (hk z hz hne).trans (congrFun hm z)⟫))
        (lift_ex d2 (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩)
          (fun _ _ ⟨hI0, _, hs3, hm0, hm1, hk0⟩ ⟨hI, hB, hu2, hm2, hm3, hk⟩ =>
            have hhd := hI0.2.2.2.2.1; have hcur := hI0.2.2.2.2.2.1
            ⟪hI, hB, hu2, (hk _ (by unfold sTmp3; omega)).trans hs3,
             (hk _ (by omega)).trans hm0, (hk _ (by omega)).trans hm1, hm2, hm3,
             fun z hz hne => (hk z (by omega)).trans (hk0 z hz hne)⟫))
    have s3 : ∃ g, DetB (spec := spec) w M p (o + 36) 14
        (fun c3 => OutInv fp hp hpDyn q0 m_in (hp_cur + 4) c3 ∧ BitRegs w c3 ∧
          c3.data.regs u2 = hp_cur + 2 ∧ c3.data.mem (hp + 128 + sTmp3) = hp_cur ∧
          c3.data.mem hp_cur = 32 ∧ c3.data.mem (hp_cur + 1) = cp.maxJump ∧
          c3.data.mem (hp_cur + 2) = 32 ∧ c3.data.mem (hp_cur + 3) = cp.maxOoo ∧
          ∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c3.data.mem z = m_pre z) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
          (∀ z, z < hp_cur → z ≠ hp + 128 + sTmp3 → c'.data.mem z = m_pre z) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
            (.opt spqrParamsT) optV (c'.data.regs u2)) 14 := by
      rw [hp_eq, hopt_eq]
      det_blk hbTail [ldScr, sTmp3, sRes] unfolding [OutInv, BitRegs]
      rename_i c3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      set c' := execs _ c3
      have hu2' : c'.data.regs u2 = hp_cur + 4 := by det_simp [c', ldScr, sTmp3, *]
      have hkeep4 : ∀ z, z < hp_cur + 4 → c'.data.mem z = c3.data.mem z := fun z hz => by
        det_simp [c', ldScr, sTmp3, *]; simp (discharger := omega) only [ite_eq_right]
      rw [hu2']
      have hRJ := u32_repr (ℓ := ℓ) (Pt := Pt) hw c'.data.mem hp_cur (hp_cur + 7) hp_cur
        (BitVec.ofNat 32 cp.maxJump) (by omega) le_rfl (by omega)
        (by rwa [hkeep4 _ (by omega)])
        (by rwa [hkeep4 _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ_lt])
      have hRO := u32_repr (ℓ := ℓ) (Pt := Pt) hw c'.data.mem hp_cur (hp_cur + 7) (hp_cur + 2)
        (BitVec.ofNat 32 cp.maxOoo) (by omega) (by omega) (by omega)
        (by rwa [hkeep4 _ (by omega)])
        (by rwa [hkeep4 _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO_lt])
      have hm4 : c'.data.mem (hp_cur + 4) = hp_cur + 5 := by
        det_simp [c', ldScr, sTmp3, *]; simp (discharger := omega) only [ite_eq_right, ite_eq_left]
      have hm5 : c'.data.mem (hp_cur + 4 + 1) = hp_cur := by
        det_simp [c', ldScr, sTmp3, *]; simp (discharger := omega) only [ite_eq_right, ite_eq_left]
      have hm6 : c'.data.mem (hp_cur + 5 + 1) = hp_cur + 2 := by
        det_simp [c', ldScr, sTmp3, *]
      exact repr_some_mk (repr_prod_mk hRJ hRO hm5 hm6 (by omega) (by omega) (by omega))
        hm4 (by omega) (by omega) (by omega)
    exact seq_ex hPre (iteFalse hbIte
      (fun c pc' ⟨hI, hB, hk, hR⟩ => ⟨outInv_goto c pc' hI, bitRegs_goto c pc' hB, hk, hR⟩)
      (seq_ex s12 s3)
      (fun c _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1])
      (fun _ _ ⟨hI, hB, hm, _, _⟩ => ⟨hI, hB, hm⟩))

private def vnTailCode : List (RAMInstr numRegs) :=
  [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
  ldScr sTmp0 u4 +++
  [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4,
   .store u1 u4] +++
  ldScr sTmp1 u1 +++
  [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4,
   .store u1 u4] +++
  ldScr sTmp2 u1 +++
  [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
   .const u4 7, .bin .add regHp u3 u4] +++
  ldScr sRes u2 +++
  [.const u4 3, .bin .add u2 u2 u4, .store u2 u3]

private theorem vnTail_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oT : Nat) (hbTail : BlockAt p oT vnTailCode)
    (fp hp hpDyn q0 hp1 hp_a1 hp_a2 hp_a4 : Nat) (m_in m1 : Nat → Nat)
    (authBs : Bytes) (dirV minV : BitVec 32)
    (cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hw : 64 ≤ w) (hhp1_in : hpDyn + 5 ≤ hp1) (hle4 : hp1 ≤ hp_a4)
    (hbound : hp_a4 + 7 ≤ hp1 + 30) (hfit4 : Fits w (hp_a4 + 7)) :
    ∃ gT, DetB (spec := spec) w M p oT 37
      (fun cP => OutInv fp hp hpDyn q0 m_in hp_a4 cP ∧
        cP.data.mem (hp + 128 + sTmp0) = hp1 ∧
        cP.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
        cP.data.mem (hp + 128 + sTmp2) = hp_a2 ∧
        AgreeOn (hpDyn + 5) hp1 m1 cP.data.mem ∧
        cP.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem (B 32) authBs hp1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem U32 dirV hp_a1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem U32 minV hp_a2 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem
          (.opt spqrParamsT) cpOptV (cP.data.regs u2)) gT
      (fun _ c' => OutInv fp hp hpDyn q0 m_in (hp_a4 + 7) c' ∧
        hp1 ≤ hp_a4 + 7 ∧ hp_a4 + 7 ≤ hp1 + 30 ∧
        AgreeOn (hpDyn + 5) hp1 m1 c'.data.mem ∧
        c'.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) (hp_a4 + 7) c'.data.mem
          (.opt spqrVnT) (some (authBs, (dirV, (minV, cpOptV)))) (c'.data.mem (hpDyn + 3))) 37 := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) vnTailCode oT hbTail).mono'
    (fun cP ⟨⟨_, _, hhp, hxF, hhd, hcur, hsR, _⟩, _⟩ => by
      have hsR' : cP.data.mem (hp + 128 + 31) = hpDyn := hsR
      simp +decide only [vnTailCode, ldScr, sTmp0, sTmp1, sTmp2, sRes, List.cons_append,
        List.nil_append, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, reg_upd_apply, ite_true, ite_false, hhp, hxF, true_and, and_true]
      simp (discharger := omega) only [Function.update_of_ne, hsR']
      and_intros <;> fits_close)
    (fun cP _ ⟨hI, hsT0, hsT1, hsT2, hag, hm1', hRA, hRD, hRM, hRP⟩ _ => ?_) le_rfl⟩
  obtain ⟨hq, hfp, hhp, hxF, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩ := hI
  set c' := execs vnTailCode cP
  have hmem_vn : c'.data.mem =
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update
          (Function.update cP.data.mem hp_a4 (hp_a4 + 1)) (hp_a4 + 1) hp1)
          (hp_a4 + 2) (hp_a4 + 3)) (hp_a4 + 3) hp_a1)
        (hp_a4 + 4) (hp_a4 + 5)) (hp_a4 + 5) hp_a2)
      (hp_a4 + 6) (cP.data.regs u2)) (hpDyn + 3) hp_a4 := by
    simp +decide only [c', vnTailCode, ldScr, sTmp0, sTmp1, sTmp2, sRes, List.cons_append,
      List.nil_append, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      reg_upd_apply, ite_true, ite_false, hhp, hxF]
    simp (discharger := omega) only [Function.update_of_ne,
      (hsT0 : cP.data.mem (hp + 128 + 13) = hp1), (hsT1 : cP.data.mem (hp + 128 + 14) = hp_a1),
      (hsT2 : cP.data.mem (hp + 128 + 15) = hp_a2), (hsR : cP.data.mem (hp + 128 + 31) = hpDyn)]
  have hkeepP' : ∀ z, z < hp_a4 → z ≠ hpDyn + 3 → c'.data.mem z = cP.data.mem z := fun z hz hne => by
    rw [hmem_vn]; simp (discharger := omega) only [Function.update_of_ne]
  have hag4 : AgreeOn hp1 hp_a4 cP.data.mem c'.data.mem := fun z _ hz2 => hkeepP' z hz2 (by omega)
  have hregs_vn : c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp_a4 + 7 ∧
      c'.data.regs xF = hp + 128 := by
    det_simp [c', vnTailCode, ldScr, reg_upd_apply, hfp, hhp, hxF, and_self]
  refine ⟨⟨by simp [c', vnTailCode, ldScr, execs_queries, hq], hregs_vn.1, hregs_vn.2.1, hregs_vn.2.2,
    hhd, by omega, by rw [hkeepP' _ (by unfold sRes; omega) (by unfold sRes; omega)]; exact hsR,
    by rw [hkeepP' _ (by omega) (by omega)]; exact hm0,
    by rw [hkeepP' _ (by omega) (by omega)]; exact hm2,
    fun z hz => (hkeepP' z (by omega) (by omega)).trans (hlo z hz),
    fun z hz1 hz2 => (hkeepP' z (by omega) (by omega)).trans (hch z hz1 hz2)⟩,
    by omega, hbound,
    fun z hz1 hz2 => (hkeepP' z (by omega) (by omega)).trans (hag z hz1 hz2),
    (hkeepP' (hpDyn + 1) (by omega) (by omega)).trans hm1', ?_⟩
  rw [show c'.data.mem (hpDyn + 3) = hp_a4 by rw [hmem_vn, Function.update_self]]
  have upR := fun {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {pt : Nat}
      (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem t v pt) =>
    Repr_mono_hb hhp1_in t v pt
      (Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_a4 ≤ hp_a4 + 7) t v pt
        (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag4 t v pt hR))
  have rd : ∀ (k : Nat), k < 7 → c'.data.mem (hp_a4 + k) =
      if k = 0 then hp_a4 + 1 else if k = 1 then hp1 else if k = 2 then hp_a4 + 3
      else if k = 3 then hp_a1 else if k = 4 then hp_a4 + 5
      else if k = 5 then hp_a2 else cP.data.regs u2 := fun k hk => by
    rw [hmem_vn]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (discharger := omega) only [Nat.add_zero, Function.update_of_ne, Function.update_self,
        ite_true, ite_false, Nat.reduceEqDiff]
  have hP3 := repr_prod_mk (upR hRM) (upR hRP) (rd 5 (by omega))
    (by rw [show hp_a4 + 5 + 1 = hp_a4 + 6 by omega]; exact rd 6 (by omega))
    (by omega) (by omega) (by omega)
  have hP2 := repr_prod_mk (upR hRD) hP3 (rd 3 (by omega))
    (by rw [show hp_a4 + 3 + 1 = hp_a4 + 4 by omega]; exact rd 4 (by omega))
    (by omega) (by omega) (by omega)
  have hP1 := repr_prod_mk (upR hRA) hP2 (rd 1 (by omega))
    (by rw [show hp_a4 + 1 + 1 = hp_a4 + 2 by omega]; exact rd 2 (by omega))
    (by omega) (by omega) (by omega)
  exact repr_some_mk hP1 (by simpa using rd 0 (by omega)) (by omega) (by omega) (by omega)

/-- Stage 2 (`buildOptVnCode`): materializes `(st.vn.toOptPB bs).map spqrVnToV` into
`mem[hpDyn + 3]` in `≤ 2,700` steps and `≤ 30` heap words, leaving `[hpDyn + 5, hp1)` and
`mem[hpDyn + 1]` completely untouched! -/
private theorem buildOptVn_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o (buildOptVnCode w o))
    (bs : Bytes) (vn : FlatVn) (hb0 fp dst hp hpDyn x q0 hp1 : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1) (hvnV : vn.Valid bs.length)
    (hsl1 : m_in (hp + 1) = vn.present) (hsl2 : m_in (hp + 2) = vn.auth.pos)
    (hsl3 : m_in (hp + 3) = vn.auth.len) (hsl4 : m_in (hp + 4) = vn.dir)
    (hsl5 : m_in (hp + 5) = vn.minVer) (hsl6 : m_in (hp + 6) = vn.cpPresent)
    (hsl7 : m_in (hp + 7) = vn.cp.maxJump) (hsl8 : m_in (hp + 8) = vn.cp.maxOoo)
    (hfBs : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp1 + 30)) :
    let hp2 := hp1 + if vn.present = 1 then
      ((9 * min vn.auth.len 64) / w + 2) + 4 + (if vn.cpPresent = 1 then 7 else 0) + 7 else 0
    ∀ m1 : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 219
      (fun c => OutInv fp hp hpDyn q0 m_in hp1 c ∧ c.data.mem = m1) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp2 c' ∧
        hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
        AgreeOn (hpDyn + 5) hp1 m1 c'.data.mem ∧
        c'.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c'.data.mem
          (.opt spqrVnT) ((vn.toOptPB bs).map spqrVnToV) (c'.data.mem (hpDyn + 3)))
      2700 := by
  intro hp2 m1
  by_cases hbound_in : hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp1
  swap
  · exact detVacEx fun _ ⟨hI, _⟩ => hbound_in ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  obtain ⟨hhd_in, hhp1_in⟩ := hbound_in
  obtain ⟨hpres01, hauthV, hdir_lt, hmin_lt, hcp01, hcpV⟩ := hvnV
  have hdiv64 : (9 * min vn.auth.len 64) / w ≤ 9 := by
    have := Nat.div_le_div (show 9 * min vn.auth.len 64 ≤ 576 by omega) hw (by decide); omega
  have hhp2_bound : hp2 ≤ hp1 + 30 := by dsimp only [hp2]; split_ifs <;> omega
  unfold buildOptVnCode at hb
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 15) hb
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil,
      initBitRegsCode_length, ldSlotLo_length])
  obtain ⟨gPre, dPre⟩ := initPresCheck_det (spec := spec) (M := M) o 1 vn.present hbPre fp hp hpDyn
    q0 hp1 m_in hw (by decide) hsl1 (fits_mono hfh (by omega))
  have hPre : ∃ g, DetB (spec := spec) w M p o 15
      (fun c => OutInv fp hp hpDyn q0 m_in hp1 c ∧ c.data.mem = m1) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp1 c1 ∧ BitRegs w c1 ∧ c1.data.mem = m1 ∧
        c1.data.regs xA = vn.present ∧ c1.data.regs u1 = 0) 15 :=
    lift_ex dPre (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hB, hmem, hxA, hu1⟩ =>
      ⟪hI, hB, hmem.trans hm, hxA, hu1⟫)
  rcases (show vn.present = 0 ∨ vn.present = 1 by omega) with hvp0 | hvp1
  · have hp2_eq : hp2 = hp1 := by simp [hp2, hvp0]
    have hopt_eq : (vn.toOptPB bs).map (@spqrVnToV ℓ Pt) = none := by simp [FlatVn.toOptPB, hvp0]
    have hbT := ite_then_blk (o' := o + 212) hbIte (ho := by
      simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocClampedSliceCode_length, stScr_length, allocWordBlobCode_length,
        buildOptParamsCode_length, ldScr_length])
    obtain ⟨gT, dT⟩ := writeResNone_det (spec := spec) (M := M) (o + 212) 3 u2 u1 hbT fp hp hpDyn q0 hp1
      m_in hw (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) (fits_mono hfh (by omega))
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 212) 7
        (fun c => OutInv fp hp hpDyn q0 m_in hp1 c ∧ c.data.mem = m1) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp2 c' ∧ hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
          AgreeOn (hpDyn + 5) hp1 m1 c'.data.mem ∧ c'.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c'.data.mem
            (.opt spqrVnT) ((vn.toOptPB bs).map spqrVnToV) (c'.data.mem (hpDyn + 3))) 7 := by
      rw [hp2_eq, hopt_eq]
      exact lift_ex dT (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, h0, hupd⟩ =>
        ⟨hI, le_rfl, by omega, fun z hz1 _ => (hupd z (by omega)).trans (congrFun hm z),
         (hupd _ (by omega)).trans (congrFun hm _), h0⟩)
    exact seq_ex hPre (iteTrue (L := 204) hbIte hThen
      (fun c _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hvp0])
      (fun _ _ ⟨hI, _, hm, _, _⟩ => ⟨hI, hm⟩)
      (hoT := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocClampedSliceCode_length, stScr_length, allocWordBlobCode_length,
        buildOptParamsCode_length, ldScr_length])
      (hlt := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocClampedSliceCode_length, stScr_length, allocWordBlobCode_length,
        buildOptParamsCode_length, ldScr_length]))
  · let hp_a1 := hp1 + (9 * min vn.auth.len 64) / w + 2
    let hp_a2 := hp_a1 + 2
    let hp_a3 := hp_a2 + 2
    let hp_a4 := hp_a3 + if vn.cpPresent = 1 then 7 else 0
    have hle01 : hp1 + 2 ≤ hp_a1 := by
      dsimp only [hp_a1]; exact Nat.add_le_add_right (Nat.le_add_right _ _) 2
    have hle12 : hp_a1 + 2 = hp_a2 := rfl
    have hle23 : hp_a2 + 2 = hp_a3 := rfl
    have hle34 : hp_a3 ≤ hp_a4 := by dsimp only [hp_a4]; split_ifs <;> omega
    have hle4_bd : hp_a4 ≤ hp1 + 23 := by dsimp only [hp_a4, hp_a3, hp_a2, hp_a1]; split_ifs <;> omega
    have hp2_eq : hp2 = hp_a4 + 7 := by
      simp only [hp2, hp_a4, hp_a3, hp_a2, hp_a1, hvp1, ↓reduceIte]; omega
    let cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote :=
      (if vn.cpPresent = 1 then some vn.cp.toPB else none).map spqrParamsToV
    have hopt_eq : (vn.toOptPB bs).map (@spqrVnToV ℓ Pt) =
        some ((vn.auth.bytes bs).take 64,
          (BitVec.ofNat 32 vn.dir, (BitVec.ofNat 32 vn.minVer, cpOptV))) := by
      simp [FlatVn.toOptPB, hvp1, spqrVnToV, cpOptV]
    have hbElse := ite_else_blk (o' := o + 16) hbIte
    have hbE : BlockAt p (o + 16)
        ((ldSlotLo 2 xS +++ (ldSlotLo 3 xE +++ (allocClampedSliceCode 64 (o + 26) +++ stScr sTmp0 u2))) +++
         ((ldSlotLo 4 xA +++ allocWordBlobCode 32 +++ stScr sTmp1 u2) +++
          ((ldSlotLo 5 xA +++ allocWordBlobCode 32 +++ stScr sTmp2 u2) +++
           (buildOptParamsCode 6 (o + 122) +++ vnTailCode)))) := by
      simpa only [vnTailCode, List.append_assoc] using hbElse
    obtain ⟨hbA, r1⟩ := blk_split (oB := o + 90) hbE
    obtain ⟨hbD, r2⟩ := blk_split (oB := o + 106) r1
    obtain ⟨hbM, r3⟩ := blk_split (oB := o + 122) r2
    obtain ⟨hbPrm, hbTail⟩ := blk_split (oB := o + 174) r3
    obtain ⟨gA, dA⟩ := allocSlotSlice_det (spec := spec) (M := M) ℓ Pt 2 3 64 sTmp0 (o + 16) hbA
      bs vn.auth hb0 fp dst hp hpDyn x q0 hp1 m0 m_in hw (by decide) (by decide) (by decide)
      (by decide) hdst_hb0 hlow0 hBlob hs0 hsl2 hsl3 hauthV hfBs
      (fits_mono hfh (by omega)) m1
    obtain ⟨gD, dD⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 90) 4 32 sTmp1 vn.dir hbD
      fp hp hpDyn q0 hp_a1 m_in hw (by decide) (by decide) (by decide) hsl4
      (fits_mono hfh (by dsimp only [hp_a1]; omega))
    obtain ⟨gM, dM⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 106) 5 32 sTmp2 vn.minVer hbM
      fp hp hpDyn q0 hp_a2 m_in hw (by decide) (by decide) (by decide) hsl5
      (fits_mono hfh (by dsimp only [hp_a2, hp_a1]; omega))
    have sA : ∃ g, DetB (spec := spec) w M p (o + 16) 74
        (fun c => OutInv fp hp hpDyn q0 m_in hp1 c ∧ BitRegs w c ∧ c.data.mem = m1) g
        (fun _ cA => OutInv fp hp hpDyn q0 m_in hp_a1 cA ∧ BitRegs w cA ∧
          cA.data.mem (hp + 128 + sTmp0) = hp1 ∧ AgreeOn (hpDyn + 5) hp1 m1 cA.data.mem ∧
          cA.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a1 cA.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1) (64 * 38 + 38) :=
      lift_ex dA (fun _ h => h) (fun _ _ _ ⟨hI, hB, hs0', hkeep, hRA⟩ =>
        ⟪hI, hB, hs0', fun z hz1 hz2 => hkeep z hz2 (by unfold sTmp0; omega),
         hkeep (hpDyn + 1) (by omega) (by unfold sTmp0; omega), hRA⟫)
    have sD : ∃ g, DetB (spec := spec) w M p (o + 90) 16
        (fun cA => OutInv fp hp hpDyn q0 m_in hp_a1 cA ∧ BitRegs w cA ∧
          cA.data.mem (hp + 128 + sTmp0) = hp1 ∧ AgreeOn (hpDyn + 5) hp1 m1 cA.data.mem ∧
          cA.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a1 cA.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1) g
        (fun _ cD => OutInv fp hp hpDyn q0 m_in hp_a2 cD ∧ BitRegs w cD ∧
          cD.data.mem (hp + 128 + sTmp0) = hp1 ∧ cD.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
          AgreeOn (hpDyn + 5) hp1 m1 cD.data.mem ∧ cD.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a2 cD.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a2 cD.data.mem U32 (BitVec.ofNat 32 vn.dir) hp_a1) 16 :=
      lift_ex dD (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩)
        (fun _ cD ⟨_, _, hs0', hag, hm1', hRA⟩ ⟨hI, hB, hs1', hmL, hmV, hkeep⟩ =>
          ⟪hI, hB, (hkeep _ (by unfold sTmp0; dsimp only [hp_a1]; omega) (scr_ne hp sTmp0 sTmp1)).trans hs0',
           hs1', agreeOn_keep_ne hag (by dsimp only [hp_a1]; omega) (by unfold sTmp1; omega) hkeep,
           (hkeep _ (by dsimp only [hp_a1]; omega) (by unfold sTmp1; omega)).trans hm1',
           repr_keep_ne (by dsimp only [hp_a2]; omega) (by unfold sTmp1; omega) hkeep (B 32) _ hp1 hRA,
           u32_repr hw cD.data.mem hp1 hp_a2 hp_a1 (BitVec.ofNat 32 vn.dir)
             (by dsimp only [hp_a1]; omega) (by dsimp only [hp_a1]; omega) le_rfl hmL
             (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdir_lt]; exact hmV)⟫)
    have sM : ∃ g, DetB (spec := spec) w M p (o + 106) 16
        (fun cD => OutInv fp hp hpDyn q0 m_in hp_a2 cD ∧ BitRegs w cD ∧
          cD.data.mem (hp + 128 + sTmp0) = hp1 ∧ cD.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
          AgreeOn (hpDyn + 5) hp1 m1 cD.data.mem ∧ cD.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a2 cD.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a2 cD.data.mem U32 (BitVec.ofNat 32 vn.dir) hp_a1) g
        (fun _ cM => OutInv fp hp hpDyn q0 m_in hp_a3 cM ∧ BitRegs w cM ∧
          cM.data.mem (hp + 128 + sTmp0) = hp1 ∧ cM.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
          cM.data.mem (hp + 128 + sTmp2) = hp_a2 ∧ AgreeOn (hpDyn + 5) hp1 m1 cM.data.mem ∧
          cM.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cM.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cM.data.mem U32 (BitVec.ofNat 32 vn.dir) hp_a1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cM.data.mem U32 (BitVec.ofNat 32 vn.minVer) hp_a2) 16 :=
      lift_ex dM (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩)
        (fun _ cM ⟨_, _, hs0', hs1', hag, hm1', hRA, hRD⟩ ⟨hI, hB, hs2', hmL, hmV, hkeep⟩ =>
          ⟪hI, hB, (hkeep _ (by unfold sTmp0; dsimp only [hp_a2, hp_a1]; omega) (scr_ne hp sTmp0 sTmp2)).trans hs0',
           (hkeep _ (by unfold sTmp1; dsimp only [hp_a2, hp_a1]; omega) (scr_ne hp sTmp1 sTmp2)).trans hs1',
           hs2', agreeOn_keep_ne hag (by dsimp only [hp_a2, hp_a1]; omega) (by unfold sTmp2; omega) hkeep,
           (hkeep _ (by dsimp only [hp_a2, hp_a1]; omega) (by unfold sTmp2; omega)).trans hm1',
           repr_keep_ne (by dsimp only [hp_a3]; omega) (by unfold sTmp2; omega) hkeep (B 32) _ hp1 hRA,
           repr_keep_ne (by dsimp only [hp_a3]; omega) (by unfold sTmp2; omega) hkeep U32 _ hp_a1 hRD,
           u32_repr hw cM.data.mem hp1 hp_a3 hp_a2 (BitVec.ofNat 32 vn.minVer)
             (by dsimp only [hp_a2, hp_a1]; omega) (by dsimp only [hp_a2, hp_a1]; omega) le_rfl hmL
             (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt]; exact hmV)⟫)
    have sP : ∃ g, DetB (spec := spec) w M p (o + 122) 52
        (fun cB => OutInv fp hp hpDyn q0 m_in hp_a3 cB ∧ BitRegs w cB ∧
          cB.data.mem (hp + 128 + sTmp0) = hp1 ∧ cB.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
          cB.data.mem (hp + 128 + sTmp2) = hp_a2 ∧ AgreeOn (hpDyn + 5) hp1 m1 cB.data.mem ∧
          cB.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cB.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cB.data.mem U32 (BitVec.ofNat 32 vn.dir) hp_a1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a3 cB.data.mem U32 (BitVec.ofNat 32 vn.minVer) hp_a2) g
        (fun _ cP => OutInv fp hp hpDyn q0 m_in hp_a4 cP ∧
          cP.data.mem (hp + 128 + sTmp0) = hp1 ∧ cP.data.mem (hp + 128 + sTmp1) = hp_a1 ∧
          cP.data.mem (hp + 128 + sTmp2) = hp_a2 ∧ AgreeOn (hpDyn + 5) hp1 m1 cP.data.mem ∧
          cP.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem (B 32) ((vn.auth.bytes bs).take 64) hp1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem U32 (BitVec.ofNat 32 vn.dir) hp_a1 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem U32 (BitVec.ofNat 32 vn.minVer) hp_a2 ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp1 hp_a4 cP.data.mem (.opt spqrParamsT) cpOptV (cP.data.regs u2)) 55 := by
      refine det_param_ex (fun c => c.data.mem) (fun mB => ?_)
      obtain ⟨gP, dP⟩ := buildOptParams_det (spec := spec) (M := M) ℓ Pt 6 (o + 122) hbPrm
        vn.cpPresent vn.cp fp hp hpDyn q0 hp_a3 m_in hw (by decide) hcp01 hcpV hsl6 hsl7 hsl8
        (fits_mono hfh (by dsimp only [hp_a3, hp_a2, hp_a1]; omega)) mB
      exact lift_ex dP (fun _ ⟨⟨hI, hB, _⟩, hm⟩ => ⟨hI, hB, hm⟩)
        (fun _ _ ⟨⟨_, _, hs0', hs1', hs2', hag, hm1', hRA, hRD, hRM⟩, hm⟩ ⟨hI, _, hkeep, hRP⟩ =>
          have hle3 : hp1 ≤ hp_a3 := by dsimp only [hp_a3, hp_a2, hp_a1]; omega
          have hle34 : hp_a3 ≤ hp_a4 := by dsimp only [hp_a4]; split_ifs <;> omega
          have hk' : ∀ z, z < hp_a3 → z ≠ hp + 128 + sTmp3 → _ := fun z hz hne => (hkeep z hz hne).trans (congrFun hm.symm z)
          ⟪hI, (hk' _ (by unfold sTmp0; omega) (scr_ne hp sTmp0 sTmp3)).trans hs0',
           (hk' _ (by unfold sTmp1; omega) (scr_ne hp sTmp1 sTmp3)).trans hs1',
           (hk' _ (by unfold sTmp2; omega) (scr_ne hp sTmp2 sTmp3)).trans hs2',
           agreeOn_keep_ne hag hle3 (by unfold sTmp3; omega) hk',
           (hk' _ (by omega) (by unfold sTmp3; omega)).trans hm1',
           repr_keep_ne hle34 (by unfold sTmp3; omega) hk' (B 32) _ hp1 hRA,
           repr_keep_ne hle34 (by unfold sTmp3; omega) hk' U32 _ hp_a1 hRD,
           repr_keep_ne hle34 (by unfold sTmp3; omega) hk' U32 _ hp_a2 hRM,
           Repr_mono_hb hle3 (.opt spqrParamsT) _ _ hRP⟫)
    have sT := vnTail_det (spec := spec) (M := M) ℓ Pt (o + 174)
      hbTail fp hp hpDyn q0 hp1 hp_a1 hp_a2 hp_a4 m_in m1 ((vn.auth.bytes bs).take 64)
      (BitVec.ofNat 32 vn.dir) (BitVec.ofNat 32 vn.minVer) cpOptV hw hhp1_in
      (by dsimp only [hp_a4, hp_a3, hp_a2, hp_a1]; split_ifs <;> omega)
      (by rw [← hp2_eq]; exact hhp2_bound)
      (fits_mono hfh (by dsimp only [hp_a4, hp_a3, hp_a2, hp_a1]; split_ifs <;> omega))
    have hElseAll : ∃ g, DetB (spec := spec) w M p (o + 16) 195
        (fun c => OutInv fp hp hpDyn q0 m_in hp1 c ∧ BitRegs w c ∧ c.data.mem = m1) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp2 c' ∧ hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
          AgreeOn (hpDyn + 5) hp1 m1 c'.data.mem ∧ c'.data.mem (hpDyn + 1) = m1 (hpDyn + 1) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c'.data.mem
            (.opt spqrVnT) ((vn.toOptPB bs).map spqrVnToV) (c'.data.mem (hpDyn + 3))) 2597 := by
      rw [hp2_eq, hopt_eq]
      exact seq_ex sA (seq_ex sD (seq_ex sM (seq_ex sP sT)))
    exact seq_ex hPre (iteFalse (L := 204) hbIte
      (fun c pc' ⟨hI, h1, h2, h3, h4, h5⟩ => ⟨outInv_goto c pc' hI, h1, h2, h3, h4, h5⟩)
      hElseAll
      (fun c _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hvp1])
      (fun _ _ ⟨hI, hB, hm, _, _⟩ => ⟨hI, hB, hm⟩)
      (hoE := rfl)
      (hle := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocClampedSliceCode_length, stScr_length, allocWordBlobCode_length,
        buildOptParamsCode_length, ldScr_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocClampedSliceCode_length, stScr_length, allocWordBlobCode_length,
        buildOptParamsCode_length, ldScr_length]))

/-! ### 3b. Stage 1 (`buildOptV1_det`): `revAll3`, byte-length pass, and `64000`-byte `V1OutSt` emitter -/

local macro "somega" : tactic => `(tactic|
  (try dsimp only [sRem, sCur, sPtsFwd, sPolFwd, sDecFwd, sPtsSum, sPolSum, sDecSum,
    sAuthL, sUcL, sEncL, sDecL, sChkL, sTmp0, sTmp1, sTmp2, sTmp3, sTmp4,
    sDirPtr, sDirCtr, sDirNxt, sEntHdr, sEntTl, sEntCnt, sEntRem, sCurPos,
    sLnkHdr, sLnkTl, sLnkIdx, sSide, sSndOpt, sRes, AutoTemplatesSpqrOutV1Len.sRes] at *; omega))

/-! ### 3c. Stage 3 (`buildOptCh_det`): `prevEntryLoop`, `buildOptDir`, `linksOuterLoop`, `ChainPB` -/

private theorem det_loop_ex {oL lb tB : Nat} (cnd : RAMCond numRegs)
    (Inv : Nat → RAMCfg numRegs → Prop)
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = oL → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = oL → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) lb (Inv (k + 1)) gB
      (fun _ c' => Inv k c') tB)
    (K : Nat) {t : Nat} (ht : K * (tB + 2) + 1 ≤ t) :
    ∃ g, DetB (spec := spec) w M p oL (lb + 2) (Inv K) g (fun _ c' => Inv 0 c') t := by
  have hInd : ∀ K, ∃ g, DetB (spec := spec) w M p oL (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) := by
    intro K; induction K with
    | zero => simpa using detLoopDone (spec := spec) (w := w) (M := M) (p := p) cnd (Inv 0) hbr (hgoto 0) hcnd0
    | succ k ih =>
      obtain ⟨_, hgB⟩ := hB k; obtain ⟨_, hgR⟩ := ih
      obtain ⟨g, hg⟩ := detLoopStep cnd (Inv (k + 1)) (Inv k) (Inv 0) hbr hjmp (hgoto (k + 1)) (hgoto k) (hcndS k) hgB hgR
      exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by rw [Nat.add_mul, Nat.one_mul]; omega)⟩
  obtain ⟨g, hg⟩ := hInd K
  exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem shl_rem_lt {w r x : Nat} (hr : r < w) :
    (x &&& ((1 <<< r) - 1)) <<< (w - r) < 2 ^ w := by
  have h1 : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, and_two_pow_sub_one, Nat.shiftLeft_eq]
  calc (x % 2 ^ r) * 2 ^ (w - r)
      < 2 ^ r * 2 ^ (w - r) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos r))
        (Nat.two_pow_pos _)
    _ = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega

private theorem rd36Fast_eq_rdVal {w x0 x1 r : Nat} (hr : r < w) (hw36 : 36 ≤ w) :
    (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& ((1 <<< r) - 1)) <<< (w - r))) &&&
      (2 ^ 36 - 1) = rdVal w x0 x1 r 36 := by
  have h1r : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1r]
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 36
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, rdVal_testBit hr hw36 ht]
    simp only [ht, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
    by_cases hrt : r + t < w
    · simp [hrt, show ¬(t ≥ w - r) by omega]
    · have hge : t ≥ w - r := by omega
      have hsub : t - (w - r) = r + t - w := by omega
      have hlt_r : r + t - w < r := by omega
      simp [hrt, hge, hsub, hlt_r]
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp only [ht, decide_false, Bool.and_false]
    exact (testBit_false_of_lt_pow (rdVal_lt x0 x1 r 36 hw36) (by omega)).symm

private theorem rd36Fast_det (o : Nat) (hb : BlockAt p o rd36FastCode) (a S : Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    DetB (spec := spec) w M p o 16
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xE = 2 ^ 36 - 1)
      (execs rd36FastCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1))
          (S % w) 36 ∧
        c'.data.regs u4 = 1)
      16 := by
  have hw0 : 0 < w := by omega
  have hr : S % w < w := Nat.mod_lt _ hw0
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) rd36FastCode o hb).mono'
    (fun c ⟨hW, hM, hA, hS, hE⟩ => by
      det_simp [rd36FastCode, hW, hM, hA, hS, hE]
      have h5 : Fits w ((c.data.mem (a + S / w) &&& (2 ^ w - 1)) >>> (S % w)) :=
        lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
      have h10 : Fits w (1 <<< (S % w)) := shift_one_lt hr
      have h11 : Fits w (1 <<< (S % w) - 1) := fits_mono h10 (Nat.sub_le _ _)
      have h14 : Fits w ((c.data.mem (a + S / w + 1) &&& (1 <<< (S % w) - 1)) <<< (w - S % w)) := shl_rem_lt hr
      exact ⟨fits_mono hfS (Nat.div_le_self _ _), fits_mono hwfit (le_of_lt hr), fits_mono hfa (by omega),
        and_two_pow_sub_one_lt le_rfl, h5, fits_64 hw (by decide), hfa, h10, h11,
        lt_of_le_of_lt Nat.and_le_right h11, fits_mono hwfit (Nat.sub_le _ _),
        h14, Nat.or_lt_two_pow h5 h14, lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide))⟩)
    (fun c _ ⟨hW, hM, hA, hS, hE⟩ _ =>
      ⟨execs_queries _ _, execs_noStore _ _ (by rfl), keep_of_avoid (by rfl),
       by det_simp [rd36FastCode, hW, hM, hA, hS, hE]; exact rd36Fast_eq_rdVal hr (by omega),
       by det_simp [rd36FastCode]⟩) le_rfl

private theorem packBE32_det (o : Nat) (hb : BlockAt p o packBE32Code) (g : Nat)
    (hw : 64 ≤ w) (hg : g < 2 ^ 36) :
    DetB (spec := spec) w M p o 19
      (fun c => c.data.regs u3 = g ∧ c.data.regs u4 = 1 ∧ c.data.regs xB = 255)
      (execs packBE32Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u1 = packBE32 g)
      19 := by
  have hb0 : ((g >>> 1) &&& 255) <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; have : (g >>> 1) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb1 : ((g >>> 10) &&& 255) <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; have : (g >>> 10) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb2 : ((g >>> 19) &&& 255) <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; have : (g >>> 19) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb3 : g >>> 28 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) packBE32Code o hb).mono'
    (fun c ⟨hu3, hu4, hxB⟩ => by
      det_simp [packBE32Code, hu3, hu4, hxB]
      have h01 := Nat.or_lt_two_pow hb0 hb1; have h012 := Nat.or_lt_two_pow h01 hb2
      have h0123 := Nat.or_lt_two_pow h012 hb3
      and_intros <;> exact fits_64 hw (by omega))
    (fun c _ ⟨hu3, hu4, hxB⟩ _ =>
      ⟨execs_queries _ _, execs_noStore _ _ (by rfl), keep_of_avoid (by rfl),
       by det_simp [packBE32Code, packBE32, hu3, hu4, hxB]⟩) le_rfl

private theorem packLE32_det (o : Nat) (hb : BlockAt p o packLE32Code) (g : Nat)
    (hw : 64 ≤ w) (hg : g < 2 ^ 36) :
    DetB (spec := spec) w M p o 19
      (fun c => c.data.regs u3 = g ∧ c.data.regs u4 = 1 ∧ c.data.regs xB = 255)
      (execs packLE32Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = packLE32 g)
      19 := by
  have hb0 : (g >>> 1) &&& 255 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb1 : ((g >>> 10) &&& 255) <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; have : (g >>> 10) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb2 : ((g >>> 19) &&& 255) <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; have : (g >>> 19) &&& 255 ≤ 255 := Nat.and_le_right; omega
  have hb3 : (g >>> 28) <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) packLE32Code o hb).mono'
    (fun c ⟨hu3, hu4, hxB⟩ => by
      det_simp [packLE32Code, hu3, hu4, hxB]
      have h01 := Nat.or_lt_two_pow hb0 hb1; have h012 := Nat.or_lt_two_pow h01 hb2
      have h0123 := Nat.or_lt_two_pow h012 hb3
      and_intros <;> exact fits_64 hw (by omega))
    (fun c _ ⟨hu3, hu4, hxB⟩ _ =>
      ⟨execs_queries _ _, execs_noStore _ _ (by rfl), keep_of_avoid (by rfl),
       by det_simp [packLE32Code, packLE32, hu3, hu4, hxB]⟩) le_rfl

private theorem bv256_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {hbase hp_cur p_ptr : Nat}
    {mem : Nat → Nat} (hw : 64 ≤ w) (pbs32 : List (BitVec 8))
    (hp0 : 0 < p_ptr)
    (hBlob : BlobAt w mem hbase hp_cur p_ptr (deframe 32 pbs32)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp_cur mem
      BV256 (bytesToKey32 pbs32) p_ptr := by
  have henc : @sEnc (atomicSig ℓ Pt) _ .bv256 (bytesToKey32 pbs32) = deframe 32 pbs32 :=
    encode_bytesToKey32_eq_deframe pbs32
  have hlen : (deframe 32 pbs32).length = 256 := deframe_length 32 pbs32
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, hlen]
  exact ⟨hp0, fits_64 hw (by decide), hBlob⟩

private theorem dB_chunk4 {pbs32 : List (BitVec 8)} (hlen : pbs32.length = 32)
    (j t : Nat) (hj : j < 8) (ht : t < 32) :
    (deframe 32 pbs32)[32 * j + t]'(by rw [deframe_length]; omega) =
      dB [pbs32[4 * j]'(by omega), pbs32[4 * j + 1]'(by omega),
          pbs32[4 * j + 2]'(by omega), pbs32[4 * j + 3]'(by omega)] t := by
  simp only [deframe, List.getElem_ofFn, dB]
  have hq : (32 * j + t) / 8 = 4 * j + t / 8 := by omega
  have hr : (32 * j + t) % 8 = t % 8 := by omega
  rw [hq, hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rcases (show t / 8 = 0 ∨ t / 8 = 1 ∨ t / 8 = 2 ∨ t / 8 = 3 by omega) with h | h | h | h <;>
    simp [h]

private def Bv256Inv (w fp hp x pos36 hp_e q0 : Nat) (pbs32 : Bytes) (m_pre : Nat → Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := 8 - k
  k ≤ 8 ∧ c.queries = q0 ∧
  c.data.regs regFp = fp ∧ c.data.regs regHp = 256 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 255 ∧
  c.data.regs xA = x + 1 ∧ c.data.regs xE = 2 ^ 36 - 1 ∧
  c.data.regs xD = hp_e + 3 ∧ c.data.regs xP = 32 * j ∧
  c.data.regs xS = 9 * (pos36 + 4) + 36 * j ∧ c.data.regs xF = hp + 128 ∧
  (∀ z, z < hp_e + 3 → c.data.mem z = m_pre z) ∧
  (∀ i (hi : i < 32 * j), sb w c.data.mem (hp_e + 3) i =
    (deframe 32 pbs32)[i]'(by rw [deframe_length]; omega)) ∧
  c.data.mem (hp_e + 3 + (32 * j) / w) < 2 ^ ((32 * j) % w)

private theorem bv256Loop_det (oL : Nat) (hb : BlockAt p oL (bv256Loop oL))
    (bs : Bytes) (hb0 fp dst hp x pos36 hp_e q0 : Nat) (m0 m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow_pre : ∀ a, a < hp → a ≠ fp + dst → m_pre a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hpos : pos36 + 36 ≤ bs.length)
    (hhp_le : hp ≤ hp_e)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_e + 3 + 256 / w + 1)) :
    let pbs32 := (bs.drop (pos36 + 4)).take 32
    ∃ g, DetB (spec := spec) w M p oL 55
      (Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre 8) g
      (fun _ c' => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre 0 c')
      441 := by
  intro pbs32
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hpbs_len : pbs32.length = 32 := by
    dsimp only [pbs32]; rw [List.length_take, List.length_drop]; omega
  have hsrc_lt_hp : ∀ i, i < 9 * (pos36 + 36) → x + 1 + i / w < hp := by
    intro i hi
    have hbl : (BitCodec.encode bs).length = 9 * bs.length + 1 := enc_len bs
    have hdiv : i / w < wordsFor w (BitCodec.encode bs).length :=
      div_lt_wordsFor hw0 (by rw [hbl]; omega)
    have hbw := hBlob.2.2.1
    generalize i / w = q at hdiv ⊢
    omega
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 53 (by simpa [bv256Loop, show oL + 55 = oL + 53 + 2 by omega] using hb)
  obtain ⟨rB2, hbStep⟩ := blk_split (oB := oL + 50) hbBody
  obtain ⟨rB1, hbWr⟩ := blk_split (oB := oL + 36) rB2
  obtain ⟨hbRd, hbPk⟩ := blk_split (oB := oL + 17) rB1
  clear hb hbBody rB2 rB1
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 53
      (Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre (k + 1)) gB
      (fun _ c' => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre k c') 53 := by
    intro k
    by_cases hk : k + 1 ≤ 8
    swap
    · exact detVacEx fun _ h => hk h.1
    refine det_param_ex (fun c => c.data.mem) (fun m_cur => ?_)
    set j := 8 - (k + 1)
    have hj_lt : j < 8 := by omega
    have hj_succ : 8 - k = j + 1 := by omega
    set S := 9 * (pos36 + 4) + 36 * j
    set P := 32 * j
    obtain ⟨g, hg_def⟩ : ∃ g, g = rdVal w (m_cur (x + 1 + S / w)) (m_cur (x + 1 + S / w + 1)) (S % w) 36 := ⟨_, rfl⟩
    have hg_lt : g < 2 ^ 36 := hg_def ▸ rdVal_lt _ _ _ 36 (by omega)
    have hpl_lt : packLE32 g < 2 ^ 32 := packLE32_lt hg_lt
    have h256_ge : 0 ≤ 256 / w := Nat.zero_le _
    have hfa : Fits w (x + 1 + S / w + 1) := by
      have hlt := hsrc_lt_hp S (by dsimp only [S]; omega)
      exact fits_mono hfh (by generalize S / w = q at hlt; omega)
    have hfS : Fits w S := fits_mono hfBs (by dsimp only [S]; omega)
    have hfd : Fits w (hp_e + 3 + P / w + 1) :=
      fits_mono hfh (by
        have := Nat.div_le_div_right (c := w) (show P ≤ 256 by dsimp only [P]; omega); omega)
    have hfP : Fits w P := fits_64 hw (by dsimp only [P]; omega)
    have dRd := rd36Fast_det (spec := spec) (M := M) (oL + 1) hbRd (x + 1) S hw hfa hfS
    have dPk := packLE32_det (spec := spec) (M := M) (oL + 17) hbPk g hw hg_lt
    have dWr := wrK_det (spec := spec) (M := M) (oL + 36) hbWr (hp_e + 3) P (packLE32 g) 32
      hw le_rfl hpl_lt hfd hfP
    let CoreR (c : RAMCfg numRegs) : Prop :=
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = 256 ∧
      c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 255 ∧
      c.data.regs xA = x + 1 ∧ c.data.regs xE = 2 ^ 36 - 1 ∧
      c.data.regs xD = hp_e + 3 ∧ c.data.regs xP = P ∧ c.data.regs xS = S ∧ c.data.regs xF = hp + 128
    let MemP : Prop :=
      (∀ z, z < hp_e + 3 → m_cur z = m_pre z) ∧
      (∀ i (hi : i < P), sb w m_cur (hp_e + 3) i = (deframe 32 pbs32)[i]'(by rw [deframe_length]; dsimp only [P] at hi; omega)) ∧
      m_cur (hp_e + 3 + P / w) < 2 ^ (P % w)
    have keepCore : ∀ {c c' : RAMCfg numRegs}, CoreR c → c'.queries = c.queries →
        (∀ i : Fin numRegs, i.val < 11 → c'.data.regs i = c.data.regs i) → CoreR c' :=
      fun ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hxP, hxS, hxF⟩ hq' hK =>
        ⟨hq'.trans hq, (hK regFp (by decide)).trans hfp, (hK regHp (by decide)).trans hhp,
         (hK xW (by decide)).trans hW, (hK xMask (by decide)).trans hM, (hK xB (by decide)).trans hB,
         (hK xA (by decide)).trans hA, (hK xE (by decide)).trans hE, (hK xD (by decide)).trans hD,
         (hK xP (by decide)).trans hxP, (hK xS (by decide)).trans hxS, (hK xF (by decide)).trans hxF⟩
    have dStp : DetB (spec := spec) w M p (oL + 50) 4
        (fun c3 => CoreR c3 ∧ c3.data.mem = memW w m_cur (hp_e + 3) P (packLE32 g) ∧ MemP)
        (execs [.const u5 32, .bin .add xP xP u5, .const u5 36, .bin .add xS xS u5])
        (fun _ c' => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre k c') 4 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oL + 50) hbStep).mono'
        (fun _ ⟨⟨_, _, _, _, _, _, _, _, _, hxP, hxS, _⟩, _, _⟩ => by
          det_simp [hxP, hxS]
          exact ⟨fits_64 hw (by decide), fits_64 hw (by dsimp only [P]; omega),
            fits_64 hw (by decide), fits_mono hfBs (by dsimp only [S]; omega)⟩)
        (fun c3 _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hxP, hxS, hxF⟩, hm3, hlow, hbits, hinv⟩ _ => ?_) le_rfl
      set c' := execs [.const u5 32, .bin .add xP xP u5, .const u5 36, .bin .add xS xS u5] c3
      have hmem' : c'.data.mem = memW w m_cur (hp_e + 3) P (packLE32 g) := by
        simp only [c', execs_cons, execs_nil, exec, set_mem, hm3]
      have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xB, xA, xE, xD, xF]
        [.const u5 32, .bin .add xP xP u5, .const u5 36, .bin .add xS xS u5] c3 (by rfl)
      refine ⟨by omega, by simp [c', execs_queries, hq],
        (hav regFp (by decide)).trans hfp, (hav regHp (by decide)).trans hhp,
        (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM,
        (hav xB (by decide)).trans hB, (hav xA (by decide)).trans hA,
        (hav xE (by decide)).trans hE, (hav xD (by decide)).trans hD,
        by det_simp [c', hxP, hj_succ, P]; omega, by det_simp [c', hxS, hj_succ, S]; omega,
        (hav xF (by decide)).trans hxF,
        fun z hz => by rw [hmem', memW_other _ _ _ _ _ (by generalize P / w = q; omega) (by generalize P / w = q; omega)]; exact hlow z hz,
        ?_, ?_⟩
      · intro i hi; rw [hj_succ] at hi; rw [hmem']
        by_cases hilt : i < P
        · rw [sb_memW_lt hw0 _ _ _ _ _ hilt]; exact hbits i hilt
        · obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by dsimp only [P] at hilt ⊢; omega⟩
          have ht : t < 32 := by dsimp only [P] at hi; omega
          rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv]
          let b0 := pbs32[4 * j]'(by omega); let b1 := pbs32[4 * j + 1]'(by omega)
          let b2 := pbs32[4 * j + 2]'(by omega); let b3 := pbs32[4 * j + 3]'(by omega)
          have hsub4 : (bs.drop (pos36 + 4 + 4 * j)).take 4 = [b0, b1, b2, b3] := by
            refine List.ext_getElem (by rw [List.length_take, List.length_drop]; simp; omega) fun u _ hu2 => ?_
            have hu4 : u < 4 := by simp only [List.length_cons, List.length_nil] at hu2; omega
            rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp only [b0, b1, b2, b3, pbs32, List.getElem_cons_zero, List.getElem_cons_succ,
                List.getElem_take, List.getElem_drop, Nat.add_zero, Nat.add_assoc]
          have hg_bits : ∀ u (hu : u < 36), g.testBit u = (fl [b0, b1, b2, b3])[u]'(by rw [fl_length]; simp; omega) := by
            intro u hu
            rw [hg_def, rdVal_sb hw0 m_cur (x + 1) S 36 u (by omega) hu, show S + u = 9 * (pos36 + 4 + 4 * j) + u by dsimp only [S]; omega]
            have hsb0 : sb w m_cur (x + 1) (9 * (pos36 + 4 + 4 * j) + u) = sb w m0 (x + 1) (9 * (pos36 + 4 + 4 * j) + u) := by
              unfold sb
              have hlt_hp := hsrc_lt_hp (9 * (pos36 + 4 + 4 * j) + u) (by omega)
              have hge_hb : hb0 ≤ x + 1 + (9 * (pos36 + 4 + 4 * j) + u) / w := by
                have := hBlob.2.1; generalize (9 * (pos36 + 4 + 4 * j) + u) / w = q; omega
              rw [hlow _ (by omega), hlow_pre _ hlt_hp (by omega)]
            rw [hsb0, sb_slice_eq hw0 hBlob (slice := [b0, b1, b2, b3]) (by simp; omega) hsub4 (by simp; omega),
              encode_eq_fl [b0, b1, b2, b3], List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_append, fl_length]; simp; omega),
              Option.getD_some, List.getElem_append_left (by rw [fl_length]; simp; omega)]
          rw [packLE32_testBit hg_lt hg_bits t ht]; exact (dB_chunk4 hpbs_len j t hj_lt ht).symm
      · rw [hj_succ, hmem', show 32 * (j + 1) = P + 32 by dsimp only [P]; omega]
        exact memW_inv hw0 m_cur (hp_e + 3) P (packLE32 g) 32 (by omega) hpl_lt hinv
    have sRd : ∃ g1, DetB (spec := spec) w M p (oL + 1) 16
        (fun c => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre (k + 1) c ∧ c.data.mem = m_cur) g1
        (fun _ c1 => CoreR c1 ∧ c1.data.mem = m_cur ∧ c1.data.regs u3 = g ∧ c1.data.regs u4 = 1 ∧ MemP) 16 :=
      lift_ex dRd
        (fun _ ⟨⟨_, _, _, _, hW, hM, _, hA, hE, _, _, hS, _⟩, _⟩ => ⟨hW, hM, hA, hS, hE⟩)
        (fun _ _ ⟨⟨_, hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hxP, hxS, hxF, hlow, hbits, hinv⟩, hm0⟩ ⟨hq1, hm1, hK1, hu3, hu4⟩ =>
          ⟨keepCore ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hxP, hxS, hxF⟩ hq1 hK1, hm1.trans hm0,
           by rw [hm0, ← hg_def] at hu3; exact hu3, hu4,
           ⟨fun z hz => by rw [← hm0]; exact hlow z hz, fun i hi => by unfold sb; rw [← hm0]; exact hbits i hi, by rw [← hm0]; exact hinv⟩⟩)
    have sPk : ∃ g2, DetB (spec := spec) w M p (oL + 17) 19
        (fun c1 => CoreR c1 ∧ c1.data.mem = m_cur ∧ c1.data.regs u3 = g ∧ c1.data.regs u4 = 1 ∧ MemP) g2
        (fun _ c2 => CoreR c2 ∧ c2.data.mem = m_cur ∧ c2.data.regs u3 = packLE32 g ∧ MemP) 19 :=
      lift_ex dPk
        (fun _ ⟨hC, _, hu3, hu4, _⟩ => ⟨hu3, hu4, hC.2.2.2.2.2.1⟩)
        (fun _ _ ⟨hC, hm, _, _, hMP⟩ ⟨hq2, hm2, hK2, hu3⟩ => ⟨keepCore hC hq2 hK2, hm2.trans hm, hu3, hMP⟩)
    have sWr : ∃ g3, DetB (spec := spec) w M p (oL + 36) 14
        (fun c2 => CoreR c2 ∧ c2.data.mem = m_cur ∧ c2.data.regs u3 = packLE32 g ∧ MemP) g3
        (fun _ c3 => CoreR c3 ∧ c3.data.mem = memW w m_cur (hp_e + 3) P (packLE32 g) ∧ MemP) 14 :=
      lift_ex dWr
        (fun _ ⟨hC, hm, hu3, _, _, hinv⟩ => ⟨hC.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1, hu3, hm ▸ hinv⟩)
        (fun _ _ ⟨hC, hm, _, hMP⟩ ⟨hq3, hm3, hK3⟩ => ⟨keepCore hC hq3 hK3, hm ▸ hm3, hMP⟩)
    exact seq_ex (l := 53) (t := 53) sRd (seq_ex (l := 37) (t := 37) sPk (seq_ex (l := 18) (t := 18) sWr ⟨_, dStp⟩))
  exact det_loop_ex (.eq xP regHp)
    (Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_pre) hbr hjmp
    (fun _ _ _ hI => hI)
    (fun c _ hI => by
      dsimp only [Bv256Inv] at hI
      obtain ⟨-, -, -, hhp, -, -, -, -, -, -, hxP, -⟩ := hI
      simp [condHolds, hhp, hxP])
    (fun k c _ hI => by
      dsimp only [Bv256Inv] at hI
      obtain ⟨hk, -, -, hhp, -, -, -, -, -, -, hxP, -⟩ := hI
      simp only [condHolds, hhp, hxP, decide_eq_false_iff_not]
      omega)
    hBody 8 (by decide)

private def prevEntryAt (bs : Bytes) (pos0 idx : Nat) : BitVec 32 × BitVec 256 :=
  (e2eReadU32BE ((bs.drop (pos0 + 36 * idx)).take 4),
   bytesToKey32 ((bs.drop (pos0 + 36 * idx + 4)).take 32))

private def prevListPrefix (bs : Bytes) (pos0 j : Nat) : List (BitVec 32 × BitVec 256) :=
  List.ofFn (fun i : Fin j => prevEntryAt bs pos0 i.val)

private theorem prevListPrefix_succ (bs : Bytes) (pos0 j : Nat) :
    prevListPrefix bs pos0 (j + 1) = prevListPrefix bs pos0 j ++ [prevEntryAt bs pos0 j] := by
  unfold prevListPrefix
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn]
  by_cases hilt : i < j
  · rw [List.getElem_append_left (by simp; exact hilt)]; simp
  · obtain rfl : i = j := by simp at hi1; omega
    rw [List.getElem_append_right (by simp)]; simp

private theorem splitSpqrPrev_fst_eq_prefix {s : SliceRef} {bs : Bytes} (hs : s.Valid bs.length) :
    let m := min 2201 (s.len / 36)
    (splitSpqrPrev 2201 (s.bytes bs)).1 = prevListPrefix bs s.pos m := by
  intro m
  have hlen : (s.bytes bs).length = s.len := sliceRef_bytes_length hs
  have hsp := splitSpqrPrev_eq 2201 (s.bytes bs)
  dsimp only at hsp
  rw [hsp]
  dsimp only
  unfold prevListPrefix prevEntryAt
  have hm_eq : min 2201 ((s.bytes bs).length / 36) = m := by rw [hlen]
  refine List.ext_getElem (by simp [hm_eq]) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn]
  have hi_m : i < m := by simp at hi2; exact hi2
  have hm_le : 36 * m ≤ s.len := by
    have : m ≤ s.len / 36 := Nat.min_le_right _ _
    have := Nat.mul_div_le s.len 36
    omega
  rw [slice_sub_eq hs (by omega : 36 * i + 4 ≤ s.len),
    slice_sub_eq hs (by omega : (36 * i + 4) + 32 ≤ s.len),
    show s.pos + (36 * i + 4) = s.pos + 36 * i + 4 by omega]

private def PrevLoopInv (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w fp hp hpDyn x pos0 m hp_hdr q0 : Nat) (bs : Bytes) (m_in m_pre_hdr : Nat → Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := m - k
  let hp_e := hp_hdr + 2 + j * (8 + 255 / w)
  k ≤ m ∧
  OutInv fp hp hpDyn q0 m_in hp_e c ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
  c.data.regs xB = 255 ∧ c.data.regs xE = 2 ^ 36 - 1 ∧
  c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * (pos0 + 36 * j) ∧
  c.data.regs u3 = k ∧ c.data.regs u4 = 0 ∧
  c.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
  c.data.mem (hp + 128 + sEntCnt) = m ∧
  c.data.mem (hp + 128 + sEntRem) = k ∧
  (∀ z, z < hp_hdr → z ≠ hp + 128 + sTmp3 → z ≠ hp + 128 + sEntTl →
    z ≠ hp + 128 + sEntRem → c.data.mem z = m_pre_hdr z) ∧
  ∃ tail_slot e_los cells,
    c.data.mem (hp + 128 + sEntTl) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))
      hp_hdr hp_hdr (prevListPrefix bs pos0 j) e_los cells tail_slot hp_e c.data.mem

private def prevTailEntryCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u2 xD u4, .store u2 xP,
   .bin .div u3 xB xW, .bin .add regHp xD u3, .bin .add regHp regHp u4] +++
  ldScr sTmp3 u1 +++
  [.copy u3 regHp, .store u3 u1,
   .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
   .const u4 2, .bin .add u2 u3 u4, .store u2 u3,
   .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
  ldScr sEntTl u4 +++ [.store u4 u2] +++
  stScr sEntTl u1 +++
  [.const u4 4, .bin .add regHp u3 u4] +++
  ldScr sEntRem u3 +++ [.const u4 1, .bin .sub u3 u3 u4] +++ stScr sEntRem u3 +++
  [.const u4 0]

private theorem prevTailEntry_exec
    (oT : Nat) (hbTl : BlockAt p oT prevTailEntryCode)
    (pbs32 : Bytes)
    (fp hp x pos36 q0 k hp_e hp_bv tail_slot : Nat)
    (m_cur m_prep m4 : Nat → Nat)
    (hw : 64 ≤ w) (hk_le : k ≤ 2201)
    (hhp_e_ge : hp + 256 < hp_e) (htl_ge : hp + 256 ≤ tail_slot) (_htl_lt : tail_slot < hp_e)
    (hhp_bv_def : hp_bv = hp_e + 4 + 255 / w)
    (hfit_next : Fits w (hp_bv + 4))
    (hsER_c : m_cur (hp + 128 + sEntRem) = k + 1)
    (hsET_c : m_cur (hp + 128 + sEntTl) = tail_slot)
    (hm_prep_t3 : m_prep (hp + 128 + 16) = hp_e)
    (hm_prep_keep : ∀ z, z < hp_e → z ≠ hp + 128 + 16 → m_prep z = m_cur z) :
    ∃ g, DetB (spec := spec) w M p oT 39
      (fun c4 => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_prep 0 c4 ∧ c4.data.mem = m4)
      g
      (fun _ c' =>
        c'.queries = q0 ∧
        c'.data.mem =
          Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (Function.update
                        (Function.update m4 (hp_e + 2) 256)
                        hp_bv hp_e)
                      (hp_bv + 1) (hp_e + 2))
                    (hp_bv + 2) hp_bv)
                  (hp_bv + 3) 0)
                tail_slot (hp_bv + 2))
              (hp + 128 + 22) (hp_bv + 3))
            (hp + 128 + 24) k ∧
        c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp_bv + 4 ∧
        c'.data.regs xF = hp + 128 ∧ c'.data.regs xW = w ∧
        c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 255 ∧
        c'.data.regs xE = 2 ^ 36 - 1 ∧ c'.data.regs xA = x + 1 ∧
        c'.data.regs xS = 9 * (pos36 + 4) + 32 * 8 + 32 ∧
        c'.data.regs u3 = k + 1 - 1 ∧ c'.data.regs u4 = 0)
      39 := by
  have h255_div3 : 255 / w ≤ 3 := by
    have : 255 / w ≤ 255 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
    omega
  have hbv_ge : hp_e + 4 ≤ hp_bv ∧ hp_bv ≤ hp_e + 7 := by
    generalize 255 / w = qw at h255_div3 hhp_bv_def; omega
  have hhp_bv_eq : hp_e + 3 + 255 / w + 1 = hp_bv := by
    generalize 255 / w = qw at hhp_bv_def; omega
  let tA : List (RAMInstr numRegs) :=
    [.const u4 1, .bin .sub u2 xD u4, .store u2 xP,
     .bin .div u3 xB xW, .bin .add regHp xD u3, .bin .add regHp regHp u4] +++
    ldScr sTmp3 u1 +++ [.copy u3 regHp]
  let tB : List (RAMInstr numRegs) :=
    [.store u3 u1,
     .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
     .const u4 2, .bin .add u2 u3 u4, .store u2 u3,
     .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5]
  let tC : List (RAMInstr numRegs) :=
    ldScr sEntTl u4 +++ [.store u4 u2] +++ stScr sEntTl u1 +++ [.const u4 4, .bin .add regHp u3 u4]
  let tD : List (RAMInstr numRegs) :=
    ldScr sEntRem u3 +++ [.const u4 1, .bin .sub u3 u3 u4] +++ stScr sEntRem u3 +++ [.const u4 0]
  have hbR : BlockAt p oT (tA ++ (tB ++ (tC ++ tD))) := by
    simpa only [prevTailEntryCode, tA, tB, tC, tD, List.append_assoc, List.cons_append, List.nil_append] using hbTl
  obtain ⟨hbA, r1⟩ := blk_split (oB := oT + 10) hbR (ho := by simp [tA, ldScr_length])
  obtain ⟨hbB, r2⟩ := blk_split (oB := oT + 21) r1 (ho := rfl)
  obtain ⟨hbC, hbD⟩ := blk_split (oB := oT + 30) r2 (ho := by simp [tC, ldScr_length, stScr_length])
  by_cases hM : m4 (hp + 128 + 16) = hp_e ∧ m4 (hp + 128 + 22) = tail_slot ∧ m4 (hp + 128 + 24) = k + 1
  swap
  · exact detVacEx fun _ ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlow4, _⟩, hm4⟩ => by
      subst hm4
      exact hM ⟨(hlow4 _ (by omega)).trans hm_prep_t3,
        (hlow4 _ (by omega)).trans ((hm_prep_keep _ (by omega) (by omega)).trans hsET_c),
        (hlow4 _ (by omega)).trans ((hm_prep_keep _ (by omega) (by omega)).trans hsER_c)⟩
  obtain ⟨hsT3_4, hsET_4, hsER_4⟩ := hM
  let KeepRegs (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs xF = hp + 128 ∧
    c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 255 ∧
    c.data.regs xE = 2 ^ 36 - 1 ∧ c.data.regs xA = x + 1 ∧
    c.data.regs xS = 9 * (pos36 + 4) + 32 * 8 + 32
  have keep_av : ∀ {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}, KeepRegs c →
      AvoidRegs [regFp, xF, xW, xMask, xB, xE, xA, xS] code = true → KeepRegs (execs code c) :=
    fun ⟨hq, hfp, hxF, hW, hM, hB, hE, hA, hS⟩ hav =>
      let hr := execs_avoidRegs [regFp, xF, xW, xMask, xB, xE, xA, xS] _ _ hav
      ⟨by rw [execs_queries, hq], (hr regFp (by decide)).trans hfp, (hr xF (by decide)).trans hxF,
       (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
       (hr xE (by decide)).trans hE, (hr xA (by decide)).trans hA, (hr xS (by decide)).trans hS⟩
  let mA := Function.update m4 (hp_e + 2) 256
  let mB := Function.update (Function.update (Function.update (Function.update mA hp_bv hp_e)
    (hp_bv + 1) (hp_e + 2)) (hp_bv + 2) hp_bv) (hp_bv + 3) 0
  let mC := Function.update (Function.update mB tail_slot (hp_bv + 2)) (hp + 128 + 22) (hp_bv + 3)
  let mD := Function.update mC (hp + 128 + 24) k
  have dA : DetB (spec := spec) w M p oT 10
      (fun c4 => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_prep 0 c4 ∧ c4.data.mem = m4) (execs tA)
      (fun _ c1 => KeepRegs c1 ∧ c1.data.mem = mA ∧ c1.data.regs u1 = hp_e ∧
        c1.data.regs u2 = hp_e + 2 ∧ c1.data.regs u3 = hp_bv) 10 :=
    (det_straight_len tA oT 10 hbA (by simp [tA, ldScr])).mono'
      (fun c4 ⟨⟨_, _, _, _, hW, _, hB, _, _, hD, hxP, _, hxF, _⟩, hm4⟩ => by
        det_simp [tA, ldScr, sTmp3, hW, hB, hD, hxP, hxF, hhp_bv_eq, hm4]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_next; omega))
      (fun c4 _ ⟨⟨_, hq, hfp, _, hW, hM, hB, hA, hE, hD, hxP, hxS, hxF, _⟩, hm4⟩ _ => by
        simp only [Nat.sub_zero] at hxP hxS
        have hK : KeepRegs c4 := ⟨hq, hfp, hxF, hW, hM, hB, hE, hA, hxS⟩
        have hmemA : (execs tA c4).data.mem = mA := by
          det_simp [tA, mA, ldScr, sTmp3, hW, hB, hD, hxP, hxF, hm4]
          simp only [show hp_e + 3 - 1 = hp_e + 2 by omega, show 32 * 8 = 256 by decide]
        exact ⟨keep_av hK (by rfl), hmemA,
          by det_simp [tA, ldScr, sTmp3, hW, hB, hD, hxP, hxF, hm4]
             rw [ite_eq_right (by omega), hsT3_4],
          by det_simp [tA, ldScr, hD]; omega,
          by det_simp [tA, ldScr, hW, hB, hD, hhp_bv_eq]⟩) le_rfl
  have dB : DetB (spec := spec) w M p (oT + 10) 11
      (fun c1 => KeepRegs c1 ∧ c1.data.mem = mA ∧ c1.data.regs u1 = hp_e ∧
        c1.data.regs u2 = hp_e + 2 ∧ c1.data.regs u3 = hp_bv) (execs tB)
      (fun _ c2 => KeepRegs c2 ∧ c2.data.mem = mB ∧ c2.data.regs u1 = hp_bv + 3 ∧
        c2.data.regs u2 = hp_bv + 2 ∧ c2.data.regs u3 = hp_bv) 11 :=
    (det_straight_len tB (oT + 10) 11 hbB rfl).mono'
      (fun c1 ⟨_, _, hu1, hu2, hu3⟩ => by
        det_simp [tB, hu1, hu2, hu3]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_next; omega))
      (fun c1 _ ⟨hK, hm1, hu1, hu2, hu3⟩ _ => by
        have hmemB : (execs tB c1).data.mem = mB := by
          det_simp [tB, mB, hm1, hu1, hu2, hu3]
        have hu3' := execs_avoidRegs [u3] tB c1 (by rfl) u3 (by decide)
        exact ⟨keep_av hK (by rfl), hmemB,
          by det_simp [tB, hu3], by det_simp [tB, hu3], hu3'.trans hu3⟩) le_rfl
  have dC : DetB (spec := spec) w M p (oT + 21) 9
      (fun c2 => KeepRegs c2 ∧ c2.data.mem = mB ∧ c2.data.regs u1 = hp_bv + 3 ∧
        c2.data.regs u2 = hp_bv + 2 ∧ c2.data.regs u3 = hp_bv) (execs tC)
      (fun _ c3 => KeepRegs c3 ∧ c3.data.mem = mC ∧ c3.data.regs regHp = hp_bv + 4) 9 :=
    (det_straight_len tC (oT + 21) 9 hbC (by simp [tC, ldScr, stScr])).mono'
      (fun c2 ⟨hK, hm2, hu1, hu2, hu3⟩ => by
        have hxF := hK.2.2.1
        det_simp [tC, ldScr, stScr, sEntTl, hxF, hm2, hu1, hu2, hu3]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_next; omega))
      (fun c2 _ ⟨hK, hm2, hu1, hu2, hu3⟩ _ => by
        have hxF := hK.2.2.1
        have hmB_et : mB (hp + 128 + 22) = tail_slot := by
          dsimp only [mB, mA]; simp (discharger := omega) only [Function.update_of_ne, hsET_4]
        have hmemC : (execs tC c2).data.mem = mC := by
          det_simp [tC, mC, ldScr, stScr, sEntTl, hxF, hm2, hmB_et, hu1, hu2]
        exact ⟨keep_av hK (by rfl), hmemC, by det_simp [tC, ldScr, stScr, hu3]⟩) le_rfl
  have dD : DetB (spec := spec) w M p (oT + 30) 9
      (fun c3 => KeepRegs c3 ∧ c3.data.mem = mC ∧ c3.data.regs regHp = hp_bv + 4) (execs tD)
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = mD ∧
        c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp_bv + 4 ∧
        c'.data.regs xF = hp + 128 ∧ c'.data.regs xW = w ∧
        c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 255 ∧
        c'.data.regs xE = 2 ^ 36 - 1 ∧ c'.data.regs xA = x + 1 ∧
        c'.data.regs xS = 9 * (pos36 + 4) + 32 * 8 + 32 ∧
        c'.data.regs u3 = k + 1 - 1 ∧ c'.data.regs u4 = 0) 9 :=
    (det_straight_len tD (oT + 30) 9 hbD (by simp [tD, ldScr, stScr])).mono'
      (fun c3 ⟨hK, hm3, _⟩ => by
        have hxF := hK.2.2.1
        have hmC_er : mC (hp + 128 + 24) = k + 1 := by
          dsimp only [mC, mB, mA]; simp (discharger := omega) only [Function.update_of_ne, hsER_4]
        det_simp [tD, ldScr, stScr, sEntRem, hxF, hm3, hmC_er]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_next; omega))
      (fun c3 _ ⟨hK, hm3, hhp3⟩ _ => by
        have hxF := hK.2.2.1
        have hmC_er : mC (hp + 128 + 24) = k + 1 := by
          dsimp only [mC, mB, mA]; simp (discharger := omega) only [Function.update_of_ne, hsER_4]
        have hK' := keep_av (code := tD) hK (by rfl)
        have hhp' := (execs_avoidRegs [regHp] tD c3 (by rfl) regHp (by decide)).trans hhp3
        have hmemD : (execs tD c3).data.mem = mD := by
          det_simp [tD, mD, ldScr, stScr, sEntRem, hxF, hm3, hmC_er]
          simp only [show k + 1 - 1 = k by omega]
        exact ⟨hK'.1, hmemD, hK'.2.1, hhp', hK'.2.2.1, hK'.2.2.2.1, hK'.2.2.2.2.1,
          hK'.2.2.2.2.2.1, hK'.2.2.2.2.2.2.1, hK'.2.2.2.2.2.2.2.1, hK'.2.2.2.2.2.2.2.2,
          by det_simp [tD, ldScr, stScr, sEntRem, hxF, hm3, hmC_er],
          by det_simp [tD, ldScr, stScr]⟩) le_rfl
  exact seq_ex ⟨_, dA⟩ (seq_ex ⟨_, dB⟩ (seq_ex ⟨_, dC⟩ ⟨_, dD⟩))

private theorem prevTailEntry_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oT : Nat) (hbTl : BlockAt p oT prevTailEntryCode)
    (bs pbs32 : Bytes)
    (hb0 fp dst hp hpDyn x pos0 m hp_hdr q0 k j pos36 S0 g hp_e hp_bv tail_slot : Nat)
    (e_los cells : List Nat)
    (m0 m_in m_pre_hdr m_cur m_prep : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hm_le : m ≤ 2201) (hk : k + 1 ≤ m) (hj_eq : j = m - (k + 1))
    (hhd : hp + 256 ≤ hpDyn) (hhdr_ge : hpDyn + 5 ≤ hp_hdr)
    (hge_hdr : hp_hdr + 2 ≤ hp_e)
    (hhp_bv_def : hp_bv = hp_e + 4 + 255 / w)
    (hhp_next_eq : hp_hdr + 2 + (m - k) * (8 + 255 / w) = hp_bv + 4)
    (hfit_next : Fits w (hp_bv + 4))
    (hpos36_def : pos36 = pos0 + 36 * j)
    (hpos36 : pos36 + 36 ≤ bs.length)
    (hS0_def : S0 = 9 * pos36)
    (hpbs_def : pbs32 = (bs.drop (pos36 + 4)).take 32)
    (hg_def : g = rdVal w (m_cur (x + 1 + S0 / w)) (m_cur (x + 1 + S0 / w + 1)) (S0 % w) 36)
    (hg_lt : g < 2 ^ 36)
    (hsrc_lt_hp : ∀ i, i < 9 * (pos0 + 36 * m) → x + 1 + i / w < hp)
    (hlo_c : ∀ z, z < hp + 128 → m_cur z = m_in z)
    (hch_c : ∀ z, hp + 256 ≤ z → z < hpDyn → m_cur z = m_in z)
    (hsR_c : m_cur (hp + 128 + sRes) = hpDyn)
    (hm0_c : m_cur hpDyn = hpDyn + 1)
    (hm2_c : m_cur (hpDyn + 2) = hpDyn + 3)
    (hsEH_c : m_cur (hp + 128 + sEntHdr) = hp_hdr)
    (hsEC_c : m_cur (hp + 128 + sEntCnt) = m)
    (hsER_c : m_cur (hp + 128 + sEntRem) = k + 1)
    (hsET_c : m_cur (hp + 128 + sEntTl) = tail_slot)
    (hpre_c : ∀ z, z < hp_hdr → z ≠ hp + 128 + sTmp3 → z ≠ hp + 128 + sEntTl →
      z ≠ hp + 128 + sEntRem → m_cur z = m_pre_hdr z)
    (hTL_c : TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))
      hp_hdr hp_hdr (prevListPrefix bs pos0 j) e_los cells tail_slot hp_e m_cur)
    (hm_prep_0 : m_prep hp_e = 32)
    (hm_prep_1 : m_prep (hp_e + 1) = packBE32 g)
    (hm_prep_t3 : m_prep (hp + 128 + 16) = hp_e)
    (hm_prep_keep : ∀ z, z < hp_e → z ≠ hp + 128 + 16 → m_prep z = m_cur z) :
    ∃ g, DetB (spec := spec) w M p oT 39
      (Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_prep 0)
      g
      (fun _ c' => PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr k c')
      39 := by
  have hw0 : 0 < w := by omega
  have h255_div3 : 255 / w ≤ 3 := by
    have : 255 / w ≤ 255 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
    omega
  have hj_lt : j < m := by omega
  have hj_succ : m - k = j + 1 := by omega
  have hpbe_lt : packBE32 g < 2 ^ 32 := packBE32_lt hg_lt
  have htl_bounds := tailListInv_tail_lt hTL_c
  have hbv_ge : hp_e + 4 ≤ hp_bv ∧ hp_bv ≤ hp_e + 7 := by
    clear hTL_c hBlob
    generalize 255 / w = qw at h255_div3 hhp_bv_def
    omega
  have hi_lt_bv : ∀ q, q ≤ 255 / w → hp_e + 3 + q < hp_bv := by
    clear hTL_c hBlob
    intro q hq
    generalize 255 / w = qw at hq hhp_bv_def
    omega
  refine det_param_ex (fun c => c.data.mem) fun m4 => ?_
  obtain ⟨gE, hEx⟩ := prevTailEntry_exec (spec := spec) (M := M) oT hbTl pbs32 fp hp x pos36 q0 k hp_e hp_bv
      tail_slot m_cur m_prep m4 hw (by clear hTL_c hBlob; omega) (by clear hTL_c hBlob; omega)
      (by clear hTL_c hBlob; omega) htl_bounds.2 hhp_bv_def hfit_next hsER_c hsET_c hm_prep_t3
      hm_prep_keep
  refine lift_ex hEx
    (fun _ h => h)
    (fun c4 c' ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlow4, hbits4, _⟩, hm4⟩
      ⟨hq', hmem_tl, hregs_tl⟩ => ?_)
  rw [← hm4] at hmem_tl
  simp only [Nat.sub_zero] at hbits4
  have hmem_tl_ne : ∀ z, z ≠ hp + 128 + 24 → z ≠ hp + 128 + 22 → z ≠ tail_slot →
      z ≠ hp_bv + 3 → z ≠ hp_bv + 2 → z ≠ hp_bv + 1 → z ≠ hp_bv → z ≠ hp_e + 2 →
      c'.data.mem z = c4.data.mem z := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8
    rw [hmem_tl,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6,
      Function.update_of_ne h7, Function.update_of_ne h8]
  have hkeep_below_e : ∀ z, z < hp_e → z ≠ hp + 128 + sTmp3 → z ≠ hp + 128 + sEntTl →
      z ≠ hp + 128 + sEntRem → z ≠ tail_slot → c'.data.mem z = m_cur z := by
    clear hTL_c hBlob hregs_tl
    intro z hz h1 h2 h3 h4
    simp only [sTmp3, sEntTl, sEntRem] at h1 h2 h3
    rw [hmem_tl_ne z h3 h2 h4 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (hlow4 z (by omega)).trans (hm_prep_keep z hz h1)
  have hOut_tl : OutInv fp hp hpDyn q0 m_in (hp_hdr + 2 + (m - k) * (8 + 255 / w)) c' := by
    clear hTL_c hBlob
    refine ⟨hq', hregs_tl.1, by rw [hregs_tl.2.1, hhp_next_eq], hregs_tl.2.2.1,
      hhd, by rw [hhp_next_eq]; omega,
      (hkeep_below_e _ (by unfold sRes; omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)
        (by unfold sRes; omega)).trans hsR_c,
      (hkeep_below_e _ (by omega) (by unfold sTmp3; omega) (by unfold sEntTl; omega)
        (by unfold sEntRem; omega) (by omega)).trans hm0_c,
      (hkeep_below_e _ (by omega) (by unfold sTmp3; omega) (by unfold sEntTl; omega)
        (by unfold sEntRem; omega) (by omega)).trans hm2_c,
      fun z hz => (hkeep_below_e z (by omega) (by unfold sTmp3; omega) (by unfold sEntTl; omega)
        (by unfold sEntRem; omega) (by omega)).trans (hlo_c z hz),
      fun z hz1 hz2 => (hkeep_below_e z (by omega) (by unfold sTmp3; omega)
        (by unfold sEntTl; omega) (by unfold sEntRem; omega) (by omega)).trans (hch_c z hz1 hz2)⟩
  refine ⟨by clear hTL_c; omega, hOut_tl,
    hregs_tl.2.2.2.1, hregs_tl.2.2.2.2.1, hregs_tl.2.2.2.2.2.1, hregs_tl.2.2.2.2.2.2.1,
    hregs_tl.2.2.2.2.2.2.2.1,
    by clear hTL_c; rw [hregs_tl.2.2.2.2.2.2.2.2.1, hj_succ, hpos36_def]; omega,
    by clear hTL_c; rw [hregs_tl.2.2.2.2.2.2.2.2.2.1]; omega,
    hregs_tl.2.2.2.2.2.2.2.2.2.2,
    (hkeep_below_e _ (by clear hTL_c; unfold sEntHdr; omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)
      (by clear hTL_c; unfold sEntHdr; omega)).trans hsEH_c,
    (hkeep_below_e _ (by clear hTL_c; unfold sEntCnt; omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)
      (by clear hTL_c; unfold sEntCnt; omega)).trans hsEC_c,
    by rw [hmem_tl]; exact Function.update_self ..,
    fun z hz h1 h2 h3 =>
      (hkeep_below_e z (by clear hTL_c; omega) h1 h2 h3 (by clear hTL_c; omega)).trans
        (hpre_c z hz h1 h2 h3),
    ?_⟩
  clear hregs_tl hOut_tl
  have harith_e : 0 < hp_e ∧ hp_e + 2 ≤ hp_bv + 2 ∧ 0 < hp_e + 2 ∧ hp_e ≤ hp_e + 2 ∧
      0 < hp_bv ∧ hp_e ≤ hp_bv ∧ hp_e + 2 ≤ hp_bv := by
    clear hTL_c hBlob; omega
  set m1 := Function.update c'.data.mem tail_slot (m_cur tail_slot)
  have hm1_ne : ∀ z, z ≠ tail_slot → m1 z = c'.data.mem z := by
    intro z hne; dsimp only [m1]; exact Function.update_of_ne hne _ _
  have hag_m1 : AgreeOn hp_hdr hp_e m_cur m1 := by
    clear hTL_c hBlob
    intro z hz1 hz2
    by_cases hzt : z = tail_slot
    · subst hzt; dsimp only [m1]; exact Function.update_self ..
    · rw [hm1_ne z hzt]
      exact hkeep_below_e z hz2 (by unfold sTmp3; omega) (by unfold sEntTl; omega)
        (by unfold sEntRem; omega) hzt
  have hTL_m1 := tailListInv_transfer hTL_c hag_m1 le_rfl
  clear hTL_c hag_m1
  have hm1_hi : ∀ z, hp_e ≤ z → c'.data.mem z = m1 z := by
    clear hTL_m1 hBlob
    intro z hz; exact (hm1_ne z (by omega)).symm
  clear_value m1
  have hm1_e0 : m1 hp_e = 32 := by
    clear hTL_m1 hBlob
    rw [← hm1_hi hp_e le_rfl, hmem_tl_ne hp_e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (hlow4 hp_e (by omega)).trans hm_prep_0
  have hm1_e1_raw : m1 (hp_e + 1) = packBE32 g := by
    clear hTL_m1 hBlob
    rw [← hm1_hi (hp_e + 1) (by omega), hmem_tl_ne (hp_e + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (hlow4 (hp_e + 1) (by omega)).trans hm_prep_1
  have hm1_e2_raw : m1 (hp_e + 2) = 256 := by
    clear hTL_m1 hBlob; rw [← hm1_hi (hp_e + 2) harith_e.2.2.2.1, hmem_tl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hm1_bv0 : m1 hp_bv = hp_e := by
    clear hTL_m1 hBlob; rw [← hm1_hi hp_bv harith_e.2.2.2.2.2.1, hmem_tl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hm1_bv1 : m1 (hp_bv + 1) = hp_e + 2 := by
    clear hTL_m1 hBlob; rw [← hm1_hi (hp_bv + 1) (by omega), hmem_tl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hcell0 : c'.data.mem (hp_bv + 2) = hp_bv := by
    clear hTL_m1 hBlob; rw [hmem_tl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hcell_tl : c'.data.mem tail_slot = hp_bv + 2 := by
    clear hTL_m1 hBlob; rw [hmem_tl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hret_tl : c'.data.mem (hp + 128 + sEntTl) = hp_bv + 3 := by
    clear hTL_m1 hBlob; rw [hmem_tl]; dsimp only [sEntTl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hsb_bv : ∀ i, i < 256 → sb w m1 (hp_e + 2 + 1) i = sb w c4.data.mem (hp_e + 3) i := by
    clear hTL_m1 hBlob
    intro i hi256
    have hi_div : i / w ≤ 255 / w := Nat.div_le_div_right (by omega)
    have hlt_bv := hi_lt_bv (i / w) hi_div
    unfold sb
    generalize i / w = q at hlt_bv ⊢
    rw [show hp_e + 2 + 1 = hp_e + 3 by omega,
      ← hm1_hi (hp_e + 3 + q) (by omega),
      hmem_tl_ne (hp_e + 3 + q) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
  let b0 := bs[pos36]'(by clear hTL_m1 hBlob; omega)
  let b1 := bs[pos36 + 1]'(by clear hTL_m1 hBlob; omega)
  let b2 := bs[pos36 + 2]'(by clear hTL_m1 hBlob; omega)
  let b3 := bs[pos36 + 3]'(by clear hTL_m1 hBlob; omega)
  have hsub4_0 : (bs.drop pos36).take 4 = [b0, b1, b2, b3] := by
    clear hTL_m1 hBlob
    refine List.ext_getElem (by rw [List.length_take, List.length_drop]; simp; omega)
      fun u hu1 hu2 => ?_
    rw [List.getElem_take, List.getElem_drop]
    have hu4 : u < 4 := by simp only [List.length_cons, List.length_nil] at hu2; omega
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl <;> simp [b0, b1, b2, b3]
  have hg_bits0 : ∀ u (hu : u < 36), g.testBit u =
      (fl [b0, b1, b2, b3])[u]'(by rw [fl_length]; simp; omega) := by
    clear hTL_m1
    intro u hu
    rw [hg_def, rdVal_sb hw0 m_cur (x + 1) S0 36 u (by omega) hu]
    have hsb0 : sb w m_cur (x + 1) (S0 + u) = sb w m0 (x + 1) (S0 + u) := by
      unfold sb
      have hlt_hp := hsrc_lt_hp (S0 + u) (by clear hBlob; omega)
      rw [hlo_c _ (by clear hBlob; omega),
        hlow0 _ hlt_hp (by have := hBlob.2.1; generalize (S0 + u) / w = q; clear hBlob; omega)]
    rw [hsb0, hS0_def, sb_slice_eq hw0 hBlob (slice := [b0, b1, b2, b3])
      (by clear hBlob; simp; omega) hsub4_0 (by clear hBlob; simp; omega)]
    rw [encode_eq_fl [b0, b1, b2, b3], List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by clear hBlob; rw [List.length_append, fl_length]; simp; omega),
      Option.getD_some, List.getElem_append_left (by clear hBlob; rw [fl_length]; simp; omega)]
  have hm1_e1 : m1 (hp_e + 1) = (e2eReadU32BE ((bs.drop pos36).take 4)).toNat := by
    rw [hsub4_0, ← packBE32_eq_e2eReadU32BE hg_lt hg_bits0,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpbe_lt, hm1_e1_raw]
  have hRU32 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_e (hp_bv + 2) m1
      U32 (e2eReadU32BE ((bs.drop pos36).take 4)) hp_e :=
    u32_repr hw m1 hp_e (hp_bv + 2) hp_e _ harith_e.1 le_rfl harith_e.2.1 hm1_e0 hm1_e1
  have hwf256 : wordsFor w (deframe 32 pbs32).length = 255 / w + 1 := by
    rw [deframe_length, wordsFor_eq hw0 (by decide)]
  have hbv_end_le : hp_e + 2 + 1 + wordsFor w (deframe 32 pbs32).length ≤ hp_bv + 2 := by
    rw [hwf256]; clear hTL_m1 hRU32 hBlob hm1_e1 hg_bits0 hsub4_0; omega
  have hBlobBv : BlobAt w m1 hp_e (hp_bv + 2) (hp_e + 2) (deframe 32 pbs32) := by
    refine ⟨by rw [deframe_length, hm1_e2_raw], harith_e.2.2.2.1, hbv_end_le, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]
    intro i hi
    have hi256 : i < 256 := by rw [deframe_length] at hi; exact hi
    rw [hsb_bv i hi256]
    exact hbits4 i hi256
  have hRBv : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_e (hp_bv + 2) m1
      BV256 (bytesToKey32 pbs32) (hp_e + 2) :=
    bv256_repr hw pbs32 harith_e.2.2.1 hBlobBv
  have hREnt : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_e (hp_bv + 2) m1
      (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) (prevEntryAt bs pos0 j) hp_bv := by
    have hpe_eq : prevEntryAt bs pos0 j =
        (e2eReadU32BE ((bs.drop pos36).take 4), bytesToKey32 pbs32) := by
      unfold prevEntryAt; rw [← hpos36_def, hpbs_def]
    rw [hpe_eq]
    exact repr_prod_mk hRU32 hRBv hm1_bv0 hm1_bv1 harith_e.2.2.2.2.1 harith_e.2.2.2.2.2.1 le_rfl
  have hsnoc := tailListInv_snoc hTL_m1 (by clear hTL_m1 hBlob; omega) hREnt hcell0 hcell_tl
    (fun z _ _ hne => (hm1_ne z hne).symm)
  rw [← prevListPrefix_succ, ← hj_succ, ← hhp_next_eq] at hsnoc
  exact ⟨hp_bv + 3, e_los ++ [hp_e], cells ++ [hp_bv + 2], hret_tl, hsnoc⟩

private def prevPrepBvCode : List (RAMInstr numRegs) :=
  [.const u5 36, .bin .add xS xS u5,
   .copy u2 regHp, .const u3 32, .store u2 u3,
   .const u4 1, .bin .add u3 u2 u4, .store u3 u1,
   .const u4 2, .bin .add regHp regHp u4] +++
  stScr sTmp3 u2 +++
  [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP,
   .bin .add regHp xB u4]

private theorem prevPrepBv_det (oP : Nat) (hbPr : BlockAt p oP prevPrepBvCode)
    (bs pbs32 : Bytes) (fp hp x pos36 S0 hp_e hp_bv q0 pbe : Nat)
    (m_cur : Nat → Nat)
    (hw : 64 ≤ w) (hpos36 : pos36 + 36 ≤ bs.length)
    (hS0_def : S0 = 9 * pos36)
    (hhd_e : hp + 160 ≤ hp_e)
    (hbv_ge : hp_e + 4 ≤ hp_bv)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfit_next : Fits w (hp_bv + 4)) :
    let m_prep :=
      Function.update
        (Function.update
          (Function.update
            (Function.update m_cur hp_e 32)
            (hp_e + 1) pbe)
          (hp + 128 + sTmp3) hp_e)
        (hp_e + 3) 0
    DetB (spec := spec) w M p oP 18
      (fun c2 => c2.queries = q0 ∧ c2.data.mem = m_cur ∧
        c2.data.regs regFp = fp ∧ c2.data.regs regHp = hp_e ∧
        c2.data.regs xF = hp + 128 ∧ c2.data.regs xW = w ∧
        c2.data.regs xMask = 2 ^ w - 1 ∧ c2.data.regs xB = 255 ∧
        c2.data.regs xE = 2 ^ 36 - 1 ∧ c2.data.regs xA = x + 1 ∧
        c2.data.regs xS = S0 ∧ c2.data.regs u1 = pbe)
      (execs prevPrepBvCode)
      (fun _ c3 => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_prep 8 c3) 18 := by
  intro m_prep
  refine (det_straight_len prevPrepBvCode oP 18 hbPr (by simp [prevPrepBvCode])).mono'
    (fun c2 ⟨_, _, _, hhp, hxF, _, _, hxB, _, _, hxS, _⟩ => by
      simp +decide only [prevPrepBvCode, stScr, sTmp3, List.cons_append, List.nil_append,
        SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        reg_upd_apply, ite_true, ite_false, hhp, hxF, hxB, hxS, true_and, and_true]
      exact ⟨fits_64 hw (by decide), fits_mono hfBs (by omega),
        fits_64 hw (by decide), fits_64 hw (by decide),
        fits_mono hfit_next (by omega),
        fits_64 hw (by decide),
        fits_mono hfit_next (by omega),
        fits_64 hw (by decide),
        fits_mono hfit_next (by omega),
        fits_64 hw (by decide),
        fits_mono hfit_next (by omega),
        fits_64 hw (by decide), fits_64 hw (by decide)⟩)
    (fun c2 _ ⟨hq, hm, hfp, hhp, hxF, hW, hM, hB, hE, hA, hxS, hu1⟩ _ => ?_) le_rfl
  set c3 := execs prevPrepBvCode c2
  have hq3 : c3.queries = q0 := by simp [c3, prevPrepBvCode, stScr, execs_queries, hq]
  have hm3 : c3.data.mem = m_prep := by
    simp +decide only [c3, m_prep, prevPrepBvCode, stScr, sTmp3, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, reg_upd_apply,
      ite_true, ite_false, hm, hhp, hxF, hu1]
  have hregs3 : c3.data.regs regFp = fp ∧ c3.data.regs regHp = 256 ∧
      c3.data.regs xW = w ∧ c3.data.regs xMask = 2 ^ w - 1 ∧
      c3.data.regs xB = 255 ∧ c3.data.regs xA = x + 1 ∧
      c3.data.regs xE = 2 ^ 36 - 1 ∧ c3.data.regs xD = hp_e + 2 + 1 ∧
      c3.data.regs xP = 0 ∧ c3.data.regs xS = S0 + 36 ∧
      c3.data.regs xF = hp + 128 := by
    simp +decide only [c3, prevPrepBvCode, stScr, List.cons_append, List.nil_append,
      execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, reg_upd_apply,
      ite_true, ite_false, hfp, hB, hW, hM, hA, hE, hhp, hxS, hxF, and_self]
  clear_value c3
  refine ⟨le_rfl, hq3,
    hregs3.1, hregs3.2.1, hregs3.2.2.1, hregs3.2.2.2.1, hregs3.2.2.2.2.1,
    hregs3.2.2.2.2.2.1, hregs3.2.2.2.2.2.2.1,
    hregs3.2.2.2.2.2.2.2.1,
    by simpa only [Nat.sub_self, Nat.mul_zero] using hregs3.2.2.2.2.2.2.2.2.1,
    by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
       rw [hregs3.2.2.2.2.2.2.2.2.2.1]; omega,
    hregs3.2.2.2.2.2.2.2.2.2.2,
    fun z _ => by rw [hm3],
    fun i hi => by simp at hi,
    by rw [hm3]; simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_mod,
      Nat.pow_zero, Nat.add_zero]; dsimp only [m_prep]; rw [Function.update_self]; decide⟩

private theorem prevEntryLoop_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oL : Nat) (hb : BlockAt p oL (prevEntryLoop oL))
    (bs : Bytes) (hb0 fp dst hp hpDyn x pos0 m hp_hdr q0 : Nat) (m0 m_in m_pre_hdr : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hm_le : m ≤ 2201)
    (hpos_valid : pos0 + 36 * m ≤ bs.length)
    (hhd : hp + 256 ≤ hpDyn)
    (hhdr_ge : hpDyn + 5 ≤ hp_hdr)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_hdr + 2 + m * (8 + 255 / w))) :
    ∃ g, DetB (spec := spec) w M p oL 149
      (PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr m) g
      (fun _ c' => PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr 0 c')
      (m * 535 + 1) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have h255_div0 : 0 ≤ 255 / w := Nat.zero_le _
  have h255_div3 : 255 / w ≤ 3 := by
    have : 255 / w ≤ 255 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
    omega
  have h256_eq : 256 / w = 255 / w + (if 256 % w = 0 then 1 else 0) ∨ 256 / w ≤ 4 := by
    right
    have : 256 / w ≤ 256 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
    omega
  have h256_div_le : 256 / w ≤ 4 := by
    have : 256 / w ≤ 256 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
    omega
  have hsrc_lt_hp : ∀ i, i < 9 * (pos0 + 36 * m) → x + 1 + i / w < hp := by
    intro i hi
    have hbl : (BitCodec.encode bs).length = 9 * bs.length + 1 := enc_len bs
    have hdiv : i / w < wordsFor w (BitCodec.encode bs).length :=
      div_lt_wordsFor hw0 (by rw [hbl]; omega)
    have hbw := hBlob.2.2.1
    generalize i / w = q at hdiv ⊢
    omega
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 147 (by simpa [prevEntryLoop, show oL + 149 = oL + 147 + 2 by omega] using hb)
  have hbBodyR : BlockAt p (oL + 1)
      (rd36FastCode ++ (packBE32Code ++ (prevPrepBvCode ++
        (bv256Loop (oL + 54) ++ prevTailEntryCode)))) := by
    have hEq : prevEntryBody (oL + 1) =
        rd36FastCode ++ (packBE32Code ++ (prevPrepBvCode ++
          (bv256Loop (oL + 54) ++ prevTailEntryCode))) := by
      simp only [prevEntryBody, prevPrepBvCode, prevTailEntryCode, List.append_assoc,
        show oL + 1 + 53 = oL + 54 by omega]
    exact hEq ▸ hbBody
  obtain ⟨hbRd, rB1⟩ := blk_split (oB := oL + 17) hbBodyR
  obtain ⟨hbPk, rB2⟩ := blk_split (oB := oL + 36) rB1
  obtain ⟨hbPr, rB3⟩ := blk_split (oB := oL + 54) rB2
    (ho := by simp only [prevPrepBvCode, List.length_append, List.length_cons, List.length_nil,
      stScr_length])
  obtain ⟨hbBv, hbTl⟩ := blk_split (oB := oL + 109) rB3
  clear hb hbBody hbBodyR rB1 rB2 rB3
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 147
      (PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr (k + 1)) gB
      (fun _ c' => PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr k c')
      533 := by
    intro k
    by_cases hk : k + 1 ≤ m
    swap
    · exact detVacEx fun _ h => hk h.1
    refine detParamWit (fun c => c.data.mem) fun m_cur hmw => ?_
    obtain ⟨cw, ⟨_, ⟨_, _, _, _, _, _, hsR_c, hm0_c, hm2_c, hlo_c, hch_c⟩, _, _, _, _, _, _, _, _,
      hsEH_c, hsEC_c, hsER_c, hpre_c, tail_slot, e_los, cells, hsET_c, hTL_c⟩, hm_cw⟩ := hmw
    rw [hm_cw] at hsR_c hm0_c hm2_c hlo_c hch_c hsEH_c hsEC_c hsER_c hpre_c hsET_c hTL_c
    set j := m - (k + 1)
    have hj_lt : j < m := by omega
    have hj_succ : m - k = j + 1 := by omega
    set stride := 8 + 255 / w
    have hstride_ge : 8 ≤ stride := by dsimp only [stride]; omega
    set hp_e := hp_hdr + 2 + j * stride
    set hp_bv := hp_e + 4 + 255 / w
    have hhp_next_eq : hp_hdr + 2 + (m - k) * stride = hp_bv + 4 := by
      rw [hj_succ, Nat.add_mul, Nat.one_mul]; dsimp only [hp_bv, hp_e, stride]; omega
    have hje_le : j * stride + stride ≤ m * stride := by
      have := Nat.mul_le_mul_right stride (show j + 1 ≤ m by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hfit_next : Fits w (hp_bv + 4) :=
      fits_mono hfh (by dsimp only [hp_bv, hp_e, stride] at hje_le ⊢; omega)
    have h256_le_bv : 256 / w ≤ 255 / w + 1 := by
      have h1 := Nat.div_add_mod 256 w; have h2 := Nat.div_add_mod 255 w
      have hr1 := Nat.mod_lt 256 hw0; have hr2 := Nat.mod_lt 255 hw0
      by_contra hgt
      have hmul : w * (255 / w + 2) ≤ w * (256 / w) := Nat.mul_le_mul_left w (by omega)
      rw [Nat.mul_add, Nat.mul_two] at hmul; omega
    have hfit_bv : Fits w (hp_e + 3 + 256 / w + 1) := fits_mono hfit_next (by dsimp only [hp_bv]; omega)
    set pos36 := pos0 + 36 * j
    have hpos36 : pos36 + 36 ≤ bs.length := by dsimp only [pos36]; omega
    set S0 := 9 * pos36
    obtain ⟨g, hg_def⟩ : ∃ g, g = rdVal w (m_cur (x + 1 + S0 / w)) (m_cur (x + 1 + S0 / w + 1)) (S0 % w) 36 := ⟨_, rfl⟩
    have hg_lt : g < 2 ^ 36 := hg_def ▸ rdVal_lt _ _ _ 36 (by omega)
    have hfa0 : Fits w (x + 1 + S0 / w + 1) := by
      have hlt := hsrc_lt_hp S0 (by dsimp only [S0, pos36]; omega)
      exact fits_mono hfit_next (by generalize S0 / w = q at hlt; dsimp only [hp_bv, hp_e]; omega)
    have hfS0 : Fits w S0 := fits_mono hfBs (by dsimp only [S0, pos36]; omega)
    set pbs32 := (bs.drop (pos36 + 4)).take 32
    have hge_hdr : hp_hdr + 2 ≤ hp_e := by dsimp only [hp_e]; omega
    let m_prep := Function.update (Function.update (Function.update (Function.update m_cur hp_e 32)
      (hp_e + 1) (packBE32 g)) (hp + 128 + sTmp3) hp_e) (hp_e + 3) 0
    have hlow_prep : ∀ a, a < hp → a ≠ fp + dst → m_prep a = m0 a := fun a ha hne => by
      clear hTL_c hBlob; dsimp only [m_prep, sTmp3]
      simp (discharger := omega) only [Function.update_of_ne]
      exact (hlo_c a (by omega)).trans (hlow0 a ha hne)
    -- 1. rd36Fast + packBE32 + prevPrepBvCode (16 + 19 + 18 = 53 instrs at oL + 1 .. oL + 54)
    have dRd := rd36Fast_det (spec := spec) (M := M) (oL + 1) hbRd (x + 1) S0 hw hfa0 hfS0
    have dPk := packBE32_det (spec := spec) (M := M) (oL + 17) hbPk g hw hg_lt
    have dPr := prevPrepBv_det (spec := spec) (M := M) (oL + 36) hbPr bs pbs32 fp hp x pos36 S0
      hp_e hp_bv q0 (packBE32 g) m_cur hw hpos36 rfl
      (by clear hTL_c hBlob; dsimp only [hp_e]; omega)
      (by clear hTL_c hBlob; dsimp only [hp_bv]; omega)
      hfBs hfit_next
    have sPrep : ∃ g0, DetB (spec := spec) w M p (oL + 1) 53
        (fun c => PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr (k + 1) c ∧
          c.data.mem = m_cur) g0
        (fun _ c3 => Bv256Inv w fp hp x pos36 hp_e q0 pbs32 m_prep 8 c3) 53 := by
      have sRd0 : ∃ g1, DetB (spec := spec) w M p (oL + 1) 16
          (fun c => PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr (k + 1) c ∧
            c.data.mem = m_cur) g1
          (fun _ c1 => c1.queries = q0 ∧ c1.data.mem = m_cur ∧
            c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp_e ∧
            c1.data.regs xF = hp + 128 ∧ c1.data.regs xW = w ∧
            c1.data.regs xMask = 2 ^ w - 1 ∧ c1.data.regs xB = 255 ∧
            c1.data.regs xE = 2 ^ 36 - 1 ∧ c1.data.regs xA = x + 1 ∧
            c1.data.regs xS = S0 ∧ c1.data.regs u3 = g ∧ c1.data.regs u4 = 1) 16 :=
        lift_ex dRd
          (fun _ ⟨⟨_, _, hW, hM, _, hE, hA, hS, _⟩, _⟩ => ⟨hW, hM, hA, hS, hE⟩)
          (by
            rintro _ c1 ⟨⟨_, ⟨hq, hfp, hhp, hxF, _⟩, hW, hM, hB, hE, hA, hS, _⟩, hm⟩
              ⟨hq1, hm1, hK1, hu3, hu4⟩
            exact ⟨hq1.trans hq, hm1.trans hm,
              (hK1 regFp (by decide)).trans hfp,
              (hK1 regHp (by decide)).trans hhp,
              (hK1 xF (by decide)).trans hxF,
              (hK1 xW (by decide)).trans hW,
              (hK1 xMask (by decide)).trans hM,
              (hK1 xB (by decide)).trans hB,
              (hK1 xE (by decide)).trans hE,
              (hK1 xA (by decide)).trans hA,
              (hK1 xS (by decide)).trans hS,
              by rw [hm, ← hg_def] at hu3; exact hu3,
              hu4⟩)
      have sPk0 : ∃ g2, DetB (spec := spec) w M p (oL + 17) 19
          (fun c1 => c1.queries = q0 ∧ c1.data.mem = m_cur ∧
            c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp_e ∧
            c1.data.regs xF = hp + 128 ∧ c1.data.regs xW = w ∧
            c1.data.regs xMask = 2 ^ w - 1 ∧ c1.data.regs xB = 255 ∧
            c1.data.regs xE = 2 ^ 36 - 1 ∧ c1.data.regs xA = x + 1 ∧
            c1.data.regs xS = S0 ∧ c1.data.regs u3 = g ∧ c1.data.regs u4 = 1) g2
          (fun _ c2 => c2.queries = q0 ∧ c2.data.mem = m_cur ∧
            c2.data.regs regFp = fp ∧ c2.data.regs regHp = hp_e ∧
            c2.data.regs xF = hp + 128 ∧ c2.data.regs xW = w ∧
            c2.data.regs xMask = 2 ^ w - 1 ∧ c2.data.regs xB = 255 ∧
            c2.data.regs xE = 2 ^ 36 - 1 ∧ c2.data.regs xA = x + 1 ∧
            c2.data.regs xS = S0 ∧ c2.data.regs u1 = packBE32 g) 19 :=
        lift_ex dPk
          (fun _ ⟨_, _, _, _, _, _, _, hB, _, _, _, hu3, hu4⟩ => ⟨hu3, hu4, hB⟩)
          (by
            rintro _ c2 ⟨hq, hm, hfp, hhp, hxF, hW, hM, hB, hE, hA, hS, _, _⟩
              ⟨hq2, hm2, hK2, hu1⟩
            exact ⟨hq2.trans hq, hm2.trans hm,
              (hK2 regFp (by decide)).trans hfp,
              (hK2 regHp (by decide)).trans hhp,
              (hK2 xF (by decide)).trans hxF,
              (hK2 xW (by decide)).trans hW,
              (hK2 xMask (by decide)).trans hM,
              (hK2 xB (by decide)).trans hB,
              (hK2 xE (by decide)).trans hE,
              (hK2 xA (by decide)).trans hA,
              (hK2 xS (by decide)).trans hS,
              hu1⟩)
      exact seq_ex sRd0 (seq_ex sPk0 ⟨execs prevPrepBvCode, dPr⟩)
    clear hbRd hbPk hbPr dRd dPk dPr
    -- 2. bv256Loop (55 instrs at oL + 54, 441 steps)
    have sBv := bv256Loop_det (spec := spec) (M := M) (oL + 54) hbBv bs hb0 fp dst hp x pos36
      hp_e q0 m0 m_prep hw hdst_hb0 hlow_prep hBlob hpos36
      (by clear hTL_c hBlob sPrep; dsimp only [hp_e]; omega) hfBs hfit_bv
    clear hbBv
    -- 3. prevTailEntryCode (39 instrs at oL + 109)
    have hm_prep_0 : m_prep hp_e = 32 := by
      clear hTL_c hBlob sPrep sBv
      dsimp only [m_prep]
      rw [Function.update_of_ne (by dsimp only [hp_e]; omega),
        Function.update_of_ne (by unfold sTmp3; dsimp only [hp_e]; omega),
        Function.update_of_ne (by dsimp only [hp_e]; omega), Function.update_self]
    have hm_prep_1 : m_prep (hp_e + 1) = packBE32 g := by
      clear hTL_c hBlob sPrep sBv
      dsimp only [m_prep]
      rw [Function.update_of_ne (by dsimp only [hp_e]; omega),
        Function.update_of_ne (by unfold sTmp3; dsimp only [hp_e]; omega),
        Function.update_self]
    have hm_prep_t3 : m_prep (hp + 128 + 16) = hp_e := by
      clear hTL_c hBlob sPrep sBv
      dsimp only [m_prep, sTmp3]
      rw [Function.update_of_ne (by dsimp only [hp_e]; omega), Function.update_self]
    have hm_prep_keep : ∀ z, z < hp_e → z ≠ hp + 128 + 16 → m_prep z = m_cur z := by
      clear hTL_c hBlob sPrep sBv
      intro z hz hne
      dsimp only [m_prep, sTmp3]
      rw [Function.update_of_ne (by omega), Function.update_of_ne hne,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have dTl := prevTailEntry_det (spec := spec) (M := M) ℓ Pt (oL + 109) hbTl bs pbs32
      hb0 fp dst hp hpDyn x pos0 m hp_hdr q0 k j pos36 S0 g hp_e hp_bv tail_slot e_los cells
      m0 m_in m_pre_hdr m_cur m_prep hw hdst_hb0 hlow0 hBlob hm_le hk rfl hhd hhdr_ge hge_hdr
      rfl hhp_next_eq hfit_next rfl hpos36 rfl rfl hg_def hg_lt hsrc_lt_hp
      hlo_c hch_c hsR_c hm0_c hm2_c hsEH_c hsEC_c hsER_c hsET_c hpre_c hTL_c
      hm_prep_0 hm_prep_1 hm_prep_t3 hm_prep_keep
    exact seq_ex (seq_ex sPrep sBv) dTl
  exact det_loop_ex (.eq u3 u4)
    (PrevLoopInv ℓ Pt w fp hp hpDyn x pos0 m hp_hdr q0 bs m_in m_pre_hdr) hbr hjmp
    (fun _ _ _ hI => hI)
    (fun c _ hI => by
      obtain ⟨-, -, -, -, -, -, -, -, hu3, hu4, -⟩ := hI
      simp [condHolds, hu3, hu4])
    (fun k c _ hI => by
      obtain ⟨_, -, -, -, -, -, -, -, hu3, hu4, -⟩ := hI
      simp [condHolds, hu3, hu4])
    hBody m (by omega)

private def dirHeapInc (w : Nat) (d : FlatDir) : Nat :=
  if d.present = 1 then
    let m := min 2201 (d.prev.len / 36)
    2 + ((9 * min d.next.len 64) / w + 2) + 2 + m * (8 + 255 / w) +
      ((9 * min (d.prev.len - 36 * m) 35) / w + 2) + 7
  else 0

private theorem dirHeapInc_le {d : FlatDir} (hw : 64 ≤ w) : dirHeapInc w d ≤ 24250 := by
  unfold dirHeapInc
  split_ifs with hp1
  · dsimp only
    set m := min 2201 (d.prev.len / 36)
    have hm_le : m ≤ 2201 := Nat.min_le_left _ _
    have hd1 : (9 * min d.next.len 64) / w ≤ 9 := by
      have : 9 * min d.next.len 64 ≤ 576 := by omega
      have := Nat.div_le_div this hw (by decide : 64 ≠ 0); omega
    have hd2 : 255 / w ≤ 3 := by
      have : 255 / w ≤ 255 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0); omega
    have hm_mul : m * (8 + 255 / w) ≤ 2201 * 11 :=
      Nat.mul_le_mul hm_le (by omega)
    have hd3 : (9 * min (d.prev.len - 36 * m) 35) / w ≤ 4 := by
      have : 9 * min (d.prev.len - 36 * m) 35 ≤ 315 := by omega
      have := Nat.div_le_div this hw (by decide : 64 ≠ 0); omega
    omega
  · omega

private def dirSpineTailCode : List (RAMInstr numRegs) :=
  [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
  ldScr sDirCtr u4 +++
  [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sDirNxt u1 +++
  [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sEntHdr u1 +++
  [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
   .const u4 7, .bin .add regHp u3 u4, .copy u2 u3]

private theorem dirSpineTail_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oT : Nat) (hbT : BlockAt p oT dirSpineTailCode)
    (fp hp hpDyn q0 hp_cur hp_d1 hp_hdr hp_d3 hp_d4 : Nat) (m_in m_pre : Nat → Nat)
    (ctrV : BitVec 32) (nxtBs : Bytes)
    (entries : List (BitVec 32 × BitVec 256)) (tailBs : Bytes)
    (hw : 64 ≤ w) (hle_cur : hp_cur ≤ hp_d4) (hfit4 : Fits w (hp_d4 + 7)) :
    ∃ gT, DetB (spec := spec) w M p oT 32
      (fun cT => OutInv fp hp hpDyn q0 m_in hp_d4 cT ∧ BitRegs w cT ∧
        cT.data.regs u2 = hp_d3 ∧
        cT.data.mem (hp + 128 + sDirCtr) = hp_cur ∧
        cT.data.mem (hp + 128 + sDirNxt) = hp_d1 ∧
        cT.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → cT.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem
          U32 ctrV hp_cur ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem
          (B 32) nxtBs hp_d1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem
          (.list spqrPrevEntryT) entries hp_hdr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem
          (B 32) tailBs hp_d3) gT
      (fun _ c' => OutInv fp hp hpDyn q0 m_in (hp_d4 + 7) c' ∧ BitRegs w c' ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur (hp_d4 + 7) c'.data.mem
          (.opt spqrDirT) (some (ctrV, (nxtBs, (entries, tailBs)))) (c'.data.regs u2))
      32 := by
  have hw16 : 16 ≤ w := by omega
  let dsA : List (RAMInstr numRegs) :=
    [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++ ldScr sDirCtr u4 +++
    [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
    ldScr sDirNxt u1 +++ [.store u4 u1]
  let dsB : List (RAMInstr numRegs) :=
    [.const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
    ldScr sEntHdr u1 +++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
     .const u4 7, .bin .add regHp u3 u4, .copy u2 u3]
  have hbR : BlockAt p oT (dsA ++ dsB) := by
    simpa only [dirSpineTailCode, dsA, dsB, List.append_assoc, List.cons_append, List.nil_append] using hbT
  obtain ⟨hbA, hbB⟩ := blk_split (oB := oT + 17) hbR (ho := by simp [dsA, ldScr_length])
  have dA : DetB (spec := spec) w M p oT 17
      (fun cT => OutInv fp hp hpDyn q0 m_in hp_d4 cT ∧ BitRegs w cT ∧ cT.data.regs u2 = hp_d3 ∧
        cT.data.mem (hp + 128 + sDirCtr) = hp_cur ∧ cT.data.mem (hp + 128 + sDirNxt) = hp_d1 ∧
        cT.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → cT.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem U32 ctrV hp_cur ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (B 32) nxtBs hp_d1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (.list spqrPrevEntryT) entries hp_hdr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (B 32) tailBs hp_d3)
      (execs dsA)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_d4 c1 ∧ BitRegs w c1 ∧
        c1.data.regs u3 = hp_d4 ∧ c1.data.regs u2 = hp_d3 ∧ c1.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
        c1.data.mem hp_d4 = hp_d4 + 1 ∧ c1.data.mem (hp_d4 + 1) = hp_cur ∧
        c1.data.mem (hp_d4 + 2) = hp_d4 + 3 ∧ c1.data.mem (hp_d4 + 3) = hp_d1 ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c1.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem U32 ctrV hp_cur ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (B 32) nxtBs hp_d1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (.list spqrPrevEntryT) entries hp_hdr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (B 32) tailBs hp_d3) 17 :=
    (det_straight_len dsA oT 17 hbA (by simp [dsA, ldScr])).mono'
      (fun cT ⟨hI, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [dsA, ldScr, sDirCtr, sDirNxt, hI.2.2.1, hI.2.2.2.1]
        and_intros <;> first | (apply fits_two_pow_le hw16; omega) | (apply fits_mono hfit4; omega))
      (fun cT _ ⟨hI, hB, hu2, hsDC, hsDN, hsEH, hkeep0, hRC, hRN, hRE, hRT⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDC' : cT.data.mem (hp + 128 + 19) = hp_cur := hsDC
        have hsDN' : cT.data.mem (hp + 128 + 20) = hp_d1 := hsDN
        have hm1 : (execs dsA cT).data.mem = Function.update (Function.update (Function.update (Function.update
            cT.data.mem hp_d4 (hp_d4 + 1)) (hp_d4 + 1) hp_cur) (hp_d4 + 2) (hp_d4 + 3)) (hp_d4 + 3) hp_d1 := by
          det_simp [dsA, ldScr, sDirCtr, sDirNxt, hI.2.2.1, hI.2.2.2.1]
          simp (discharger := omega) only [ite_eq_right, hsDC', hsDN']
        have hk : ∀ z, z < hp_d4 → (execs dsA cT).data.mem z = cT.data.mem z := fun z hz => by
          rw [hm1]; simp (discharger := omega) only [Function.update_of_ne]
        have hag : AgreeOn hp_cur hp_d4 cT.data.mem (execs dsA cT).data.mem := fun z _ hz2 => hk z hz2
        exact ⟨outInv_of_scr_hp hI (by rfl) ((execs_avoidRegs [regHp] dsA cT (by rfl) regHp (by decide)).trans hI.2.2.1) le_rfl (fun z hz _ => hk z (by omega)),
          bitRegs_avoid hB (by rfl), by det_simp [dsA, ldScr, hI.2.2.1],
          (execs_avoidRegs [u2] dsA cT (by rfl) u2 (by decide)).trans hu2,
          (hk _ (by unfold sEntHdr; omega)).trans hsEH,
          by rw [hm1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hm1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hm1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hm1]; exact Function.update_self ..,
          fun z hz hnot => (hk z (by omega)).trans (hkeep0 z hz hnot),
          Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag U32 _ hp_cur hRC,
          Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (B 32) _ hp_d1 hRN,
          Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (.list spqrPrevEntryT) _ hp_hdr hRE,
          Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (B 32) _ hp_d3 hRT⟩) le_rfl
  have dB : DetB (spec := spec) w M p (oT + 17) 15
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_d4 c1 ∧ BitRegs w c1 ∧
        c1.data.regs u3 = hp_d4 ∧ c1.data.regs u2 = hp_d3 ∧ c1.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
        c1.data.mem hp_d4 = hp_d4 + 1 ∧ c1.data.mem (hp_d4 + 1) = hp_cur ∧
        c1.data.mem (hp_d4 + 2) = hp_d4 + 3 ∧ c1.data.mem (hp_d4 + 3) = hp_d1 ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c1.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem U32 ctrV hp_cur ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (B 32) nxtBs hp_d1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (.list spqrPrevEntryT) entries hp_hdr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 c1.data.mem (B 32) tailBs hp_d3)
      (execs dsB)
      (fun _ c' => OutInv fp hp hpDyn q0 m_in (hp_d4 + 7) c' ∧ BitRegs w c' ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur (hp_d4 + 7) c'.data.mem
          (.opt spqrDirT) (some (ctrV, (nxtBs, (entries, tailBs)))) (c'.data.regs u2)) 15 :=
    (det_straight_len dsB (oT + 17) 15 hbB (by simp [dsB, ldScr])).mono'
      (fun c1 ⟨hI, _, hu3, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [dsB, ldScr, sEntHdr, hI.2.2.2.1, hu3]
        and_intros <;> first | (apply fits_two_pow_le hw16; omega) | (apply fits_mono hfit4; omega))
      (fun c1 _ ⟨hI, hB, hu3, hu2, hsEH, hw0, hw1, hw2, hw3, hkeep0, hRC, hRN, hRE, hRT⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsEH' : c1.data.mem (hp + 128 + 21) = hp_hdr := hsEH
        have hm2 : (execs dsB c1).data.mem = Function.update (Function.update (Function.update
            c1.data.mem (hp_d4 + 4) (hp_d4 + 5)) (hp_d4 + 5) hp_hdr) (hp_d4 + 6) hp_d3 := by
          det_simp [dsB, ldScr, sEntHdr, hI.2.2.2.1, hu3, hu2]
          simp (discharger := omega) only [ite_eq_right, hsEH']
        have hk : ∀ z, z < hp_d4 + 4 → (execs dsB c1).data.mem z = c1.data.mem z := fun z hz => by
          rw [hm2]; simp (discharger := omega) only [Function.update_of_ne]
        have hag : AgreeOn hp_cur hp_d4 c1.data.mem (execs dsB c1).data.mem := fun z _ hz2 => hk z (by omega)
        refine ⟨outInv_of_scr_hp hI (by rfl) (by det_simp [dsB, ldScr, hu3]) (by omega) (fun z hz _ => hk z (by omega)),
          bitRegs_avoid hB (by rfl), fun z hz hnot => (hk z (by omega)).trans (hkeep0 z hz hnot), ?_⟩
        rw [show (execs dsB c1).data.regs u2 = hp_d4 by det_simp [dsB, ldScr, hu3]]
        have hRC' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_d4 ≤ hp_d4 + 7) U32 _ hp_cur (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag U32 _ hp_cur hRC)
        have hRN' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_d4 ≤ hp_d4 + 7) (B 32) _ hp_d1 (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (B 32) _ hp_d1 hRN)
        have hRE' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_d4 ≤ hp_d4 + 7) (.list spqrPrevEntryT) _ hp_hdr (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (.list spqrPrevEntryT) _ hp_hdr hRE)
        have hRT' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_d4 ≤ hp_d4 + 7) (B 32) _ hp_d3 (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag (B 32) _ hp_d3 hRT)
        have hP3 := repr_prod_mk (p_ptr := hp_d4 + 5) hRE' hRT'
          (by rw [hm2]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])
          (by rw [hm2, show hp_d4 + 5 + 1 = hp_d4 + 6 by omega]; exact Function.update_self ..) (by omega) (by omega) (by omega)
        have hP2 := repr_prod_mk (p_ptr := hp_d4 + 3) hRN' hP3 ((hk _ (by omega)).trans hw3)
          (by rw [hm2, show hp_d4 + 3 + 1 = hp_d4 + 4 by omega]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]) (by omega) (by omega) (by omega)
        have hP1 := repr_prod_mk (p_ptr := hp_d4 + 1) hRC' hP2 ((hk _ (by omega)).trans hw1)
          (by rw [show hp_d4 + 1 + 1 = hp_d4 + 2 by omega]; exact (hk _ (by omega)).trans hw2) (by omega) (by omega) (by omega)
        exact repr_some_mk (p_ptr := hp_d4) hP1 ((hk _ (by omega)).trans hw0) (by omega) (by omega) (by omega)) le_rfl
  exact seq_ex ⟨_, dA⟩ ⟨_, dB⟩

private def dirCtrPrepCode : List (RAMInstr numRegs) :=
  ldScr sDirPtr u2 +++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] +++
  allocWordBlobCode 32 +++ stScr sDirCtr u2 +++
  [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
  ldScr sDirPtr u2 +++
  [.const u4 2, .bin .add u3 u2 u4, .load xS u3,
   .const u4 3, .bin .add u3 u2 u4, .load xE u3]

private theorem dirCtrPrep_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oC : Nat) (hbC : BlockAt p oC dirCtrPrepCode)
    (d : FlatDir) (dBase fp hp hpDyn q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hdB : dBase + 6 ≤ 68)
    (hdctr : d.ctr < 2 ^ 32)
    (hd1 : m_in (hp + dBase + 1) = d.ctr)
    (hd2 : m_in (hp + dBase + 2) = d.next.pos)
    (hd3 : m_in (hp + dBase + 3) = d.next.len)
    (hfit : Fits w (hp_cur + 2)) :
    ∃ g, DetB (spec := spec) w M p oC 30
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.next.pos ∧ c1.data.regs xE = d.next.len ∧
        c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧
        c1.data.mem (hp + 128 + sDirCtr) = hp_cur ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c1.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur (hp_cur + 2) c1.data.mem
          U32 (BitVec.ofNat 32 d.ctr) hp_cur)
      30 := by
  have hw16 : 16 ≤ w := by omega
  let dcA : List (RAMInstr numRegs) :=
    ldScr sDirPtr u2 +++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] +++ allocWordBlobCode 32 +++ stScr sDirCtr u2
  let dcB : List (RAMInstr numRegs) :=
    [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++ ldScr sDirPtr u2 +++
    [.const u4 2, .bin .add u3 u2 u4, .load xS u3, .const u4 3, .bin .add u3 u2 u4, .load xE u3]
  have hbR : BlockAt p oC (dcA ++ dcB) := by
    simpa only [dirCtrPrepCode, dcA, dcB, List.append_assoc, List.cons_append, List.nil_append] using hbC
  obtain ⟨hbA, hbB⟩ := blk_split (oB := oC + 17) hbR
    (ho := by simp [dcA, ldScr_length, stScr_length, allocWordBlobCode])
  let m1 := Function.update (Function.update (Function.update m_pre hp_cur 32) (hp_cur + 1) d.ctr) (hp + 128 + 19) hp_cur
  have dA : DetB (spec := spec) w M p oC 17
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre) (execs dcA)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c1 ∧ c1.data.regs xW = w ∧
        c1.data.regs xMask = 2 ^ w - 1 ∧ c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c1.data.mem = m1) 17 :=
    (det_straight_len dcA oC 17 hbA (by simp [dcA, ldScr, stScr, allocWordBlobCode])).mono'
      (fun c ⟨hI, _, hsDP, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        have hm_ctr : c.data.mem (hp + dBase + 1) = d.ctr := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd1
        det_simp [dcA, ldScr, stScr, allocWordBlobCode, sDirPtr, sDirCtr, hI.2.2.1, hI.2.2.2.1, hsDP', hm_ctr]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c _ ⟨hI, hB, hsDP, hm⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        have hm_ctr : c.data.mem (hp + dBase + 1) = d.ctr := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd1
        have hm1 : (execs dcA c).data.mem = m1 := by
          det_simp [dcA, m1, ldScr, stScr, allocWordBlobCode, sDirPtr, sDirCtr, hI.2.2.1, hI.2.2.2.1, hsDP', hm_ctr, hm]
        have hav := execs_avoidRegs [xW, xMask] dcA c (by rfl)
        exact ⟨outInv_of_scr_hp hI (by rfl) (by det_simp [dcA, ldScr, stScr, allocWordBlobCode, hI.2.2.1]) (by omega)
            (fun z hz hnot => by rw [hm1]; dsimp only [m1]; simp (discharger := somega) only [Function.update_of_ne, hm]),
          (hav xW (by decide)).trans hB.1, (hav xMask (by decide)).trans hB.2.1,
          by rw [hm1]; dsimp only [m1, sDirPtr]; simp (discharger := somega) only [Function.update_of_ne, ← hm, hsDP'], hm1⟩) le_rfl
  have dB : DetB (spec := spec) w M p (oC + 17) 13
      (fun c1 => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c1 ∧ c1.data.regs xW = w ∧
        c1.data.regs xMask = 2 ^ w - 1 ∧ c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c1.data.mem = m1) (execs dcB)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in (hp_cur + 2) c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.next.pos ∧ c1.data.regs xE = d.next.len ∧
        c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c1.data.mem (hp + 128 + sDirCtr) = hp_cur ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c1.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur (hp_cur + 2) c1.data.mem
          U32 (BitVec.ofNat 32 d.ctr) hp_cur) 13 :=
    (det_straight_len dcB (oC + 17) 13 hbB (by simp [dcB, ldScr])).mono'
      (fun c1 ⟨hI, _, _, hsDP, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c1.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        det_simp [dcB, ldScr, sDirPtr, hI.2.2.2.1, hsDP']
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c1 _ ⟨hI, hW, hM, hsDP, hm1⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c1.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        have hm_np : c1.data.mem (hp + dBase + 2) = d.next.pos := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd2
        have hm_nl : c1.data.mem (hp + dBase + 3) = d.next.len := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd3
        have ⟨hmem, hregs⟩ := execs_regOnly [xW, xMask] dcB c1 (by rfl)
        exact ⟨outInv_regOnly hI (by rfl),
          ⟨(hregs xW (by decide)).trans hW, (hregs xMask (by decide)).trans hM, by det_simp [dcB, ldScr]⟩,
          by det_simp [dcB, ldScr, sDirPtr, hI.2.2.2.1, hsDP', hm_np],
          by det_simp [dcB, ldScr, sDirPtr, hI.2.2.2.1, hsDP', hm_nl],
          by rw [hmem]; exact hsDP, by rw [hmem, hm1]; exact Function.update_self ..,
          fun z hz hnot => by rw [hmem, hm1]; dsimp only [m1]; simp (discharger := omega) only [Function.update_of_ne],
          u32_repr hw _ hp_cur (hp_cur + 2) hp_cur (BitVec.ofNat 32 d.ctr) (by omega) le_rfl le_rfl
            (by rw [hmem, hm1]; dsimp only [m1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdctr, hmem, hm1]; dsimp only [m1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])⟩) le_rfl
  exact seq_ex ⟨_, dA⟩ ⟨_, dB⟩

private def dirPrevPrepACode : List (RAMInstr numRegs) :=
  ldScr sDirPtr u2 +++
  [.const u4 4, .bin .add u3 u2 u4, .load xS u3,
   .const u4 5, .bin .add u3 u2 u4, .load xE u3] +++
  stScr sTmp0 xS +++ stScr sTmp1 xE +++
  [.const u4 36, .bin .div u1 xE u4,
   .const u2 36, .const u5 61, .bin .mul u2 u2 u5, .const u5 5, .bin .add u2 u2 u5,
   .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] +++
  stScr sEntCnt u3 +++ stScr sEntRem u3

private def dirPrevPrepBCode : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .const u4 0, .store u1 u4,
   .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
   .const u5 2, .bin .add regHp u1 u5] +++
  stScr sEntHdr u1 +++ stScr sEntTl u2 +++
  ldSlotLo 0 xA +++
  [.const u4 9, .bin .mul xS xS u4,
   .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5, .bin .add xB u2 xB,
   .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] +++
  ldScr sEntRem u3 +++ [.const u4 0]

private theorem dirPrevPrep_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oP : Nat) (hbP : BlockAt p oP (dirPrevPrepACode ++ dirPrevPrepBCode))
    (bs : Bytes) (d : FlatDir) (dBase fp hp hpDyn x q0 hp_hdr : Nat) (m_in m_pre_hdr : Nat → Nat)
    (hw : 64 ≤ w) (hdB : dBase + 6 ≤ 68)
    (hs0 : m_in hp = x + 1)
    (hdprvV : d.prev.Valid bs.length)
    (hd4 : m_in (hp + dBase + 4) = d.prev.pos)
    (hd5 : m_in (hp + dBase + 5) = d.prev.len)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfit : Fits w (hp_hdr + 2)) :
    let m := min 2201 (d.prev.len / 36)
    ∃ g, DetB (spec := spec) w M p oP 63
      (fun c => OutInv fp hp hpDyn q0 m_in hp_hdr c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre_hdr) g
      (fun _ c2 => PrevLoopInv ℓ Pt w fp hp hpDyn x d.prev.pos m hp_hdr q0 bs m_in
        (Function.update
          (Function.update
            (Function.update
              (Function.update m_pre_hdr (hp + 128 + sTmp0) d.prev.pos)
              (hp + 128 + sTmp1) d.prev.len)
            (hp + 128 + sEntCnt) m)
          (hp + 128 + sEntHdr) hp_hdr) m c2)
      63 := by
  intro m
  have hw16 : 16 ≤ w := by omega
  have hdprv_le : d.prev.pos + d.prev.len ≤ bs.length := hdprvV
  have hm_eq : d.prev.len / 36 - (d.prev.len / 36 - 2201) = m := by dsimp only [m]; omega
  clear_value m
  let dpA1 : List (RAMInstr numRegs) :=
    ldScr sDirPtr u2 +++ [.const u4 4, .bin .add u3 u2 u4, .load xS u3,
      .const u4 5, .bin .add u3 u2 u4, .load xE u3] +++ stScr sTmp0 xS +++ stScr sTmp1 xE
  let dpA2 : List (RAMInstr numRegs) :=
    [.const u4 36, .bin .div u1 xE u4,
     .const u2 36, .const u5 61, .bin .mul u2 u2 u5, .const u5 5, .bin .add u2 u2 u5,
     .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] +++ stScr sEntCnt u3 +++ stScr sEntRem u3
  let dpB1 : List (RAMInstr numRegs) :=
    [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
     .const u5 2, .bin .add regHp u1 u5] +++ stScr sEntHdr u1 +++ stScr sEntTl u2 +++ ldSlotLo 0 xA
  let dpB2 : List (RAMInstr numRegs) :=
    [.const u4 9, .bin .mul xS xS u4,
     .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5, .bin .add xB u2 xB,
     .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] +++
    ldScr sEntRem u3 +++ [.const u4 0]
  have hbSplit : BlockAt p oP (dpA1 ++ (dpA2 ++ (dpB1 ++ dpB2))) := by
    simpa only [dirPrevPrepACode, dirPrevPrepBCode, dpA1, dpA2, dpB1, dpB2, List.append_assoc] using hbP
  obtain ⟨hbA1, r1⟩ := blk_split (oB := oP + 15) hbSplit (ho := by simp [dpA1, ldScr_length, stScr_length])
  obtain ⟨hbA2, r2⟩ := blk_split (oB := oP + 30) r1 (ho := by simp [dpA2, stScr_length])
  obtain ⟨hbB1, hbB2⟩ := blk_split (oB := oP + 49) r2 (ho := by simp [dpB1, stScr_length, ldSlotLo_length])
  let mA1 := Function.update (Function.update m_pre_hdr (hp + 128 + sTmp0) d.prev.pos) (hp + 128 + sTmp1) d.prev.len
  let mA := Function.update (Function.update mA1 (hp + 128 + sEntCnt) m) (hp + 128 + sEntRem) m
  let mB1 := Function.update (Function.update (Function.update (Function.update mA hp_hdr 0) (hp_hdr + 1) 0)
    (hp + 128 + 21) hp_hdr) (hp + 128 + 22) (hp_hdr + 1)
  let mHdr := Function.update (Function.update (Function.update (Function.update m_pre_hdr (hp + 128 + sTmp0) d.prev.pos)
    (hp + 128 + sTmp1) d.prev.len) (hp + 128 + sEntCnt) m) (hp + 128 + sEntHdr) hp_hdr
  have dA1 : DetB (spec := spec) w M p oP 15
      (fun c => OutInv fp hp hpDyn q0 m_in hp_hdr c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre_hdr) (execs dpA1)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_hdr c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.prev.pos ∧ c1.data.regs xE = d.prev.len ∧ c1.data.mem = mA1) 15 :=
    (det_straight_len dpA1 oP 15 hbA1 (by simp [dpA1, ldScr, stScr])).mono'
      (fun c ⟨hI, _, hsDP, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        det_simp [dpA1, ldScr, stScr, sDirPtr, sTmp0, sTmp1, hI.2.2.2.1, hsDP']
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c _ ⟨hI, hB, hsDP, hm⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsDP' : c.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        have hm_pp : c.data.mem (hp + dBase + 4) = d.prev.pos := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd4
        have hm_pl : c.data.mem (hp + dBase + 5) = d.prev.len := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd5
        have hmem1 : (execs dpA1 c).data.mem = mA1 := by
          det_simp [dpA1, mA1, ldScr, stScr, sDirPtr, sTmp0, sTmp1, hI.2.2.2.1, hsDP', hm_pp, hm_pl, hm]
        exact ⟨outInv_of_scr_keep hI (by rfl) (fun z hnot => by rw [hmem1]; dsimp only [mA1, sTmp0, sTmp1]; simp (discharger := somega) only [Function.update_of_ne, hm]),
          bitRegs_avoid hB (by rfl),
          by det_simp [dpA1, ldScr, stScr, sDirPtr, hI.2.2.2.1, hsDP', hm_pp],
          by det_simp [dpA1, ldScr, stScr, sDirPtr, hI.2.2.2.1, hsDP', hm_pl], hmem1⟩) le_rfl
  have dA2 : DetB (spec := spec) w M p (oP + 15) 15
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_hdr c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.prev.pos ∧ c1.data.regs xE = d.prev.len ∧ c1.data.mem = mA1) (execs dpA2)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_hdr c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.prev.pos ∧ c1.data.mem = mA) 15 :=
    (det_straight_len dpA2 (oP + 15) 15 hbA2 (by simp [dpA2, stScr])).mono'
      (fun c1 ⟨hI, _, _, hxE, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [dpA2, stScr, sEntCnt, sEntRem, hI.2.2.2.1, hxE]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfBs; omega) | (apply fits_mono hfit; omega))
      (fun c1 _ ⟨hI, hB, hxS, hxE, hm1⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hmemA : (execs dpA2 c1).data.mem = mA := by
          det_simp [dpA2, mA, stScr, sEntCnt, sEntRem, hI.2.2.2.1, hxE, hm1]
          simp only [show 36 * 61 + 5 = 2201 by decide, hm_eq]
        exact ⟨outInv_of_scr_keep hI (by rfl) (fun z hnot => by rw [hmemA]; dsimp only [mA, sEntCnt, sEntRem]; simp (discharger := somega) only [Function.update_of_ne, hm1]),
          bitRegs_avoid hB (by rfl), (execs_avoidRegs [xS] dpA2 c1 (by rfl) xS (by decide)).trans hxS, hmemA⟩) le_rfl
  have dB1 : DetB (spec := spec) w M p (oP + 30) 19
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_hdr c1 ∧ BitRegs w c1 ∧
        c1.data.regs xS = d.prev.pos ∧ c1.data.mem = mA) (execs dpB1)
      (fun _ c2 => OutInv fp hp hpDyn q0 m_in (hp_hdr + 2) c2 ∧ c2.data.regs xW = w ∧
        c2.data.regs xMask = 2 ^ w - 1 ∧ c2.data.regs xA = x + 1 ∧
        c2.data.regs xS = d.prev.pos ∧ c2.data.mem = mB1) 19 :=
    (det_straight_len dpB1 (oP + 30) 19 hbB1 (by simp [dpB1, stScr, ldSlotLo])).mono'
      (fun c1 ⟨hI, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [dpB1, stScr, ldSlotLo, sEntHdr, sEntTl, hI.2.2.1, hI.2.2.2.1]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c1 _ ⟨hI, hB, hxS, hmA⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hs0' : c1.data.mem (hp + 128 - 64 - 64) = x + 1 := by
          rw [show hp + 128 - 64 - 64 = hp by omega]; exact (hI.2.2.2.2.2.2.2.2.2.1 hp (by omega)).trans hs0
        have hmemB1 : (execs dpB1 c1).data.mem = mB1 := by
          det_simp [dpB1, mB1, stScr, ldSlotLo, sEntHdr, sEntTl, hI.2.2.1, hI.2.2.2.1, hmA]
        have hav := execs_avoidRegs [xW, xMask, xS] dpB1 c1 (by rfl)
        exact ⟨outInv_of_scr_hp hI (by rfl) (by det_simp [dpB1, stScr, ldSlotLo, hI.2.2.1]) (by omega)
            (fun z hz hnot => by rw [hmemB1]; dsimp only [mB1]; simp (discharger := somega) only [Function.update_of_ne, hmA]),
          (hav xW (by decide)).trans hB.1, (hav xMask (by decide)).trans hB.2.1,
          by det_simp [dpB1, stScr, ldSlotLo, sEntHdr, sEntTl, hI.2.2.1, hI.2.2.2.1]
             simp (discharger := omega) only [ite_eq_right, hs0'],
          (hav xS (by decide)).trans hxS, hmemB1⟩) le_rfl
  have dB2 : DetB (spec := spec) w M p (oP + 49) 14
      (fun c2 => OutInv fp hp hpDyn q0 m_in (hp_hdr + 2) c2 ∧ c2.data.regs xW = w ∧
        c2.data.regs xMask = 2 ^ w - 1 ∧ c2.data.regs xA = x + 1 ∧
        c2.data.regs xS = d.prev.pos ∧ c2.data.mem = mB1) (execs dpB2)
      (fun _ c2 => PrevLoopInv ℓ Pt w fp hp hpDyn x d.prev.pos m hp_hdr q0 bs m_in mHdr m c2) 14 :=
    (det_straight_len dpB2 (oP + 49) 14 hbB2 (by simp [dpB2, ldScr])).mono'
      (fun c2 ⟨hI, _, _, _, hxS, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [dpB2, ldScr, sEntRem, hI.2.2.2.1, hxS]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfBs; omega) | (apply fits_mono hfit; omega))
      (fun c2 _ ⟨hI, hW, hM, hxA, hxS, hmB1⟩ _ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have ⟨hmem, hregs⟩ := execs_regOnly [xW, xMask, xA] dpB2 c2 (by rfl)
        have hmem2 : (execs dpB2 c2).data.mem = mB1 := hmem.trans hmB1
        have hsER : mB1 (hp + 128 + 24) = m := by
          dsimp only [mB1, mA, sEntRem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
        refine ⟨le_rfl,
          by simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact outInv_regOnly hI (by rfl),
          (hregs xW (by decide)).trans hW, (hregs xMask (by decide)).trans hM,
          by det_simp [dpB2, ldScr], by det_simp [dpB2, ldScr], (hregs xA (by decide)).trans hxA,
          by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; det_simp [dpB2, ldScr, hxS]; omega,
          by det_simp [dpB2, ldScr, sEntRem, hI.2.2.2.1, hmB1, hsER], by det_simp [dpB2, ldScr],
          by rw [hmem2]; dsimp only [mB1, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem2]; dsimp only [mB1, mA, sEntCnt, sEntRem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem2]; exact hsER,
          fun z hz h1 h2 h3 => by
            simp only [sTmp3, sEntTl, sEntRem] at h1 h2 h3
            rw [hmem2]; dsimp only [mB1, mA, mA1, mHdr, sTmp0, sTmp1, sEntCnt, sEntRem, sEntHdr]
            by_cases hz21 : z = hp + 128 + 21
            · subst hz21; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
            · simp (discharger := omega) only [Function.update_of_ne],
          hp_hdr + 1, [], [],
          by rw [hmem2]; exact Function.update_self ..,
          by simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, prevListPrefix, List.ofFn_zero]
             rw [hmem2]; exact tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) _ _ (by omega) le_rfl⟩) le_rfl
  exact seq_ex ⟨_, dA1⟩ (seq_ex ⟨_, dA2⟩ (seq_ex ⟨_, dB1⟩ ⟨_, dB2⟩))

private def dirAfterPrevCode : List (RAMInstr numRegs) :=
  ldScr sEntHdr u1 +++ ldScr sEntCnt u2 +++ [.store u1 u2] +++
  [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
  ldScr sTmp0 u1 +++ ldScr sEntCnt u2 +++
  [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] +++
  ldScr sTmp1 u1 +++ [.bin .sub xE u1 u2]

private theorem dirAfterPrev_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oA : Nat) (hbA : BlockAt p oA dirAfterPrevCode)
    (bs : Bytes) (d : FlatDir) (fp hp hpDyn x q0 hp_hdr : Nat) (m_in mHdr : Nat → Nat)
    (hw : 64 ≤ w) (hhdr_ge : hpDyn + 5 ≤ hp_hdr) (hdprvV : d.prev.Valid bs.length)
    (hsT0 : mHdr (hp + 128 + sTmp0) = d.prev.pos)
    (hsT1 : mHdr (hp + 128 + sTmp1) = d.prev.len)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfit : Fits w (hp_hdr + 2 + (min 2201 (d.prev.len / 36)) * (8 + 255 / w))) :
    let m := min 2201 (d.prev.len / 36)
    let hp_d3 := hp_hdr + 2 + m * (8 + 255 / w)
    ∃ g, DetB (spec := spec) w M p oA 24
      (PrevLoopInv ℓ Pt w fp hp hpDyn x d.prev.pos m hp_hdr q0 bs m_in mHdr 0) g
      (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp_d3 c3 ∧ BitRegs w c3 ∧
        c3.data.regs xS = d.prev.pos + 36 * m ∧
        c3.data.regs xE = d.prev.len - 36 * m ∧
        c3.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
        (∀ z, z < hp_hdr → z ≠ hp + 128 + sTmp3 → z ≠ hp + 128 + sEntTl →
          z ≠ hp + 128 + sEntRem → c3.data.mem z = mHdr z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_hdr hp_d3 c3.data.mem
          (.list spqrPrevEntryT) (splitSpqrPrev 2201 (d.prev.bytes bs)).1 hp_hdr)
      24 := by
  intro m hp_d3
  have hw16 : 16 ≤ w := by omega
  have hm_le_div : m ≤ d.prev.len / 36 := Nat.min_le_right _ _
  have h36m_le : 36 * m ≤ d.prev.len := by have := Nat.mul_div_le d.prev.len 36; omega
  have hm_le2201 : m ≤ 2201 := Nat.min_le_left _ _
  have hfit_hdr : Fits w hp_hdr :=
    fits_mono hfit (by generalize min 2201 (d.prev.len / 36) * (8 + 255 / w) = z; omega)
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) dirAfterPrevCode oA hbA).mono'
    (fun c ⟨_, ⟨_, _, hhp, hxF, hhd, hcur, _⟩, _, _, _, _, _, _, _, _, hsEH, hsEC, _, hpre, _⟩ => by
      simp only [Nat.sub_zero] at hhp hcur
      have hsEH' : c.data.mem (hp + 128 + 21) = hp_hdr := hsEH
      have hsEC' : c.data.mem (hp + 128 + 23) = m := hsEC
      have hsT0' : c.data.mem (hp + 128 + 13) = d.prev.pos :=
        (hpre _ (by omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsT0
      have hsT1' : c.data.mem (hp + 128 + 14) = d.prev.len :=
        (hpre _ (by omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsT1
      have hprv_le : d.prev.pos + d.prev.len ≤ bs.length := hdprvV
      det_simp [dirAfterPrevCode, ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hxF, hsEH', hsEC']
      simp (discharger := omega) only [ite_eq_right, hsT0', hsT1', hsEC']
      and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfBs; omega) | (apply fits_mono hfit_hdr; omega))
    (fun c _ ⟨_, hI, hW, hM, _, _, _, _, _, _, hsEH, hsEC, _, hpre, tail_slot, e_los, cells, _, hTL⟩ _ => ?_) le_rfl⟩
  simp only [Nat.sub_zero] at hI hTL
  have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
  set c3 := execs dirAfterPrevCode c
  have hsEH' : c.data.mem (hp + 128 + 21) = hp_hdr := hsEH
  have hsEC' : c.data.mem (hp + 128 + 23) = m := hsEC
  have hsT0' : c.data.mem (hp + 128 + 13) = d.prev.pos :=
    (hpre _ (by omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsT0
  have hsT1' : c.data.mem (hp + 128 + 14) = d.prev.len :=
    (hpre _ (by omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsT1
  have hmem3 : c3.data.mem = Function.update c.data.mem hp_hdr m := by
    det_simp [c3, dirAfterPrevCode, ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hI.2.2.2.1, hsEH', hsEC']
  have hkeep3 : ∀ z, z ≠ hp_hdr → c3.data.mem z = c.data.mem z := fun z hne => by rw [hmem3, Function.update_of_ne hne]
  have hav := execs_avoidRegs [xW, xMask] dirAfterPrevCode c (by rfl)
  refine ⟨outInv_of_upd hI (by rfl) (fun z hz => hkeep3 z (by dsimp only [AutoTemplatesSpqrOutV1Len.sRes] at hz; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega)),
    ⟨(hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM, by det_simp [c3, dirAfterPrevCode, ldScr]⟩,
    by det_simp [c3, dirAfterPrevCode, ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hI.2.2.2.1, hsEH', hsEC']
       simp (discharger := omega) only [ite_eq_right, hsT0', hsEC']; omega,
    by det_simp [c3, dirAfterPrevCode, ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hI.2.2.2.1, hsEH', hsEC']
       simp (discharger := omega) only [ite_eq_right, hsT1', hsEC']; omega,
    by rw [hkeep3 _ (by unfold sEntHdr; omega)]; exact hsEH,
    fun z hz h1 h2 h3 => (hkeep3 z (by omega)).trans (hpre z hz h1 h2 h3), ?_⟩
  rw [splitSpqrPrev_fst_eq_prefix hdprvV]
  have hlen_pfx : (prevListPrefix bs d.prev.pos m).length = m := by simp [prevListPrefix]
  exact tailListInv_finish hTL (by rw [hlen_pfx]; exact fits_64 hw (by omega))
    (by rw [hmem3, Function.update_self, hlen_pfx]) (fun z hne => hkeep3 z hne)

private theorem buildOptDir_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o (buildOptDirCode o))
    (bs : Bytes) (d : FlatDir) (dBase hb0 fp dst hp hpDyn x q0 hp_cur : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hdB : dBase + 6 ≤ 68)
    (hdEq : readDirAt (fun k => m_in (hp + k)) dBase = d)
    (hdV : d.Valid bs.length)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_cur + 24250)) :
    let hp_next := hp_cur + dirHeapInc w d
    ∀ m_pre : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 431
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧
        (∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c'.data.mem z = m_pre z) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
          (.opt spqrDirT) ((d.toOptPB bs).map spqrDirToV) (c'.data.regs u2))
      1182000 := by
  intro hp_next m_pre
  by_cases hbound_in : hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_cur
  swap
  · exact detVacEx fun _ ⟨hI, _⟩ => hbound_in ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  obtain ⟨hhd_in, hcur_in⟩ := hbound_in
  have hw16 : 16 ≤ w := by omega
  obtain ⟨hdpres, hdctr, hdnxtV, hdprvV⟩ := hdV
  have hdnxt_le : d.next.pos + d.next.len ≤ bs.length := hdnxtV
  have hdprv_le : d.prev.pos + d.prev.len ≤ bs.length := hdprvV
  have hd0 : m_in (hp + dBase) = d.present := congrArg FlatDir.present hdEq
  have hd1 : m_in (hp + dBase + 1) = d.ctr := by rw [Nat.add_assoc]; exact congrArg FlatDir.ctr hdEq
  have hd2 : m_in (hp + dBase + 2) = d.next.pos := by rw [Nat.add_assoc]; exact congrArg (fun x => x.next.pos) hdEq
  have hd3 : m_in (hp + dBase + 3) = d.next.len := by rw [Nat.add_assoc]; exact congrArg (fun x => x.next.len) hdEq
  have hd4 : m_in (hp + dBase + 4) = d.prev.pos := by rw [Nat.add_assoc]; exact congrArg (fun x => x.prev.pos) hdEq
  have hd5 : m_in (hp + dBase + 5) = d.prev.len := by rw [Nat.add_assoc]; exact congrArg (fun x => x.prev.len) hdEq
  have hinc_le : dirHeapInc w d ≤ 24250 := dirHeapInc_le hw
  let KeepD (m : Nat → Nat) : Prop :=
    ∀ z, z < hp_cur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → m z = m_pre z
  let Post (c' : RAMCfg numRegs) : Prop :=
    OutInv fp hp hpDyn q0 m_in hp_next c' ∧ BitRegs w c' ∧ KeepD c'.data.mem ∧
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_next c'.data.mem
      (.opt spqrDirT) ((d.toOptPB bs).map spqrDirToV) (c'.data.regs u2)
  obtain ⟨hbPre0, hbIte⟩ := blk_split (oB := o + 5) hb
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length])
  have hPre : ∃ g, DetB (spec := spec) w M p o 5
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = d.present ∧ c1.data.regs u1 = 0) 5 :=
    ⟨_, (det_straight_len (ldScr sDirPtr u2 +++ [RAMInstr.load xA u2, .const u1 0]) o 5 hbPre0).mono'
      (fun c ⟨hI, _, hsDP, _⟩ => by
        have hxF := hI.2.2.2.1; det_simp [ldScr, sDirPtr, hxF, hsDP]; and_intros <;> fits_close)
      (fun c _ ⟨hI, hB, hsDP, hm⟩ _ => by
        have hxF := hI.2.2.2.1; have hm_p : c.data.mem (hp + dBase) = d.present := (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hd0
        have hsDP' : c.data.mem (hp + 128 + 18) = hp + dBase := hsDP
        exact ⟨outInv_regOnly hI (by decide), bitRegs_avoid hB (by decide), hsDP, hm,
          by det_simp [ldScr, sDirPtr, hxF, hsDP', hm_p], by det_simp [ldScr]⟩) le_rfl⟩
  rcases (show d.present = 0 ∨ d.present = 1 by omega) with hdp0 | hdp1
  · have hnext_eq : hp_next = hp_cur := by simp [hp_next, dirHeapInc, hdp0]
    have hopt_eq : (d.toOptPB bs).map (@spqrDirToV ℓ Pt) = none := by simp [FlatDir.toOptPB, hdp0]
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 430) 1
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧ c.data.mem = m_pre) g
        (fun _ c' => Post c') 1 := by
      dsimp only [Post]; rw [hnext_eq, hopt_eq]
      have hbT := ite_then_blk (o' := o + 430) hbIte (ho := by
        simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length,
          allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length])
      exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u2 0] (o + 430) hbT).mono'
        (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
        (fun _ _ ⟨hI, hB, hm⟩ _ => ⟨outInv_regOnly hI (by decide), bitRegs_avoid hB (by decide),
          fun z _ _ => congrFun hm z, by show (execs [.const u2 0] _).data.regs u2 = 0; det_simp []⟩) le_rfl⟩
    exact seq_ex hPre (iteTrue (L := 426) hbIte hThen
      (fun _ _ ⟨_, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hdp0])
      (fun _ _ ⟨hI, hB, _, hm, _, _⟩ => ⟨hI, hB, hm⟩)
      (hoT := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length])
      (hlt := rfl)
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length]))
  · set m := min 2201 (d.prev.len / 36)
    have hm_le2201 : m ≤ 2201 := Nat.min_le_left _ _
    have hm_le_div : m ≤ d.prev.len / 36 := Nat.min_le_right _ _
    have h36m_le : 36 * m ≤ d.prev.len := by have := Nat.mul_div_le d.prev.len 36; omega
    let hp_d1 := hp_cur + 2
    let hp_d2 := hp_d1 + (9 * min d.next.len 64) / w + 2
    let hp_hdr := hp_d2
    let hp_d3 := hp_hdr + 2 + m * (8 + 255 / w)
    let hp_d4 := hp_d3 + (9 * min (d.prev.len - 36 * m) 35) / w + 2
    have hnext_eq : hp_next = hp_d4 + 7 := by
      simp only [hp_next, dirHeapInc, hdp1, ↓reduceIte, hp_d4, hp_d3, hp_hdr, hp_d2, hp_d1]
      rw [show min 2201 (d.prev.len / 36) = m from rfl]; omega
    clear_value hp_next
    have hd1_div9 : (9 * min d.next.len 64) / w ≤ 9 := by
      have := Nat.div_le_div (show 9 * min d.next.len 64 ≤ 576 by omega) hw (by decide : 64 ≠ 0); omega
    have h255_div3 : 255 / w ≤ 3 := by
      have : 255 / w ≤ 255 / 64 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0); omega
    have hm_mul_le : m * (8 + 255 / w) ≤ 2201 * 11 := Nat.mul_le_mul hm_le2201 (by omega)
    have hd3_div4 : (9 * min (d.prev.len - 36 * m) 35) / w ≤ 4 := by
      have := Nat.div_le_div (show 9 * min (d.prev.len - 36 * m) 35 ≤ 315 by omega) hw (by decide : 64 ≠ 0); omega
    have hle_d12 : hp_d1 ≤ hp_d2 := by dsimp only [hp_d2]; generalize (9 * min d.next.len 64) / w = q; omega
    have hle_hd3 : hp_hdr ≤ hp_d3 := by dsimp only [hp_d3]; generalize m * (8 + 255 / w) = q; omega
    have hle_d34 : hp_d3 ≤ hp_d4 := by dsimp only [hp_d4]; generalize (9 * min (d.prev.len - 36 * m) 35) / w = q; omega
    have hopt_eq : (d.toOptPB bs).map (@spqrDirToV ℓ Pt) =
        some (BitVec.ofNat 32 d.ctr, ((d.next.bytes bs).take 64,
          ((splitSpqrPrev 2201 (d.prev.bytes bs)).1, (splitSpqrPrev 2201 (d.prev.bytes bs)).2))) := by
      simp [FlatDir.toOptPB, hdp1, spqrDirToV]
    have hbElseR : BlockAt p (o + 6)
        (dirCtrPrepCode ++ (allocClampedSliceCode 64 (o + 36) ++
          (stScr sDirNxt u2 ++ ((dirPrevPrepACode ++ dirPrevPrepBCode) ++
            (prevEntryLoop (o + 163) ++ (dirAfterPrevCode ++
              (allocClampedSliceCode 35 (o + 336) ++ dirSpineTailCode))))))) := by
      simpa only [dirCtrPrepCode, dirPrevPrepACode, dirPrevPrepBCode, dirAfterPrevCode,
        dirSpineTailCode, List.append_assoc] using ite_else_blk (o' := o + 6) hbIte
    obtain ⟨hbCP, rD1⟩ := blk_split (oB := o + 36) hbElseR
      (ho := by simp only [dirCtrPrepCode, List.length_append, List.length_cons, List.length_nil,
        ldScr_length, allocWordBlobCode_length, stScr_length])
    obtain ⟨hbNx, rD2⟩ := blk_split (oB := o + 97) rD1
    obtain ⟨hbStN, rD3⟩ := blk_split (oB := o + 100) rD2
    obtain ⟨hbPP, rD4⟩ := blk_split (oB := o + 163) rD3
      (ho := by simp only [dirPrevPrepACode, dirPrevPrepBCode, List.length_append,
        List.length_cons, List.length_nil, ldScr_length, stScr_length, ldSlotLo_length])
    obtain ⟨hbLP, rD5⟩ := blk_split (oB := o + 312) rD4
    obtain ⟨hbAP, rD6⟩ := blk_split (oB := o + 336) rD5
      (ho := by simp only [dirAfterPrevCode, List.length_append, List.length_cons, List.length_nil, ldScr_length])
    obtain ⟨hbTl35, hbSp⟩ := blk_split (oB := o + 397) rD6
    let DirR2 (hpe : Nat) (m : Nat → Nat) : Prop :=
      m (hp + 128 + sDirCtr) = hp_cur ∧ m (hp + 128 + sDirNxt) = hp_d1 ∧ KeepD m ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hpe m U32 (BitVec.ofNat 32 d.ctr) hp_cur ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hpe m (B 32) ((d.next.bytes bs).take 64) hp_d1
    let Pre2 (cA : RAMCfg numRegs) : Prop :=
      OutInv fp hp hpDyn q0 m_in hp_hdr cA ∧ BitRegs w cA ∧
      cA.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ DirR2 hp_hdr cA.data.mem
    let Pre3 (cB : RAMCfg numRegs) : Prop :=
      OutInv fp hp hpDyn q0 m_in hp_d3 cB ∧ BitRegs w cB ∧
      cB.data.regs xS = d.prev.pos + 36 * m ∧ cB.data.regs xE = d.prev.len - 36 * m ∧
      cB.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧ DirR2 hp_d3 cB.data.mem ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d3 cB.data.mem
        (.list spqrPrevEntryT) (splitSpqrPrev 2201 (d.prev.bytes bs)).1 hp_hdr
    -- Substep 1: dirCtrPrep + allocClampedSlice 64 + stScr sDirNxt (94 instrs at o + 6 .. o + 100)
    have s1 : ∃ g, DetB (spec := spec) w M p (o + 6) 94
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
          c.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c.data.mem = m_pre) g (fun _ cA => Pre2 cA) 2500 := by
      have dCP := dirCtrPrep_det (spec := spec) (M := M) ℓ Pt (o + 6) hbCP d dBase fp hp hpDyn q0
        hp_cur m_in m_pre hw hdB hdctr hd1 hd2 hd3 (fits_mono hfh (by omega))
      have sNx : ∃ g, DetB (spec := spec) w M p (o + 36) 64
          (fun c1 => OutInv fp hp hpDyn q0 m_in hp_d1 c1 ∧ BitRegs w c1 ∧
            c1.data.regs xS = d.next.pos ∧ c1.data.regs xE = d.next.len ∧
            c1.data.mem (hp + 128 + sDirPtr) = hp + dBase ∧ c1.data.mem (hp + 128 + sDirCtr) = hp_cur ∧
            KeepD c1.data.mem ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d1 c1.data.mem
              U32 (BitVec.ofNat 32 d.ctr) hp_cur) g (fun _ cA => Pre2 cA) 2465 := by
        refine det_param_ex (fun c => c.data.mem) fun m1 => ?_
        obtain ⟨_, dSl⟩ := allocClampedSlice_det (spec := spec) (M := M) ℓ Pt 64 (o + 36) hbNx
          bs d.next hb0 fp dst hp hpDyn x q0 hp_d1 m0 m_in hw (by decide) hdst_hb0 hlow0 hBlob hs0
          hdnxtV hfBs (fits_mono hfh (by dsimp only [hp_d2, hp_d1]; omega)) m1
        have dStN := stScr_det (spec := spec) (M := M) (o + 97) sDirNxt u2 hbStN fp hp hpDyn q0
          hp_d2 m_in hw (by decide) (by decide) (fits_mono hfh (by dsimp only [hp_d2, hp_d1]; omega))
        exact seq_ex
          (lift_ex dSl (fun _ ⟨⟨hI, hB, hxS, hxE, _⟩, hm⟩ => ⟨hI, hB, hxS, hxE, hm⟩)
            (fun _ c2 ⟨⟨hI0, _, _, _, hsDP, hsDC, hkeep0, hRC⟩, hm⟩ ⟨hI, hB, hu2, hkeep1, hRN⟩ =>
              have hhd := hI0.2.2.2.2.1; have hcur := hI0.2.2.2.2.2.1
              have hk' : ∀ z, z < hp_d1 → c2.data.mem z = _ := fun z hz => (hkeep1 z hz).trans (congrFun hm.symm z)
              ⟪hI, hB, hu2, (hk' _ (by unfold sDirPtr; dsimp only [hp_d1] at hcur ⊢; omega)).trans hsDP,
               (hk' _ (by unfold sDirCtr; dsimp only [hp_d1] at hcur ⊢; omega)).trans hsDC,
               fun z hz hnot => (hk' z (by dsimp only [hp_d1]; omega)).trans (hkeep0 z hz hnot),
               repr_transfer (by dsimp only [hp_d2, hp_d1]; omega) (fun z _ hz2 => hk' z hz2) U32 _ hp_cur hRC,
               Repr_mono_hb (by dsimp only [hp_d1]; omega) (B 32) _ hp_d1 hRN⟫))
          (lift_ex dStN (fun _ h => h.1)
            (fun _ _ ⟨hI0, hB, hu2, hsDP, hsDC, hkeep, hRC, hRN⟩ ⟨hI, hmem, hregs⟩ =>
              have hhd := hI0.2.2.2.2.1; have hcur := hI0.2.2.2.2.2.1
              ⟪hI, bitRegs_of_eq hB (hregs xW (by decide)) (hregs xMask (by decide)) (hregs xB (by decide)),
               upd_ne_eq hmem (by unfold sDirPtr sDirNxt; omega) hsDP,
               ⟨upd_ne_eq hmem (by unfold sDirCtr sDirNxt; omega) hsDC, upd_self_eq hmem hu2,
                fun z hz hnot => upd_ne_eq hmem (by unfold sDirNxt; omega) (hkeep z hz hnot),
                repr_upd_outside hmem (.inl (by unfold sDirNxt; dsimp only [hp_d2, hp_d1] at hcur; omega)) U32 _ hp_cur hRC,
                repr_upd_outside hmem (.inl (by unfold sDirNxt; dsimp only [hp_d2, hp_d1] at hcur; omega)) (B 32) _ hp_d1 hRN⟩⟫))
      exact seq_ex dCP sNx
    -- Substep 2: dirPrevPrep + prevEntryLoop + dirAfterPrev (236 instrs at o + 100 .. o + 336)
    have s2 : ∃ g, DetB (spec := spec) w M p (o + 100) 236 Pre2 g (fun _ cB => Pre3 cB) 1177630 := by
      refine detParamWit (fun c => c.data.mem) fun mA0 hmA0w => ?_
      obtain ⟨cw, ⟨_, _, _, hsDC0, hsDN0, hk0, hRC0, hRN0⟩, hmA0⟩ := hmA0w
      rw [hmA0] at hsDC0 hsDN0 hk0 hRC0 hRN0
      let mHdr := Function.update (Function.update (Function.update (Function.update mA0
        (hp + 128 + sTmp0) d.prev.pos) (hp + 128 + sTmp1) d.prev.len) (hp + 128 + sEntCnt) m) (hp + 128 + sEntHdr) hp_hdr
      have hmHdr_out : ∀ z, ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → mHdr z = mA0 z := fun z hnot => by
        dsimp only [mHdr, sTmp0, sTmp1, sEntCnt, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne]
      obtain ⟨_, hP1⟩ := dirPrevPrep_det (spec := spec) (M := M) ℓ Pt (o + 100) hbPP bs d dBase
        fp hp hpDyn x q0 hp_hdr m_in mA0 hw hdB hs0 hdprvV hd4 hd5 hfBs
        (fits_mono hfh (by dsimp only [hp_hdr, hp_d2, hp_d1]; omega))
      have dLP := prevEntryLoop_det (spec := spec) (M := M) ℓ Pt (o + 163) hbLP bs hb0
        fp dst hp hpDyn x d.prev.pos m hp_hdr q0 m0 m_in mHdr hw hdst_hb0 hlow0 hBlob
        hm_le2201 (by omega) hhd_in (by dsimp only [hp_hdr, hp_d2, hp_d1]; omega) hfBs
        (fits_mono hfh (by dsimp only [hp_d3, hp_hdr, hp_d2, hp_d1]; omega))
      obtain ⟨_, hAP⟩ := dirAfterPrev_det (spec := spec) (M := M) ℓ Pt (o + 312) hbAP bs d
        fp hp hpDyn x q0 hp_hdr m_in mHdr hw (by dsimp only [hp_hdr, hp_d2, hp_d1]; omega) hdprvV
        (by dsimp only [mHdr, sTmp0, sTmp1, sEntCnt, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])
        (by dsimp only [mHdr, sTmp0, sTmp1, sEntCnt, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])
        hfBs (fits_mono hfh (by rw [show min 2201 (d.prev.len / 36) = m from rfl]; dsimp only [hp_hdr, hp_d2, hp_d1]; omega))
      have hP1' := lift_ex hP1 (Pre' := fun c => Pre2 c ∧ c.data.mem = mA0)
        (fun _ ⟨⟨hI, hB, hsDP, _⟩, hm⟩ => ⟨hI, hB, hsDP, hm⟩) (fun _ _ _ h => h)
      have hAP' : ∃ g, DetB (spec := spec) w M p (o + 312) 24
          (PrevLoopInv ℓ Pt w fp hp hpDyn x d.prev.pos m hp_hdr q0 bs m_in mHdr 0) g (fun _ cB => Pre3 cB) 24 :=
        lift_ex hAP (fun _ h => h) (fun _ cB _ ⟨hI, hB, hxS, hxE, hsEH, hpre, hRL⟩ =>
          have hle_hdr : hp_cur ≤ hp_hdr := by dsimp only [hp_hdr, hp_d2, hp_d1]; omega
          have hle_d3 : hp_hdr ≤ hp_d3 := by dsimp only [hp_d3]; omega
          have hag_hdr : AgreeOn hp_cur hp_hdr mA0 cB.data.mem := fun z _ hz2 =>
            (hpre z hz2 (by unfold sTmp3; omega) (by unfold sEntTl; omega) (by unfold sEntRem; omega)).trans (hmHdr_out z (by omega))
          ⟪hI, hB, hxS, hxE, hsEH,
           ⟨(hpre _ (by unfold sDirCtr; dsimp only [hp_hdr, hp_d2, hp_d1]; omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans
              (by dsimp only [mHdr, sDirCtr, sTmp0, sTmp1, sEntCnt, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne]; exact hsDC0),
            (hpre _ (by unfold sDirNxt; dsimp only [hp_hdr, hp_d2, hp_d1]; omega) (scr_ne hp _ _) (scr_ne hp _ _) (scr_ne hp _ _)).trans
              (by dsimp only [mHdr, sDirNxt, sTmp0, sTmp1, sEntCnt, sEntHdr]; simp (discharger := omega) only [Function.update_of_ne]; exact hsDN0),
            fun z hz hnot => ((hpre z (by dsimp only [hp_hdr, hp_d2, hp_d1]; omega)
              (by unfold sTmp3; omega) (by unfold sEntTl; omega) (by unfold sEntRem; omega)).trans (hmHdr_out z hnot)).trans (hk0 z hz hnot),
            repr_transfer hle_d3 hag_hdr U32 _ hp_cur hRC0,
            repr_transfer hle_d3 hag_hdr (B 32) _ hp_d1 hRN0⟩,
           Repr_mono_hb hle_hdr (.list spqrPrevEntryT) _ hp_hdr hRL⟫)
      exact seq_ex (seq_ex (t := m * 535 + 64) hP1' dLP) hAP' (ht := by clear_value m; omega)
    -- Substep 3: allocClampedSlice 35 + dirSpineTail (93 instrs at o + 336 .. o + 429)
    let tailSlice : SliceRef := ⟨d.prev.pos + 36 * m, d.prev.len - 36 * m⟩
    have htsV : tailSlice.Valid bs.length := by show (d.prev.pos + 36 * m) + (d.prev.len - 36 * m) ≤ bs.length; omega
    have hts_bytes : (tailSlice.bytes bs).take 35 = (splitSpqrPrev 2201 (d.prev.bytes bs)).2 := by
      have hsp := splitSpqrPrev_eq 2201 (d.prev.bytes bs); dsimp only at hsp; rw [hsp]; dsimp only
      rw [sliceRef_bytes_length hdprvV]
      show ((bs.drop (d.prev.pos + 36 * m)).take (d.prev.len - 36 * m)).take 35 = ((d.prev.bytes bs).drop (36 * m)).take 35
      rw [List.take_take, Nat.min_comm, slice_tail35_eq hdprvV h36m_le]
    have s3 : ∃ g, DetB (spec := spec) w M p (o + 336) 93 Pre3 g (fun _ c' => Post c') 1400 := by
      refine det_param_ex (fun c => c.data.mem) fun mB0 => ?_
      obtain ⟨_, dTl⟩ := allocClampedSlice_det (spec := spec) (M := M) ℓ Pt 35 (o + 336) hbTl35
        bs tailSlice hb0 fp dst hp hpDyn x q0 hp_d3 m0 m_in hw (by decide) hdst_hb0 hlow0 hBlob hs0
        htsV hfBs (fits_mono hfh (by dsimp only [tailSlice, hp_d4, hp_d3, hp_hdr, hp_d2, hp_d1]; omega)) mB0
      have dSp : ∃ gT, DetB (spec := spec) w M p (o + 397) 32
          (fun cT => OutInv fp hp hpDyn q0 m_in hp_d4 cT ∧ BitRegs w cT ∧
            cT.data.regs u2 = hp_d3 ∧ cT.data.mem (hp + 128 + sDirCtr) = hp_cur ∧
            cT.data.mem (hp + 128 + sDirNxt) = hp_d1 ∧ cT.data.mem (hp + 128 + sEntHdr) = hp_hdr ∧
            KeepD cT.data.mem ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem U32 (BitVec.ofNat 32 d.ctr) hp_cur ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (B 32) ((d.next.bytes bs).take 64) hp_d1 ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (.list spqrPrevEntryT) (splitSpqrPrev 2201 (d.prev.bytes bs)).1 hp_hdr ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_cur hp_d4 cT.data.mem (B 32) (splitSpqrPrev 2201 (d.prev.bytes bs)).2 hp_d3) gT
          (fun _ c' => Post c') 32 := by
        dsimp only [Post]; rw [hnext_eq, hopt_eq]
        exact dirSpineTail_det (spec := spec) (M := M) ℓ Pt (o + 397) hbSp fp hp hpDyn q0
          hp_cur hp_d1 hp_hdr hp_d3 hp_d4 m_in m_pre (BitVec.ofNat 32 d.ctr)
          ((d.next.bytes bs).take 64) (splitSpqrPrev 2201 (d.prev.bytes bs)).1 (splitSpqrPrev 2201 (d.prev.bytes bs)).2 hw
          (by dsimp only [hp_d4, hp_d3, hp_hdr, hp_d2, hp_d1]; omega)
          (fits_mono hfh (by dsimp only [hp_d4, hp_d3, hp_hdr, hp_d2, hp_d1]; omega))
      exact seq_ex
        (lift_ex dTl (fun _ ⟨⟨hI, hB, hxS, hxE, _⟩, hm⟩ => ⟨hI, hB, hxS, hxE, hm⟩)
          (fun _ cT ⟨⟨_, _, _, _, hsEH, ⟨hsDC, hsDN, hk0, hRC, hRN⟩, hRE⟩, hm⟩ ⟨hI, hB, hu2, hkeep, hRT⟩ =>
            have hle_d3 : hp_cur ≤ hp_d3 := by dsimp only [hp_d3, hp_hdr, hp_d2, hp_d1]; omega
            have hle_d4 : hp_d3 ≤ hp_d4 := by dsimp only [hp_d4]; omega
            have hk' : ∀ z, z < hp_d3 → cT.data.mem z = _ := fun z hz => (hkeep z hz).trans (congrFun hm.symm z)
            have hag_B0 : AgreeOn hp_cur hp_d3 _ cT.data.mem := fun z _ hz2 => hk' z hz2
            ⟪hI, hB, hu2, (hk' _ (by unfold sDirCtr; omega)).trans hsDC,
             (hk' _ (by unfold sDirNxt; omega)).trans hsDN, (hk' _ (by unfold sEntHdr; omega)).trans hsEH,
             fun z hz hnot => (hk' z (by omega)).trans (hk0 z hz hnot),
             repr_transfer hle_d4 hag_B0 U32 _ hp_cur hRC,
             repr_transfer hle_d4 hag_B0 (B 32) _ hp_d1 hRN,
             repr_transfer hle_d4 hag_B0 (.list spqrPrevEntryT) _ hp_hdr hRE,
             Repr_mono_hb hle_d3 (B 32) _ hp_d3 (repr_congr_val (B 32) hts_bytes hp_d3 hRT)⟫)) dSp
    exact seq_ex hPre (iteFalse (L := 426) hbIte
      (fun c pc' ⟨hI, hB, hk, hR⟩ => ⟨outInv_goto c pc' hI, bitRegs_goto c pc' hB, hk, hR⟩)
      (seq_ex (t := 1181530) s1 (seq_ex (t := 1179030) s2 s3))
      (fun _ _ ⟨_, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hdp1])
      (fun _ _ ⟨hI, hB, hsDP, hm, _, _⟩ => ⟨hI, hB, hsDP, hm⟩) (hoE := rfl)
      (hle := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length, ldSlotLo_length, prevEntryLoop_length]))


private def linkV {ℓ : Nat} {Pt : Type} (bs : Bytes) (lk : FlatLink) :
    (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote :=
  ((lk.send.toOptPB bs).map spqrDirToV, (lk.recv.toOptPB bs).map spqrDirToV)

private def linkHeapInc (w : Nat) (lk : FlatLink) : Nat :=
  dirHeapInc w lk.send + dirHeapInc w lk.recv + 4

private theorem linkHeapInc_le {lk : FlatLink} (hw : 64 ≤ w) : linkHeapInc w lk ≤ 48600 := by
  unfold linkHeapInc
  have h1 := dirHeapInc_le (d := lk.send) hw
  have h2 := dirHeapInc_le (d := lk.recv) hw
  omega

private def sidePtrCode : List (RAMInstr numRegs) :=
  ldScr sLnkIdx u1 +++ ldScr sSide u2 +++
  [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4,
   .bin .add u1 u1 u2, .const u4 20, .bin .add u1 u1 u4,
   .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] +++
  stScr sDirPtr u3

private def recvConsArmCode : List (RAMInstr numRegs) :=
  ldScr sSndOpt u1 +++
  [.copy u3 regHp, .store u3 u1,
   .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
   .const u4 2, .bin .add u2 u3 u4, .store u2 u3,
   .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
  ldScr sLnkTl u4 +++ [.store u4 u2] +++ stScr sLnkTl u1 +++
  [.const u4 4, .bin .add regHp u3 u4]

private def sideIncCode : List (RAMInstr numRegs) :=
  ldScr sSide u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sSide u2 +++
  [.const u4 2]

private def SideLoopInv (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w fp hp hpDyn idx hp_lhdr hp_lk q0 : Nat) (bs : Bytes) (lk : FlatLink)
    (l_done : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (m_in m_pre_lhdr : Nat → Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let side := 2 - k
  k ≤ 2 ∧
  c.data.regs u2 = side ∧ c.data.regs u4 = 2 ∧
  BitRegs w c ∧
  c.data.mem (hp + 128 + sLnkHdr) = hp_lhdr ∧
  c.data.mem (hp + 128 + sLnkIdx) = idx ∧
  c.data.mem (hp + 128 + sSide) = side ∧
  (∀ z, z < hp_lhdr → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → c.data.mem z = m_pre_lhdr z) ∧
  if k = 2 then
    OutInv fp hp hpDyn q0 m_in hp_lk c ∧
    ∃ tail_slot e_los cells,
      c.data.mem (hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk c.data.mem
  else if k = 1 then
    let hp_mid := hp_lk + dirHeapInc w lk.send
    OutInv fp hp hpDyn q0 m_in hp_mid c ∧
    (∃ tail_slot e_los cells,
      c.data.mem (hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk c.data.mem) ∧
    ∃ snd_ptr,
      c.data.mem (hp + 128 + sSndOpt) = snd_ptr ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_mid c.data.mem
        (.opt spqrDirT) ((lk.send.toOptPB bs).map spqrDirToV) snd_ptr
  else
    let hp_end := hp_lk + linkHeapInc w lk
    OutInv fp hp hpDyn q0 m_in hp_end c ∧
    ∃ tail_slot e_los cells,
      c.data.mem (hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        hp_lhdr hp_lhdr (l_done ++ [linkV bs lk]) e_los cells tail_slot hp_end c.data.mem

private theorem sidePtr_det (oP : Nat) (hbP : BlockAt p oP sidePtrCode)
    (fp hp hpDyn idx side q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hidx : idx < 4) (hside : side < 2) (hfit : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p oP 20
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sLnkIdx) = idx ∧
        c.data.mem (hp + 128 + sSide) = side ∧ c.data.mem = m_pre) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * idx + 6 * side) ∧
        c1.data.mem = Function.update m_pre (hp + 128 + sDirPtr)
          (hp + (20 + 12 * idx + 6 * side)))
      20 := by
  let spA : List (RAMInstr numRegs) :=
    ldScr sLnkIdx u1 +++ ldScr sSide u2 +++
    [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4]
  let spB : List (RAMInstr numRegs) :=
    [.bin .add u1 u1 u2, .const u4 20, .bin .add u1 u1 u4,
     .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] +++
    stScr sDirPtr u3
  have hbR : BlockAt p oP (spA ++ spB) := by
    simpa only [sidePtrCode, spA, spB, List.append_assoc, List.cons_append, List.nil_append] using hbP
  obtain ⟨hbA, hbB⟩ := blk_split (oB := oP + 10) hbR (ho := by simp [spA, ldScr_length])
  have dA : DetB (spec := spec) w M p oP 10
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sLnkIdx) = idx ∧
        c.data.mem (hp + 128 + sSide) = side ∧ c.data.mem = m_pre) (execs spA)
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem = m_pre ∧ c1.data.regs u1 = 12 * idx ∧ c1.data.regs u2 = 6 * side) 10 :=
    (det_straight_len spA oP 10 hbA (by simp [spA, ldScr])).mono'
      (fun c ⟨hI, _, hsI, hsS, _⟩ => by
        have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsI' : c.data.mem (hp + 128 + 28) = idx := hsI
        have hsS' : c.data.mem (hp + 128 + 29) = side := hsS
        det_simp [spA, ldScr, sLnkIdx, sSide, hxF, hsI', hsS']; and_intros <;> fits_close)
      (fun c _ ⟨hI, hB, hsI, hsS, hm⟩ _ => by
        have hxF := hI.2.2.2.1
        have hsI' : c.data.mem (hp + 128 + 28) = idx := hsI
        have hsS' : c.data.mem (hp + 128 + 29) = side := hsS
        exact ⟨outInv_regOnly hI (by rfl), bitRegs_avoid hB (by rfl), hm,
          by det_simp [spA, ldScr, sLnkIdx, sSide, hxF, hsI']; omega,
          by det_simp [spA, ldScr, sLnkIdx, sSide, hxF, hsS']; omega⟩) le_rfl
  have dB : DetB (spec := spec) w M p (oP + 10) 10
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ BitRegs w c1 ∧
        c1.data.mem = m_pre ∧ c1.data.regs u1 = 12 * idx ∧ c1.data.regs u2 = 6 * side) (execs spB)
      (fun _ c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ BitRegs w c2 ∧
        c2.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * idx + 6 * side) ∧
        c2.data.mem = Function.update m_pre (hp + 128 + sDirPtr)
          (hp + (20 + 12 * idx + 6 * side))) 10 :=
    (det_straight_len spB (oP + 10) 10 hbB (by simp [spB, stScr])).mono'
      (fun c1 ⟨hI, _, _, hu1, hu2⟩ => by
        have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [spB, stScr, sDirPtr, hxF, hu1, hu2]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c1 _ ⟨hI, hB, hm, hu1, hu2⟩ _ => by
        have hxF := hI.2.2.2.1
        have hmem : (execs spB c1).data.mem =
            Function.update m_pre (hp + 128 + sDirPtr) (hp + (20 + 12 * idx + 6 * side)) := by
          det_simp [spB, stScr, sDirPtr, hxF, hm, hu1, hu2]
          exact congrArg (Function.update m_pre (hp + 128 + 18)) (by omega)
        exact ⟨outInv_of_scr_keep hI (by rfl) (fun z hnot => by
            rw [hmem, Function.update_of_ne (by dsimp only [sDirPtr, AutoTemplatesSpqrOutV1Len.sRes] at *; omega), hm]),
          bitRegs_avoid hB (by rfl), by rw [hmem, Function.update_self], hmem⟩) le_rfl
  exact seq_ex ⟨_, dA⟩ ⟨_, dB⟩

private theorem sideInc_det (oI : Nat) (hbI : BlockAt p oI sideIncCode)
    (fp hp hpDyn side q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hside : side < 2) (hfit : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p oI 9
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sSide) = side ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = side + 1 ∧ c'.data.regs u4 = 2 ∧
        c'.data.mem = Function.update m_pre (hp + 128 + sSide) (side + 1))
      9 := by
  have d1 : ∃ g, DetB (spec := spec) w M p oI 9
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ BitRegs w c ∧
        c.data.mem (hp + 128 + sSide) = side) g
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ BitRegs w c' ∧
        c'.data.regs u2 = side + 1 ∧ c'.data.regs u4 = 2 ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + sSide) (side + 1)) 9 := by
    det_blk hbI [sideIncCode, ldScr, stScr, sSide, sRes] unfolding [OutInv, BitRegs]
  obtain ⟨g, dg⟩ := d1
  exact lift_ex dg (fun _ ⟨hI, hB, hs, _⟩ => ⟨hI, hB, hs⟩)
    (fun _ _ ⟨_, _, _, hm⟩ ⟨hI, hB, hu2, hu4, hmem⟩ => ⟨hI, hB, hu2, hu4, hm ▸ hmem⟩)

private theorem recvConsArm_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oR : Nat) (hbR : BlockAt p oR recvConsArmCode)
    (fp hp hpDyn q0 hp_lhdr hp_lk hp_mid hp_s2 snd_ptr tail_slot : Nat)
    (bs : Bytes) (lk : FlatLink)
    (l_done : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (e_los cells : List Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hhdr_ge : hpDyn + 5 ≤ hp_lhdr)
    (hle_lk : hp_lk ≤ hp_mid) (hle_mid : hp_mid ≤ hp_s2)
    (hfit : Fits w (hp_s2 + 4)) :
    ∃ g, DetB (spec := spec) w M p oR 24
      (fun c => OutInv fp hp hpDyn q0 m_in hp_s2 c ∧ BitRegs w c ∧
        c.data.mem = m_pre ∧
        c.data.mem (hp + 128 + sSndOpt) = snd_ptr ∧
        c.data.mem (hp + 128 + sLnkTl) = tail_slot ∧
        TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
          hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk c.data.mem ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 c.data.mem
          (.opt spqrDirT) ((lk.send.toOptPB bs).map spqrDirToV) snd_ptr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 c.data.mem
          (.opt spqrDirT) ((lk.recv.toOptPB bs).map spqrDirToV) (c.data.regs u2)) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in (hp_s2 + 4) c' ∧ BitRegs w c' ∧
        (∀ z, z < hp_lhdr → z ≠ hp + 128 + sLnkTl → c'.data.mem z = m_pre z) ∧
        ∃ tail_slot' e_los' cells',
          c'.data.mem (hp + 128 + sLnkTl) = tail_slot' ∧
          TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
            hp_lhdr hp_lhdr (l_done ++ [linkV bs lk]) e_los' cells' tail_slot' (hp_s2 + 4)
            c'.data.mem)
      24 := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) recvConsArmCode oR hbR).mono'
    (fun c ⟨⟨_, _, hhp, hxF, hhd, hcur, _⟩, _, _, _, hsLT, hTL, _⟩ => by
      have htl := tailListInv_tail_lt hTL
      have hsLT' : c.data.mem (hp + 128 + 27) = tail_slot := hsLT
      det_simp [recvConsArmCode, ldScr, stScr, sSndOpt, sLnkTl, hhp, hxF]
      and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
    (fun c _ ⟨hI, hB, hm, hsSO, hsLT, hTL, hRS, hRR⟩ _ => ?_) le_rfl⟩
  have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
  set c' := execs recvConsArmCode c
  have htl := tailListInv_tail_lt hTL
  have hsSO' : c.data.mem (hp + 128 + 30) = snd_ptr := hsSO
  have hsLT' : c.data.mem (hp + 128 + 27) = tail_slot := hsLT
  have hmem' : c'.data.mem =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
        c.data.mem hp_s2 snd_ptr) (hp_s2 + 1) (c.data.regs u2)) (hp_s2 + 2) hp_s2)
        (hp_s2 + 3) 0) tail_slot (hp_s2 + 2)) (hp + 128 + 27) (hp_s2 + 3) := by
    det_simp [c', recvConsArmCode, ldScr, stScr, sSndOpt, sLnkTl, hI.2.2.1, hI.2.2.2.1, hsSO']
    simp (discharger := omega) only [ite_eq_right, hsLT']
  have hkeep_lo : ∀ z, z < hp_lhdr → z ≠ hp + 128 + sLnkTl → c'.data.mem z = c.data.mem z := fun z hz hne => by
    simp only [sLnkTl] at hne; rw [hmem']; simp (discharger := omega) only [Function.update_of_ne]
  refine ⟨outInv_of_scr_hp hI (by rfl) (by det_simp [recvConsArmCode, ldScr, stScr, hI.2.2.1]) (by omega)
      (fun z hz hnot => by rw [hmem']; simp (discharger := somega) only [Function.update_of_ne]),
    bitRegs_avoid hB (by rfl), fun z hz hne => (hkeep_lo z hz hne).trans (congrFun hm z), ?_⟩
  -- Single-update m1 trick for TailListInv!
  let m1 := Function.update c'.data.mem tail_slot (c.data.mem tail_slot)
  have hag_m1 : AgreeOn hp_lhdr hp_lk c.data.mem m1 := by
    intro z hz1 hz2
    dsimp only [m1]
    by_cases hzt : z = tail_slot
    · subst hzt; exact Function.update_self ..
    · rw [Function.update_of_ne hzt, hmem']
      simp (discharger := omega) only [Function.update_of_ne]
  have hTL_m1 := tailListInv_transfer hTL hag_m1 le_rfl
  have hm1_hi : ∀ z, hp_lk ≤ z → c'.data.mem z = m1 z := by
    intro z hz; dsimp only [m1]; rw [Function.update_of_ne (by omega)]
  have hag_elem : AgreeOn hp_lk hp_s2 c.data.mem m1 := by
    intro z hz1 hz2
    rw [← hm1_hi z hz1, hmem']
    simp (discharger := omega) only [Function.update_of_ne]
  have hRS' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_s2 ≤ hp_s2 + 2)
    (.opt spqrDirT) _ snd_ptr
    (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag_elem (.opt spqrDirT) _ snd_ptr hRS)
  have hRR' := Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ (by omega : hp_s2 ≤ hp_s2 + 2)
    (.opt spqrDirT) _ (c.data.regs u2)
    (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag_elem (.opt spqrDirT) _ (c.data.regs u2) hRR)
  have hm1_0 : m1 hp_s2 = snd_ptr := by
    rw [← hm1_hi hp_s2 (by omega), hmem']
    simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hm1_1 : m1 (hp_s2 + 1) = c.data.regs u2 := by
    rw [← hm1_hi (hp_s2 + 1) (by omega), hmem']
    simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hRElem : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk (hp_s2 + 2) m1
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (linkV bs lk) hp_s2 :=
    repr_prod_mk hRS' hRR' hm1_0 hm1_1 (by omega) (by omega) le_rfl
  have hcell0 : c'.data.mem (hp_s2 + 2) = hp_s2 := by
    rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hcell_tl : c'.data.mem tail_slot = hp_s2 + 2 := by
    rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
  have hsnoc := tailListInv_snoc hTL_m1 (by omega) hRElem hcell0 hcell_tl
    (fun z _ _ hne => by dsimp only [m1]; rw [Function.update_of_ne hne])
  refine ⟨hp_s2 + 3, e_los ++ [hp_lk], cells ++ [hp_s2 + 2], ?_, hsnoc⟩
  rw [hmem']; dsimp only [sLnkTl]
  simp (discharger := omega) only [Function.update_of_ne, Function.update_self]

private theorem linkSideLoop_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oL : Nat) (hb : BlockAt p oL (linkSideLoop oL))
    (bs : Bytes) (lk : FlatLink) (idx hb0 fp dst hp hpDyn x hp_lhdr hp_lk q0 : Nat)
    (l_done : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (m0 m_in m_pre_lhdr : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hidx : idx < 4)
    (hlkEq : readLinkAt (fun k => m_in (hp + k)) (20 + 12 * idx) = lk)
    (hlkV : lk.Valid bs.length)
    (hhd : hp + 256 ≤ hpDyn)
    (hhdr_ge : hpDyn + 5 ≤ hp_lhdr)
    (hlk_ge : hp_lhdr + 2 ≤ hp_lk)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_lk + 48600)) :
    ∃ g, DetB (spec := spec) w M p oL 495
      (SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 2) g
      (fun _ c' =>
        SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 0 c')
      2364200 := by
  have hsndEq : readDirAt (fun k => m_in (hp + k)) (20 + 12 * idx) = lk.send := congrArg FlatLink.send hlkEq
  have hrcvEq : readDirAt (fun k => m_in (hp + k)) (20 + 12 * idx + 6) = lk.recv := congrArg FlatLink.recv hlkEq
  have hsnd_le : dirHeapInc w lk.send ≤ 24250 := dirHeapInc_le hw
  have hrcv_le : dirHeapInc w lk.recv ≤ 24250 := dirHeapInc_le hw
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 493 (by simpa [linkSideLoop, show oL + 495 = oL + 493 + 2 by omega] using hb)
  have hbBodyR : BlockAt p (oL + 1)
      (sidePtrCode +++ (buildOptDirCode (oL + 21) +++
        ((ldScr sSide xA +++ [.const u1 0]) +++
          (iteCode (.eq xA u1) recvConsArmCode (stScr sSndOpt u2) (oL + 456) +++ sideIncCode)))) := by
    have hEq : linkSideBody (oL + 1) =
        sidePtrCode +++ (buildOptDirCode (oL + 21) +++
          ((ldScr sSide xA +++ [.const u1 0]) +++
            (iteCode (.eq xA u1) recvConsArmCode (stScr sSndOpt u2) (oL + 456) +++ sideIncCode))) := by
      simp only [linkSideBody, sidePtrCode, recvConsArmCode, sideIncCode, List.append_assoc,
        show oL + 1 + 20 = oL + 21 by omega, show oL + 1 + 455 = oL + 456 by omega]
    exact hEq ▸ hbBody
  obtain ⟨hbSP, rS1⟩ := blk_split (oB := oL + 21) hbBodyR
    (ho := by simp only [sidePtrCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
  obtain ⟨hbDir, rS2⟩ := blk_split (oB := oL + 452) rS1
  obtain ⟨hbLdS, rS3⟩ := blk_split (oB := oL + 456) rS2
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length])
  obtain ⟨hbIte, hbInc⟩ := blk_split (oB := oL + 485) rS3
    (ho := by simp only [iteCode_length, recvConsArmCode, List.length_append, List.length_cons,
      List.length_nil, ldScr_length, stScr_length])
  let KeepL (m : Nat → Nat) : Prop :=
    ∀ z, z < hp_lhdr → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → m z = m_pre_lhdr z
  let CoreSide (side tail_slot : Nat) (e_los : List Nat) (cells : List Nat) (m : Nat → Nat) : Prop :=
    m (hp + 128 + sLnkHdr) = hp_lhdr ∧ m (hp + 128 + sLnkIdx) = idx ∧
    m (hp + 128 + sSide) = side ∧ m (hp + 128 + sLnkTl) = tail_slot ∧ KeepL m ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
      hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk m
  have hLdSide : ∀ hp_c (hfit_c : Fits w hp_c) (side : Nat) (m_c : Nat → Nat),
      DetB (spec := spec) w M p (oL + 452) 4
        (fun c => OutInv fp hp hpDyn q0 m_in hp_c c ∧ BitRegs w c ∧
          c.data.mem (hp + 128 + sSide) = side ∧ c.data.mem = m_c)
        (execs (ldScr sSide xA +++ [RAMInstr.const u1 0]))
        (fun c c' => OutInv fp hp hpDyn q0 m_in hp_c c' ∧ BitRegs w c' ∧
          c'.data.mem = m_c ∧ c'.data.regs u2 = c.data.regs u2 ∧
          c'.data.regs xA = side ∧ c'.data.regs u1 = 0) 4 := fun hp_c hfit_c side m_c =>
    (det_straight_len (ldScr sSide xA +++ [RAMInstr.const u1 0]) (oL + 452) 4 hbLdS).mono'
      (fun c ⟨hI, _⟩ => by
        have hxF := hI.2.2.2.1; have hhd' := hI.2.2.2.2.1; have hcur' := hI.2.2.2.2.2.1
        det_simp [ldScr, sSide, hxF]; exact ⟨fits_64 hw (by decide), fits_mono hfit_c (by omega), fits_64 hw (by decide)⟩)
      (fun c _ ⟨hI, hB, hsS, hm⟩ _ => by
        have hxF := hI.2.2.2.1; have hsS' : c.data.mem (hp + 128 + 29) = side := hsS
        exact ⟨outInv_regOnly hI (by decide), bitRegs_avoid hB (by decide), hm,
          by det_simp [ldScr], by det_simp [ldScr, sSide, hxF, hsS'], by det_simp [ldScr]⟩) le_rfl
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 493
      (SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr (k + 1)) gB
      (fun _ c' => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr k c')
      1182060 := by
    intro k
    by_cases hk : k + 1 ≤ 2
    swap
    · exact detVacEx fun _ h => hk h.1
    set hp_mid := hp_lk + dirHeapInc w lk.send
    rcases (show k = 1 ∨ k = 0 by omega) with rfl | rfl
    · -- k = 1 (side = 0: send)
      refine detParamWit (fun c => c.data.mem) fun m0_cur hm0w => ?_
      obtain ⟨cw, hS0, hm0_eq⟩ := hm0w
      obtain ⟨_, _, _, _, hsLH0, hsLI0, hsSd0, hk0, hbr2⟩ := hS0
      simp only [↓reduceIte, Nat.sub_self] at hsSd0 hbr2
      obtain ⟨tail_slot, e_los, cells, hsLT0, hTL0⟩ := hbr2.2
      rw [hm0_eq] at hsLH0 hsLI0 hsSd0 hk0 hsLT0 hTL0
      let m1_cur := Function.update m0_cur (hp + 128 + sDirPtr) (hp + (20 + 12 * idx))
      obtain ⟨_, hSP⟩ := sidePtr_det (spec := spec) (M := M) (oL + 1) hbSP fp hp hpDyn idx 0 q0 hp_lk
        m_in m0_cur hw hidx (by decide) (fits_mono hfh (by omega))
      obtain ⟨_, hDr⟩ := buildOptDir_det (spec := spec) (M := M) ℓ Pt (oL + 21) hbDir bs lk.send
        (20 + 12 * idx) hb0 fp dst hp hpDyn x q0 hp_lk m0 m_in hw hdst_hb0 hlow0 hBlob hs0
        (by omega) hsndEq hlkV.1 hfBs (fits_mono hfh (by omega)) m1_cur
      let Mid1 (c2 : RAMCfg numRegs) : Prop :=
        OutInv fp hp hpDyn q0 m_in hp_mid c2 ∧ BitRegs w c2 ∧ CoreSide 0 tail_slot e_los cells c2.data.mem ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_mid c2.data.mem
          (.opt spqrDirT) ((lk.send.toOptPB bs).map spqrDirToV) (c2.data.regs u2)
      have sFirst : ∃ g, DetB (spec := spec) w M p (oL + 1) 451
          (fun c => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 2 c ∧ c.data.mem = m0_cur) g
          (fun _ c2 => Mid1 c2) 1182020 :=
        seq_ex
          (lift_ex hSP
            (fun _ ⟨⟨_, _, _, hB, _, hsLI, hsSd, _, hbr2⟩, hm⟩ => by
              simp only [↓reduceIte, Nat.sub_self] at hsSd hbr2; exact ⟨hbr2.1, hB, hsLI, hsSd, hm⟩)
            (fun _ c1 _ ⟨hI, hB, hsDP, hmem⟩ =>
              ⟪hI, hB, (by simpa [Nat.mul_zero, Nat.add_zero] using hsDP : c1.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * idx)),
               (by simpa [m1_cur, Nat.mul_zero, Nat.add_zero] using hmem : c1.data.mem = m1_cur)⟫))
          (lift_ex hDr (fun _ h => h) (fun _ c2 _ ⟨hI, hB, hkeep, hR⟩ =>
            have hk1 : ∀ z, z < hp_lk → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c2.data.mem z = m0_cur z :=
              fun z hz hnot => (hkeep z hz hnot).trans (by dsimp only [m1_cur, sDirPtr]; rw [Function.update_of_ne (by omega)])
            ⟪hI, hB,
             ⟨(hk1 _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr; omega)).trans hsLH0,
              (hk1 _ (by unfold sLnkIdx; omega) (by unfold sLnkIdx; omega)).trans hsLI0,
              (hk1 _ (by unfold sSide; omega) (by unfold sSide; omega)).trans hsSd0,
              (hk1 _ (by unfold sLnkTl; omega) (by unfold sLnkTl; omega)).trans hsLT0,
              fun z hz hnot => (hk1 z (by omega) (by omega)).trans (hk0 z hz hnot),
              tailListInv_transfer hTL0 (fun z hz1 hz2 => hk1 z hz2 (by omega)) le_rfl⟩, hR⟫))
      have sTail1 : ∃ g, DetB (spec := spec) w M p (oL + 452) 42 Mid1 g
          (fun _ c' => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 1 c') 20 := by
        refine detParamWit (fun c => (c.data.mem, c.data.regs u2)) fun ⟨m2, snd_ptr⟩ hpairw => ?_
        obtain ⟨cw, ⟨_, _, ⟨hsLH2, hsLI2, hsSd2, hsLT2, hk2, hTL2⟩, hRS2⟩, hpair⟩ := hpairw
        obtain ⟨hm2, hsp2⟩ := Prod.mk.inj hpair
        rw [hm2] at hsLH2 hsLI2 hsSd2 hsLT2 hk2 hTL2 hRS2; rw [hsp2] at hRS2
        have hfit_mid : Fits w hp_mid := fits_mono hfh (by dsimp only [hp_mid]; omega)
        have dLd := hLdSide hp_mid hfit_mid 0 m2
        have hbT := ite_then_blk (o' := oL + 482) hbIte
          (ho := by simp only [recvConsArmCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
        have dStS := stScr_det (spec := spec) (M := M) (oL + 482) sSndOpt u2 hbT fp hp hpDyn q0 hp_mid m_in hw (by decide) (by decide) hfit_mid
        let m3 := Function.update m2 (hp + 128 + sSndOpt) snd_ptr
        obtain ⟨_, hInc⟩ := sideInc_det (spec := spec) (M := M) (oL + 485) hbInc fp hp hpDyn 0 q0 hp_mid m_in m3 hw (by decide) hfit_mid
        have hThenArm : ∃ g, DetB (spec := spec) w M p (oL + 482) 3
            (fun c3 => OutInv fp hp hpDyn q0 m_in hp_mid c3 ∧ BitRegs w c3 ∧ c3.data.mem = m2 ∧ c3.data.regs u2 = snd_ptr) g
            (fun _ c4 => OutInv fp hp hpDyn q0 m_in hp_mid c4 ∧ BitRegs w c4 ∧ c4.data.mem (hp + 128 + sSide) = 0 ∧ c4.data.mem = m3) 3 :=
          lift_ex dStS (fun _ h => h.1) (fun _ c4 ⟨_, hB, hm, hu2⟩ ⟨hI, hmem, hregs⟩ =>
            ⟪hI, bitRegs_of_eq hB (hregs xW (by decide)) (hregs xMask (by decide)) (hregs xB (by decide)),
             (by rw [hmem, hm]; dsimp only [sSide, sSndOpt]; rw [Function.update_of_ne (by omega)]; exact hsSd2),
             (by rw [hmem, hm, hu2] : c4.data.mem = m3)⟫)
        have hThenIte := iteTrue (L := 29) hbIte hThenArm
          (Pre := fun c3 => OutInv fp hp hpDyn q0 m_in hp_mid c3 ∧ BitRegs w c3 ∧ c3.data.mem = m2 ∧ c3.data.regs u2 = snd_ptr ∧ c3.data.regs xA = 0 ∧ c3.data.regs u1 = 0)
          (fun _ _ ⟨_, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1])
          (fun _ _ ⟨hI, hB, hm, hu2, _, _⟩ => ⟨hI, hB, hm, hu2⟩)
          (hoT := by simp only [recvConsArmCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
          (hlt := rfl)
          (hL := by simp only [recvConsArmCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
        exact seq_ex
          (lift_ex dLd (fun _ ⟨⟨hI, hB, ⟨_, _, hsSd, _⟩, _⟩, hp_eq⟩ => ⟨hI, hB, hsSd, (Prod.mk.inj hp_eq).1⟩)
            (fun _ _ ⟨_, hp_eq⟩ ⟨hI, hB, hm, hu2, hxA, hu1⟩ => ⟪hI, hB, hm, hu2.trans (Prod.mk.inj hp_eq).2, hxA, hu1⟫))
          (seq_ex hThenIte (lift_ex hInc (fun _ h => h) (fun _ c' _ ⟨hI, hB, hu2, hu4, hmem⟩ => by
            have hm_out : ∀ z, z ≠ hp + 128 + sSide → z ≠ hp + 128 + sSndOpt → c'.data.mem z = m2 z :=
              fun z h1 h2 => by rw [hmem]; dsimp only [m3]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
            refine ⟨by decide, hu2, hu4, hB,
              (hm_out _ (scr_ne hp _ _) (scr_ne hp _ _)).trans hsLH2,
              (hm_out _ (scr_ne hp _ _) (scr_ne hp _ _)).trans hsLI2,
              by rw [hmem, Function.update_self],
              fun z hz hnot => (hm_out z (by unfold sSide; omega) (by unfold sSndOpt; omega)).trans (hk2 z hz hnot), ?_⟩
            simp only [show ¬(1 = 2) by decide, ↓reduceIte]
            exact ⟨hI, ⟨tail_slot, e_los, cells, (hm_out _ (scr_ne hp _ _) (scr_ne hp _ _)).trans hsLT2,
                tailListInv_transfer hTL2 (fun z _ _ => hm_out z (by unfold sSide; omega) (by unfold sSndOpt; omega)) le_rfl⟩,
              snd_ptr, by rw [hmem]; dsimp only [m3, sSide, sSndOpt]; rw [Function.update_of_ne (by omega), Function.update_self],
              Repr_stable w (@sEnc (atomicSig ℓ Pt) _) (fun z _ _ => hm_out z (by unfold sSide; omega) (by unfold sSndOpt; omega))
                (.opt spqrDirT) _ snd_ptr hRS2⟩)))
      exact seq_ex sFirst sTail1
    · -- k = 0 (side = 1: recv)
      set hp_s2 := hp_mid + dirHeapInc w lk.recv
      have hhp_end_eq : hp_s2 + 4 = hp_lk + linkHeapInc w lk := by dsimp only [hp_s2, hp_mid, linkHeapInc]; omega
      refine detParamWit (fun c => c.data.mem) fun m0_cur hm0w => ?_
      obtain ⟨cw, hS0, hm0_eq⟩ := hm0w
      obtain ⟨_, _, _, _, hsLH0, hsLI0, hsSd0, hk0, hbr1⟩ := hS0
      simp only [show ¬(1 = 2) by decide, ↓reduceIte, show 2 - 1 = 1 by decide] at hsSd0 hbr1
      obtain ⟨_, ⟨tail_slot, e_los, cells, hsLT0, hTL0⟩, ⟨snd_ptr, hsSO0, hRS0⟩⟩ := hbr1
      rw [hm0_eq] at hsLH0 hsLI0 hsSd0 hk0 hsLT0 hTL0 hsSO0 hRS0
      let m1_cur := Function.update m0_cur (hp + 128 + sDirPtr) (hp + (20 + 12 * idx + 6))
      obtain ⟨_, hSP⟩ := sidePtr_det (spec := spec) (M := M) (oL + 1) hbSP fp hp hpDyn idx 1 q0 hp_mid
        m_in m0_cur hw hidx (by decide) (fits_mono hfh (by dsimp only [hp_mid]; omega))
      obtain ⟨_, hDr⟩ := buildOptDir_det (spec := spec) (M := M) ℓ Pt (oL + 21) hbDir bs lk.recv
        (20 + 12 * idx + 6) hb0 fp dst hp hpDyn x q0 hp_mid m0 m_in hw hdst_hb0 hlow0 hBlob hs0
        (by omega) hrcvEq hlkV.2 hfBs (fits_mono hfh (by dsimp only [hp_mid]; omega)) m1_cur
      let Mid0 (c2 : RAMCfg numRegs) : Prop :=
        OutInv fp hp hpDyn q0 m_in hp_s2 c2 ∧ BitRegs w c2 ∧ CoreSide 1 tail_slot e_los cells c2.data.mem ∧
        c2.data.mem (hp + 128 + sSndOpt) = snd_ptr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 c2.data.mem
          (.opt spqrDirT) ((lk.send.toOptPB bs).map spqrDirToV) snd_ptr ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 c2.data.mem
          (.opt spqrDirT) ((lk.recv.toOptPB bs).map spqrDirToV) (c2.data.regs u2)
      have sFirst : ∃ g, DetB (spec := spec) w M p (oL + 1) 451
          (fun c => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 1 c ∧ c.data.mem = m0_cur) g
          (fun _ c2 => Mid0 c2) 1182020 :=
        seq_ex
          (lift_ex hSP
            (fun _ ⟨⟨_, _, _, hB, _, hsLI, hsSd, _, hbr1⟩, hm⟩ => by
              simp only [show ¬(1 = 2) by decide, ↓reduceIte, show 2 - 1 = 1 by decide] at hsSd hbr1; exact ⟨hbr1.1, hB, hsLI, hsSd, hm⟩)
            (fun _ c1 _ ⟨hI, hB, hsDP, hmem⟩ =>
              ⟪hI, hB, (by simpa [Nat.mul_one] using hsDP : c1.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * idx + 6)),
               (by simpa [m1_cur, Nat.mul_one] using hmem : c1.data.mem = m1_cur)⟫))
          (lift_ex hDr (fun _ h => h) (fun _ c2 _ ⟨hI, hB, hkeep, hRR⟩ =>
            have hk1 : ∀ z, z < hp_mid → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 24) → c2.data.mem z = m0_cur z :=
              fun z hz hnot => (hkeep z hz hnot).trans (by dsimp only [m1_cur, sDirPtr]; rw [Function.update_of_ne (by omega)])
            have hle_mid : hp_lk ≤ hp_mid := by dsimp only [hp_mid]; omega
            have hle_s2 : hp_mid ≤ hp_s2 := by dsimp only [hp_s2]; omega
            ⟪hI, hB,
             ⟨(hk1 _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr; omega)).trans hsLH0,
              (hk1 _ (by unfold sLnkIdx; omega) (by unfold sLnkIdx; omega)).trans hsLI0,
              (hk1 _ (by unfold sSide; omega) (by unfold sSide; omega)).trans hsSd0,
              (hk1 _ (by unfold sLnkTl; omega) (by unfold sLnkTl; omega)).trans hsLT0,
              fun z hz hnot => (hk1 z (by omega) (by omega)).trans (hk0 z hz hnot),
              tailListInv_transfer hTL0 (fun z _ hz2 => hk1 z (by omega) (by omega)) le_rfl⟩,
             (hk1 _ (by unfold sSndOpt; omega) (by unfold sSndOpt; omega)).trans hsSO0,
             repr_transfer hle_s2 (fun z _ hz2 => hk1 z hz2 (by omega)) (.opt spqrDirT) _ snd_ptr hRS0,
             Repr_mono_hb hle_mid (.opt spqrDirT) _ _ hRR⟫))
      have sTail0 : ∃ g, DetB (spec := spec) w M p (oL + 452) 42 Mid0 g
          (fun _ c' => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 0 c') 40 := by
        refine detParamWit (fun c => c.data.mem) fun m2 hm2w => ?_
        obtain ⟨cw, ⟨_, _, ⟨hsLH2, hsLI2, hsSd2, hsLT2, hk2, hTL2⟩, hsSO2, hRS2, _⟩, hm2⟩ := hm2w
        rw [hm2] at hsLH2 hsLI2 hsSd2 hsLT2 hk2 hTL2 hsSO2 hRS2
        have hfit_s2 : Fits w hp_s2 := fits_mono hfh (by dsimp only [hp_s2, hp_mid]; omega)
        have hfit_end : Fits w (hp_s2 + 4) := fits_mono hfh (by dsimp only [hp_s2, hp_mid]; omega)
        have dLd := hLdSide hp_s2 hfit_s2 1 m2
        obtain ⟨_, dRC⟩ := recvConsArm_det (spec := spec) (M := M) ℓ Pt (oL + 457) (ite_else_blk (o' := oL + 457) hbIte)
          fp hp hpDyn q0 hp_lhdr hp_lk hp_mid hp_s2 snd_ptr tail_slot bs lk l_done e_los cells
          m_in m2 hw hhdr_ge (by dsimp only [hp_mid]; omega) (by dsimp only [hp_s2]; omega) hfit_end
        let PostRC (c4 : RAMCfg numRegs) : Prop :=
          OutInv fp hp hpDyn q0 m_in (hp_s2 + 4) c4 ∧ BitRegs w c4 ∧
          (∀ z, z < hp_lhdr → z ≠ hp + 128 + sLnkTl → c4.data.mem z = m2 z) ∧
          ∃ tail_slot' e_los' cells', c4.data.mem (hp + 128 + sLnkTl) = tail_slot' ∧
            TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
              hp_lhdr hp_lhdr (l_done ++ [linkV bs lk]) e_los' cells' tail_slot' (hp_s2 + 4) c4.data.mem
        have hElseArm : ∃ g, DetB (spec := spec) w M p (oL + 457) 24
            (fun c3 => OutInv fp hp hpDyn q0 m_in hp_s2 c3 ∧ BitRegs w c3 ∧ c3.data.mem = m2 ∧
              Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 m2
                (.opt spqrDirT) ((lk.recv.toOptPB bs).map spqrDirToV) (c3.data.regs u2)) g
            (fun _ c4 => PostRC c4) 24 :=
          lift_ex dRC (fun _ ⟨hI, hB, hm, hRR⟩ =>
            ⟨hI, hB, hm, hm ▸ hsSO2, hm ▸ hsLT2,
             tailListInv_transfer hTL2 (fun z _ _ => congrFun hm z) le_rfl,
             repr_of_mem_eq hm (.opt spqrDirT) _ snd_ptr hRS2,
             repr_of_mem_eq hm (.opt spqrDirT) _ _ hRR⟩) (fun _ _ _ h => h)
        have hElseIte := iteFalse (L := 29) hbIte
          (Pre := fun c3 => OutInv fp hp hpDyn q0 m_in hp_s2 c3 ∧ BitRegs w c3 ∧ c3.data.mem = m2 ∧
            Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp_lk hp_s2 m2
              (.opt spqrDirT) ((lk.recv.toOptPB bs).map spqrDirToV) (c3.data.regs u2) ∧
            c3.data.regs xA = 1 ∧ c3.data.regs u1 = 0)
          (fun c pc' ⟨hI, hB, hk, hEx⟩ => ⟨outInv_goto c pc' hI, bitRegs_goto c pc' hB, hk, hEx⟩)
          hElseArm (fun _ _ ⟨_, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1])
          (fun _ _ ⟨hI, hB, hm, hRR, _, _⟩ => ⟨hI, hB, hm, hRR⟩) (hoE := rfl)
          (hle := by simp only [recvConsArmCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
          (hL := by simp only [recvConsArmCode, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length])
        have hEndInc : ∃ g, DetB (spec := spec) w M p (oL + 485) 9 PostRC g
            (fun _ c' => SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr 0 c') 9 := by
          refine det_param_ex (fun c => c.data.mem) fun m4 => ?_
          obtain ⟨_, hInc⟩ := sideInc_det (spec := spec) (M := M) (oL + 485) hbInc fp hp hpDyn 1 q0 (hp_s2 + 4) m_in m4 hw (by decide) hfit_end
          exact lift_ex hInc
            (fun _ ⟨⟨hI, hB, hk4, _⟩, hm4⟩ => ⟨hI, hB, (hk4 _ (by unfold sSide; omega) (scr_ne hp _ _)).trans hsSd2, hm4⟩)
            (fun _ c' ⟨⟨_, _, hk4, tail_slot', e_los', cells', hsLT4, hTL4⟩, hm4⟩ ⟨hI, hB, hu2, hu4, hmem⟩ => by
              have hm_out : ∀ z, z < hp_lhdr → z ≠ hp + 128 + sSide → z ≠ hp + 128 + sLnkTl → c'.data.mem z = m2 z :=
                fun z hz h1 h2 => by rw [hmem, Function.update_of_ne h1, ← hm4]; exact hk4 z hz h2
              refine ⟨by decide, hu2, hu4, hB,
                (hm_out _ (by unfold sLnkHdr; omega) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsLH2,
                (hm_out _ (by unfold sLnkIdx; omega) (scr_ne hp _ _) (scr_ne hp _ _)).trans hsLI2,
                by rw [hmem, Function.update_self],
                fun z hz hnot => (hm_out z hz (by unfold sSide; omega) (by unfold sLnkTl; omega)).trans (hk2 z hz hnot), ?_⟩
              simp only [show ¬(0 = 2) by decide, show ¬(0 = 1) by decide, ↓reduceIte]
              rw [← hhp_end_eq]
              exact ⟨hI, tail_slot', e_los', cells',
                by rw [hmem]; dsimp only [sSide, sLnkTl]; rw [Function.update_of_ne (by omega), ← hm4]; exact hsLT4,
                tailListInv_transfer hTL4 (fun z _ _ => by rw [hmem, Function.update_of_ne (by unfold sSide; omega), ← hm4]) le_rfl⟩)
        exact seq_ex
          (lift_ex dLd (fun _ ⟨⟨hI, hB, ⟨_, _, hsSd, _⟩, _⟩, hm⟩ => ⟨hI, hB, hsSd, hm⟩)
            (fun _ _ ⟨⟨_, _, _, _, _, hRR⟩, hm⟩ ⟨hI, hB, hm3, hu2, hxA, hu1⟩ =>
              ⟪hI, hB, hm3, repr_congr_ptr (.opt spqrDirT) _ hu2.symm (repr_of_mem_eq hm.symm (.opt spqrDirT) _ _ hRR), hxA, hu1⟫))
          (seq_ex hElseIte hEndInc)
      exact seq_ex sFirst sTail0
  exact det_loop_ex (.eq u2 u4)
    (SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk l_done m_in m_pre_lhdr) hbr hjmp
    (fun _ _ _ hI => hI)
    (fun _ _ ⟨_, hu2, hu4, _⟩ => by simp [condHolds, hu2, hu4])
    (fun _ _ _ ⟨hk, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega)
    hBody 2 (by omega)

private def linksHeapSum (w : Nat) : List FlatLink → Nat
  | [] => 0
  | lk :: rest => linkHeapInc w lk + linksHeapSum w rest

private theorem linksHeapSum_append (w : Nat) (l1 l2 : List FlatLink) :
    linksHeapSum w (l1 ++ l2) = linksHeapSum w l1 + linksHeapSum w l2 := by
  induction l1 with
  | nil => simp [linksHeapSum]
  | cons lk rest ih => simp only [List.cons_append, linksHeapSum, ih]; omega

private theorem linksHeapSum_le (l : List FlatLink) (hw : 64 ≤ w) :
    linksHeapSum w l ≤ 48600 * l.length := by
  induction l with
  | nil => simp [linksHeapSum]
  | cons lk rest ih =>
    simp only [linksHeapSum, List.length_cons]
    have := linkHeapInc_le (lk := lk) hw
    omega

private def OuterLinksInv (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w fp hp hpDyn hp_lhdr q0 : Nat) (bs : Bytes) (ch : FlatChain)
    (m_in m_pre_lhdr : Nat → Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let idx := ch.linkCnt - k
  let lks := ([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take idx
  let hp_cur := hp_lhdr + 2 + linksHeapSum w lks
  k ≤ ch.linkCnt ∧
  OutInv fp hp hpDyn q0 m_in hp_cur c ∧
  BitRegs w c ∧
  c.data.regs u2 = idx ∧ c.data.regs u4 = ch.linkCnt ∧
  c.data.mem (hp + 128 + sLnkHdr) = hp_lhdr ∧
  c.data.mem (hp + 128 + sLnkIdx) = idx ∧
  (∀ z, z < hp_lhdr → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → c.data.mem z = m_pre_lhdr z) ∧
  ∃ tail_slot e_los cells,
    c.data.mem (hp + 128 + sLnkTl) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
      hp_lhdr hp_lhdr (lks.map (linkV bs)) e_los cells tail_slot hp_cur c.data.mem

private theorem linksOuterLoop_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oL : Nat) (hb : BlockAt p oL (linksOuterLoop oL))
    (bs : Bytes) (ch : FlatChain) (hb0 fp dst hp hpDyn x hp_lhdr q0 : Nat)
    (m0 m_in m_pre_lhdr : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hsl19 : m_in (hp + 19) = ch.linkCnt)
    (hlk0Eq : readLinkAt (fun k => m_in (hp + k)) 20 = ch.lk0)
    (hlk1Eq : readLinkAt (fun k => m_in (hp + k)) 32 = ch.lk1)
    (hlk2Eq : readLinkAt (fun k => m_in (hp + k)) 44 = ch.lk2)
    (hlk3Eq : readLinkAt (fun k => m_in (hp + k)) 56 = ch.lk3)
    (hcnt_le : ch.linkCnt ≤ 4)
    (hlk0V : ch.lk0.Valid bs.length)
    (hlk1V : ch.lk1.Valid bs.length)
    (hlk2V : ch.lk2.Valid bs.length)
    (hlk3V : ch.lk3.Valid bs.length)
    (hhd : hp + 256 ≤ hpDyn)
    (hhdr_ge : hpDyn + 5 ≤ hp_lhdr)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_lhdr + 2 + 4 * 48600)) :
    ∃ g, DetB (spec := spec) w M p oL 515
      (OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr ch.linkCnt) g
      (fun _ c' =>
        OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr 0 c')
      9457000 := by
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 513 (by simpa [linksOuterLoop, show oL + 515 = oL + 513 + 2 by omega] using hb)
  let outerPreCode : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sSide u2 +++ [.const u4 2]
  let outerPostCode : List (RAMInstr numRegs) :=
    ldScr sLnkIdx u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4
  have hbBodyR : BlockAt p (oL + 1)
      (outerPreCode ++ (linkSideLoop (oL + 6) ++ outerPostCode)) := by
    have hEq : linksOuterBody (oL + 1) =
        outerPreCode ++ (linkSideLoop (oL + 6) ++ outerPostCode) := by
      simp only [linksOuterBody, outerPreCode, outerPostCode, List.append_assoc,
        show oL + 1 + 5 = oL + 6 by omega]
    exact hEq ▸ hbBody
  obtain ⟨hbOPr, rO1⟩ := blk_split (oB := oL + 6) hbBodyR
    (ho := by simp only [outerPreCode, List.length_append, List.length_cons, List.length_nil,
      stScr_length])
  obtain ⟨hbSL, hbOPo⟩ := blk_split (oB := oL + 501) rO1
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 513
      (OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr (k + 1)) gB
      (fun _ c' => OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr k c')
      2364218 := by
    intro k
    by_cases hk : k + 1 ≤ ch.linkCnt
    swap
    · exact detVacEx fun _ h => hk h.1
    set idx := ch.linkCnt - (k + 1)
    have hidx4 : idx < 4 := by omega
    have hidx_succ : ch.linkCnt - k = idx + 1 := by omega
    let lks4 := [ch.lk0, ch.lk1, ch.lk2, ch.lk3]
    let lk := lks4[idx]'(by simp [lks4]; omega)
    have htake_succ : lks4.take (idx + 1) = lks4.take idx ++ [lk] := by
      dsimp only [lks4, lk]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with h | h | h | h <;>
        simp only [h] <;> rfl
    have hlkEq : readLinkAt (fun k => m_in (hp + k)) (20 + 12 * idx) = lk := by
      dsimp only [lks4, lk]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with h | h | h | h <;>
        simp only [h, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      · exact hlk0Eq
      · exact hlk1Eq
      · exact hlk2Eq
      · exact hlk3Eq
    have hlkV : lk.Valid bs.length := by
      dsimp only [lks4, lk]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with h | h | h | h <;>
        simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
      · exact hlk0V
      · exact hlk1V
      · exact hlk2V
      · exact hlk3V
    set hp_lk := hp_lhdr + 2 + linksHeapSum w (lks4.take idx)
    have hsum_le : linksHeapSum w (lks4.take idx) ≤ 3 * 48600 := by
      have hlen : (lks4.take idx).length ≤ 3 := by simp [lks4]; omega
      have := linksHeapSum_le (lks4.take idx) hw
      omega
    have hfit_lk : Fits w (hp_lk + 48600) :=
      fits_mono hfh (by dsimp only [hp_lk]; omega)
    have hnext_hp : hp_lhdr + 2 + linksHeapSum w (lks4.take (ch.linkCnt - k)) =
        hp_lk + linkHeapInc w lk := by
      rw [hidx_succ, htake_succ, linksHeapSum_append]
      simp only [linksHeapSum, Nat.add_zero]
      dsimp only [hp_lk]; omega
    -- 1. outerPreCode (5 instrs at oL + 1 .. oL + 6)
    have dPre : DetB (spec := spec) w M p (oL + 1) 5
        (OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr (k + 1))
        (execs outerPreCode)
        (fun _ c1 =>
          SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk
            ((lks4.take idx).map (linkV bs)) m_in m_pre_lhdr 2 c1) 5 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) outerPreCode (oL + 1) hbOPr).mono'
        (fun c ⟨_, ⟨_, _, _, hxF, hhd', hcur', _⟩, _⟩ => by
          det_simp [outerPreCode, stScr, sSide, hxF]
          exact ⟨fits_64 hw (by decide), fits_64 hw (by decide),
            fits_mono hfit_lk (by dsimp only [hp_lk]; omega), fits_64 hw (by decide)⟩)
        (fun c _ ⟨_, hI, hB, _, _, hsLH, hsLI, hk0, tail_slot, e_los, cells, hsLT, hTL⟩ _ => ?_) le_rfl
      have hhd' := hI.2.2.2.2.1
      set c1 := execs outerPreCode c
      have hmem1 : c1.data.mem = Function.update c.data.mem (hp + 128 + sSide) 0 := by
        det_simp [c1, outerPreCode, stScr, sSide, hI.2.2.2.1]
      have hkeep1 : ∀ z, z ≠ hp + 128 + sSide → c1.data.mem z = c.data.mem z :=
        fun z hne => by rw [hmem1, Function.update_of_ne hne]
      refine ⟨le_rfl, by det_simp [c1, outerPreCode, stScr], by det_simp [c1, outerPreCode, stScr],
        bitRegs_avoid hB (by rfl), (hkeep1 _ (scr_ne hp _ _)).trans hsLH,
        (hkeep1 _ (scr_ne hp _ _)).trans hsLI, by rw [hmem1, Function.update_self],
        fun z hz hnot => (hkeep1 z (by unfold sSide; omega)).trans (hk0 z hz hnot), ?_⟩
      simp only [↓reduceIte]
      exact ⟨outInv_of_scr_keep hI (by rfl) (fun z hnot => hkeep1 z (by dsimp only [sSide, AutoTemplatesSpqrOutV1Len.sRes] at *; omega)),
        tail_slot, e_los, cells, (hkeep1 _ (scr_ne hp _ _)).trans hsLT,
        tailListInv_transfer hTL (fun z hz1 _ => hkeep1 z (by unfold sSide; omega)) le_rfl⟩
    -- 2. linkSideLoop (495 instrs at oL + 6 .. oL + 501)
    have sSideLoop := linkSideLoop_det (spec := spec) (M := M) ℓ Pt (oL + 6) hbSL bs lk idx
      hb0 fp dst hp hpDyn x hp_lhdr hp_lk q0 ((lks4.take idx).map (linkV bs)) m0 m_in m_pre_lhdr
      hw hdst_hb0 hlow0 hBlob hs0 hidx4 hlkEq hlkV hhd hhdr_ge (by dsimp only [hp_lk]; omega)
      hfBs hfit_lk
    -- 3. outerPostCode (13 instrs at oL + 501 .. oL + 514)
    have dPost : DetB (spec := spec) w M p (oL + 501) 13
        (SideLoopInv ℓ Pt w fp hp hpDyn idx hp_lhdr hp_lk q0 bs lk
          ((lks4.take idx).map (linkV bs)) m_in m_pre_lhdr 0)
        (execs outerPostCode)
        (fun _ c' => OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr k c')
        13 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) outerPostCode (oL + 501) hbOPo).mono'
        (fun c2 hS => by
          obtain ⟨_, _, _, _, _, hsLI, _, _, hbr0⟩ := hS
          simp only [show ¬(0 = 2) by decide, show ¬(0 = 1) by decide, ↓reduceIte] at hbr0
          obtain ⟨⟨_, _, _, hxF, hhd', hcur', _⟩, _⟩ := hbr0
          have hsLI' : c2.data.mem (hp + 128 + 28) = idx := hsLI
          det_simp [outerPostCode, ldScr, stScr, ldSlotLo, sLnkIdx, hxF, hsLI']
          and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_lk; omega))
        (fun c2 _ hS _ => ?_) le_rfl
      obtain ⟨_, _, _, hB, hsLH, hsLI, _, hk0, hbr0⟩ := hS
      simp only [show ¬(0 = 2) by decide, show ¬(0 = 1) by decide, ↓reduceIte] at hbr0
      obtain ⟨hI, tail_slot, e_los, cells, hsLT, hTL⟩ := hbr0
      have hhd' := hI.2.2.2.2.1
      set c' := execs outerPostCode c2
      have hsLI' : c2.data.mem (hp + 128 + 28) = idx := hsLI
      have hsl19' : c2.data.mem (hp + 128 - 64 - 45) = ch.linkCnt := by
        rw [show hp + 128 - 64 - 45 = hp + 19 by omega]
        exact (hI.2.2.2.2.2.2.2.2.2.1 (hp + 19) (by omega)).trans hsl19
      have hmem' : c'.data.mem = Function.update c2.data.mem (hp + 128 + sLnkIdx) (idx + 1) := by
        det_simp [c', outerPostCode, ldScr, stScr, ldSlotLo, sLnkIdx, hI.2.2.2.1, hsLI']
      have hkeep' : ∀ z, z ≠ hp + 128 + sLnkIdx → c'.data.mem z = c2.data.mem z :=
        fun z hne => by rw [hmem', Function.update_of_ne hne]
      have hmap_succ : (lks4.take (ch.linkCnt - k)).map (@linkV ℓ Pt bs) =
          (lks4.take idx).map (linkV bs) ++ [linkV bs lk] := by
        rw [hidx_succ, htake_succ, List.map_append, List.map_singleton]
      refine ⟨by omega,
        by rw [hnext_hp]; exact outInv_of_scr_keep hI (by rfl) (fun z hnot => hkeep' z (by dsimp only [sLnkIdx, AutoTemplatesSpqrOutV1Len.sRes] at *; omega)),
        bitRegs_avoid hB (by rfl),
        by rw [hidx_succ]; det_simp [c', outerPostCode, ldScr, stScr, ldSlotLo, sLnkIdx, hI.2.2.2.1, hsLI'],
        by det_simp [c', outerPostCode, ldScr, stScr, ldSlotLo, sLnkIdx, hI.2.2.2.1, hsLI']
           simp (discharger := omega) only [ite_eq_right, hsl19'],
        (hkeep' _ (scr_ne hp _ _)).trans hsLH, by rw [hidx_succ, hmem', Function.update_self],
        fun z hz hnot => (hkeep' z (by unfold sLnkIdx; omega)).trans (hk0 z hz hnot),
        tail_slot, e_los, cells, (hkeep' _ (scr_ne hp _ _)).trans hsLT,
        by rw [hmap_succ, hnext_hp]
           exact tailListInv_transfer hTL (fun z hz1 _ => hkeep' z (by unfold sLnkIdx; omega)) le_rfl⟩
    exact seq_ex (seq_ex ⟨execs outerPreCode, dPre⟩ sSideLoop) ⟨execs outerPostCode, dPost⟩
  exact det_loop_ex (.eq u2 u4)
    (OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in m_pre_lhdr) hbr hjmp
    (fun _ _ _ hI => hI)
    (fun c _ hI => by
      dsimp only [OuterLinksInv] at hI
      obtain ⟨-, -, -, hu2, hu4, -⟩ := hI
      simp [condHolds, hu2, hu4])
    (fun k c _ hI => by
      dsimp only [OuterLinksInv] at hI
      obtain ⟨hk, -, -, hu2, hu4, -⟩ := hI
      simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]
      omega)
    hBody ch.linkCnt
      (by rcases (show ch.linkCnt = 0 ∨ ch.linkCnt = 1 ∨ ch.linkCnt = 2 ∨ ch.linkCnt = 3 ∨
          ch.linkCnt = 4 by omega) with h | h | h | h | h <;> (rw [h]; decide))

private def chSpineInitCode : List (RAMInstr numRegs) :=
  [.copy u3 regHp,
   .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
  ldScr sTmp0 u4 +++ [.store u1 u4,
   .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp1 u1 +++ [.store u4 u1,
   .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
   .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp2 u1 +++ [.store u4 u1,
   .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp4 u1 +++ [.store u4 u1,
   .const u1 10, .bin .add u1 u3 u1, .store u1 u2,
   .const u4 11, .bin .add regHp u3 u4] +++
  ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3] +++
  [.copy u1 regHp, .const u4 0, .store u1 u4,
   .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
   .const u5 2, .bin .add regHp u1 u5,
   .const u5 5, .bin .add u3 u3 u5, .store u3 u1] +++
  stScr sLnkHdr u1 +++ stScr sLnkTl u2 +++
  [.const u2 0] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4

private def chSpineMem (m0 : Nat → Nat) (hpDyn hp_sp pDir pCur pNr pSnd pPrm : Nat) : Nat → Nat :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (Function.update
                        (Function.update m0 hp_sp (hp_sp + 1))
                        (hp_sp + 1) pDir)
                      (hp_sp + 2) (hp_sp + 3))
                    (hp_sp + 3) pCur)
                  (hp_sp + 4) (hp_sp + 5))
                (hp_sp + 6) (hp_sp + 7))
              (hp_sp + 7) pNr)
            (hp_sp + 8) (hp_sp + 9))
          (hp_sp + 9) pSnd)
        (hp_sp + 10) pPrm)
      (hpDyn + 4) hp_sp)
    (hp_sp + 5) (hp_sp + 11)

private theorem chSpineMem_below {m0 : Nat → Nat} {hpDyn hp_sp pDir pCur pNr pSnd pPrm z : Nat}
    (hz : z < hp_sp) (hne : z ≠ hpDyn + 4) :
    chSpineMem m0 hpDyn hp_sp pDir pCur pNr pSnd pPrm z = m0 z := by
  unfold chSpineMem; simp (discharger := omega) only [Function.update_of_ne]

private theorem chSpineMem_reads (m0 : Nat → Nat) (hpDyn hp_sp pDir pCur pNr pSnd pPrm : Nat)
    (hlt : hpDyn + 4 < hp_sp) :
    let m := chSpineMem m0 hpDyn hp_sp pDir pCur pNr pSnd pPrm
    m (hpDyn + 4) = hp_sp ∧
    m hp_sp = hp_sp + 1 ∧ m (hp_sp + 1) = pDir ∧
    m (hp_sp + 2) = hp_sp + 3 ∧ m (hp_sp + 3) = pCur ∧
    m (hp_sp + 4) = hp_sp + 5 ∧ m (hp_sp + 5) = hp_sp + 11 ∧
    m (hp_sp + 6) = hp_sp + 7 ∧ m (hp_sp + 7) = pNr ∧
    m (hp_sp + 8) = hp_sp + 9 ∧ m (hp_sp + 9) = pSnd ∧
    m (hp_sp + 10) = pPrm := by
  intro m; dsimp only [m, chSpineMem]
  and_intros <;> simp (discharger := omega) only [Function.update_of_ne, Function.update_self]

private theorem chSpineInit_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oS : Nat) (hbS : BlockAt p oS chSpineInitCode)
    (bs : Bytes) (ch : FlatChain) (fp hp hpDyn q0 hp_sp pDir pCur pNr pSnd prm_ptr : Nat)
    (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hsl19 : m_in (hp + 19) = ch.linkCnt)
    (hfit : Fits w (hp_sp + 13)) :
    ∃ g, DetB (spec := spec) w M p oS 77
      (fun c => OutInv fp hp hpDyn q0 m_in hp_sp c ∧ BitRegs w c ∧
        c.data.mem = m_pre ∧ c.data.regs u2 = prm_ptr ∧
        c.data.mem (hp + 128 + sTmp0) = pDir ∧
        c.data.mem (hp + 128 + sTmp1) = pCur ∧
        c.data.mem (hp + 128 + sTmp2) = pNr ∧
        c.data.mem (hp + 128 + sTmp4) = pSnd) g
      (fun _ c1 =>
        OuterLinksInv ℓ Pt w fp hp hpDyn (hp_sp + 11) q0 bs ch m_in
          (chSpineMem m_pre hpDyn hp_sp pDir pCur pNr pSnd prm_ptr) ch.linkCnt c1)
      77 := by
  have hw16 : 16 ≤ w := by omega
  by_cases hM : m_pre (hp + 128 + 13) = pDir ∧ m_pre (hp + 128 + 14) = pCur ∧
      m_pre (hp + 128 + 15) = pNr ∧ m_pre (hp + 128 + 17) = pSnd ∧
      m_pre (hp + 128 + 31) = hpDyn ∧ m_pre hpDyn = hpDyn + 1 ∧ m_pre (hpDyn + 2) = hpDyn + 3 ∧
      (∀ z, z < hp + 128 → m_pre z = m_in z) ∧
      (∀ z, hp + 256 ≤ z → z < hpDyn → m_pre z = m_in z) ∧
      hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_sp
  swap
  · exact detVacEx fun _ ⟨⟨_, _, _, _, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩, _, hm, _, h0, h1, h2, h4⟩ => by
      subst hm; exact hM ⟨h0, h1, h2, h4, hsR, hm0, hm2, hlo, hch, hhd, hcur⟩
  obtain ⟨hsT0', hsT1', hsT2', hsT4', hsR', hm0_p, hm2_p, hlo_p, hch_p, hhd, hcur⟩ := hM
  let csA : List (RAMInstr numRegs) :=
    [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
    ldScr sTmp0 u4 +++ [.store u1 u4,
     .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
    ldScr sTmp1 u1 +++ [.store u4 u1]
  let csB : List (RAMInstr numRegs) :=
    [.const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
     .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] +++
    ldScr sTmp2 u1 +++ [.store u4 u1]
  let csC : List (RAMInstr numRegs) :=
    [.const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] +++
    ldScr sTmp4 u1 +++ [.store u4 u1,
     .const u1 10, .bin .add u1 u3 u1, .store u1 u2, .const u4 11, .bin .add regHp u3 u4]
  let csD : List (RAMInstr numRegs) :=
    ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3,
     .copy u1 regHp, .const u4 0, .store u1 u4,
     .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
     .const u5 2, .bin .add regHp u1 u5,
     .const u5 5, .bin .add u3 u3 u5, .store u3 u1]
  let csE : List (RAMInstr numRegs) :=
    stScr sLnkHdr u1 +++ stScr sLnkTl u2 +++ [.const u2 0] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4
  have hbR : BlockAt p oS (csA ++ (csB ++ (csC ++ (csD ++ csE)))) := by
    simpa only [chSpineInitCode, csA, csB, csC, csD, csE, List.append_assoc, List.cons_append, List.nil_append] using hbS
  obtain ⟨hbA, r1⟩ := blk_split (oB := oS + 17) hbR (ho := by simp [csA, ldScr_length])
  obtain ⟨hbB, r2⟩ := blk_split (oB := oS + 31) r1 (ho := by simp [csB, ldScr_length])
  obtain ⟨hbC, r3⟩ := blk_split (oB := oS + 45) r2 (ho := by simp [csC, ldScr_length])
  obtain ⟨hbD, hbE⟩ := blk_split (oB := oS + 62) r3 (ho := by simp [csD, ldScr_length])
  let KeepC (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs xF = hp + 128 ∧ BitRegs w c
  have keep_av : ∀ {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}, KeepC c →
      AvoidRegs [regFp, xF, xW, xMask, xB] code = true → KeepC (execs code c) :=
    fun ⟨hq, hfp, hxF, hB⟩ hav =>
      let hr := execs_avoidRegs [regFp, xF, xW, xMask, xB] _ _ hav
      ⟨by rw [execs_queries, hq], (hr regFp (by decide)).trans hfp, (hr xF (by decide)).trans hxF,
       bitRegs_of_eq hB (hr xW (by decide)) (hr xMask (by decide)) (hr xB (by decide))⟩
  let m1 := Function.update (Function.update (Function.update (Function.update m_pre hp_sp (hp_sp + 1))
    (hp_sp + 1) pDir) (hp_sp + 2) (hp_sp + 3)) (hp_sp + 3) pCur
  let m2 := Function.update (Function.update (Function.update m1 (hp_sp + 4) (hp_sp + 5))
    (hp_sp + 6) (hp_sp + 7)) (hp_sp + 7) pNr
  let m3 := Function.update (Function.update (Function.update m2 (hp_sp + 8) (hp_sp + 9))
    (hp_sp + 9) pSnd) (hp_sp + 10) prm_ptr
  let mSp := chSpineMem m_pre hpDyn hp_sp pDir pCur pNr pSnd prm_ptr
  let m4 := Function.update (Function.update mSp (hp_sp + 11) 0) (hp_sp + 12) 0
  let m5 := Function.update (Function.update (Function.update m4 (hp + 128 + 26) (hp_sp + 11))
    (hp + 128 + 27) (hp_sp + 12)) (hp + 128 + 28) 0
  have dA : DetB (spec := spec) w M p oS 17
      (fun c => OutInv fp hp hpDyn q0 m_in hp_sp c ∧ BitRegs w c ∧ c.data.mem = m_pre ∧
        c.data.regs u2 = prm_ptr ∧ c.data.mem (hp + 128 + sTmp0) = pDir ∧
        c.data.mem (hp + 128 + sTmp1) = pCur ∧ c.data.mem (hp + 128 + sTmp2) = pNr ∧
        c.data.mem (hp + 128 + sTmp4) = pSnd) (execs csA)
      (fun _ c1 => KeepC c1 ∧ c1.data.mem = m1 ∧ c1.data.regs u3 = hp_sp ∧ c1.data.regs u2 = prm_ptr) 17 :=
    (det_straight_len csA oS 17 hbA (by simp [csA, ldScr])).mono'
      (fun c ⟨hI, _, hm, _⟩ => by
        det_simp [csA, ldScr, sTmp0, sTmp1, hI.2.2.1, hI.2.2.2.1, hm]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c _ ⟨hI, hB, hm, hu2, _⟩ _ => by
        have hK : KeepC c := ⟨hI.1, hI.2.1, hI.2.2.2.1, hB⟩
        have hmem1 : (execs csA c).data.mem = m1 := by
          det_simp [csA, m1, ldScr, sTmp0, sTmp1, hI.2.2.1, hI.2.2.2.1, hm]
          simp (discharger := omega) only [ite_eq_right, hsT0', hsT1']
        have hu2' := (execs_avoidRegs [u2] csA c (by rfl) u2 (by decide)).trans hu2
        exact ⟨keep_av hK (by rfl), hmem1, by det_simp [csA, ldScr, hI.2.2.1], hu2'⟩) le_rfl
  have dB : DetB (spec := spec) w M p (oS + 17) 14
      (fun c1 => KeepC c1 ∧ c1.data.mem = m1 ∧ c1.data.regs u3 = hp_sp ∧ c1.data.regs u2 = prm_ptr) (execs csB)
      (fun _ c2 => KeepC c2 ∧ c2.data.mem = m2 ∧ c2.data.regs u3 = hp_sp ∧ c2.data.regs u2 = prm_ptr) 14 :=
    (det_straight_len csB (oS + 17) 14 hbB (by simp [csB, ldScr])).mono'
      (fun c1 ⟨hK, hm, hu3, _⟩ => by
        det_simp [csB, ldScr, sTmp2, hK.2.2.1, hm, hu3]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c1 _ ⟨hK, hm, hu3, hu2⟩ _ => by
        have hm1_t2 : m1 (hp + 128 + 15) = pNr := by
          dsimp only [m1]; simp (discharger := omega) only [Function.update_of_ne, hsT2']
        have hmem2 : (execs csB c1).data.mem = m2 := by
          det_simp [csB, m2, ldScr, sTmp2, hK.2.2.1, hm, hu3]
          simp (discharger := omega) only [ite_eq_right, hm1_t2]
        have hav := execs_avoidRegs [u3, u2] csB c1 (by rfl)
        exact ⟨keep_av hK (by rfl), hmem2, (hav u3 (by decide)).trans hu3, (hav u2 (by decide)).trans hu2⟩) le_rfl
  have dC : DetB (spec := spec) w M p (oS + 31) 14
      (fun c2 => KeepC c2 ∧ c2.data.mem = m2 ∧ c2.data.regs u3 = hp_sp ∧ c2.data.regs u2 = prm_ptr) (execs csC)
      (fun _ c3 => KeepC c3 ∧ c3.data.mem = m3 ∧ c3.data.regs u3 = hp_sp ∧ c3.data.regs regHp = hp_sp + 11) 14 :=
    (det_straight_len csC (oS + 31) 14 hbC (by simp [csC, ldScr])).mono'
      (fun c2 ⟨hK, hm, hu3, _⟩ => by
        det_simp [csC, ldScr, sTmp4, hK.2.2.1, hm, hu3]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c2 _ ⟨hK, hm, hu3, hu2⟩ _ => by
        have hm2_t4 : m2 (hp + 128 + 17) = pSnd := by
          dsimp only [m2, m1]; simp (discharger := omega) only [Function.update_of_ne, hsT4']
        have hmem3 : (execs csC c2).data.mem = m3 := by
          det_simp [csC, m3, ldScr, sTmp4, hK.2.2.1, hm, hu3, hu2]
          simp (discharger := omega) only [ite_eq_right, hm2_t4]
        have hu3' := (execs_avoidRegs [u3] csC c2 (by rfl) u3 (by decide)).trans hu3
        exact ⟨keep_av hK (by rfl), hmem3, hu3', by det_simp [csC, ldScr, hu3]⟩) le_rfl
  have dD : DetB (spec := spec) w M p (oS + 45) 17
      (fun c3 => KeepC c3 ∧ c3.data.mem = m3 ∧ c3.data.regs u3 = hp_sp ∧ c3.data.regs regHp = hp_sp + 11) (execs csD)
      (fun _ c4 => KeepC c4 ∧ c4.data.mem = m4 ∧ c4.data.regs regHp = hp_sp + 13 ∧
        c4.data.regs u1 = hp_sp + 11 ∧ c4.data.regs u2 = hp_sp + 12) 17 :=
    (det_straight_len csD (oS + 45) 17 hbD (by simp [csD, ldScr])).mono'
      (fun c3 ⟨hK, hm, hu3, hhp⟩ => by
        have hm3_R : m3 (hp + 128 + 31) = hpDyn := by
          dsimp only [m3, m2, m1]; simp (discharger := omega) only [Function.update_of_ne, hsR']
        det_simp [csD, ldScr, sRes, hK.2.2.1, hm, hu3, hhp, hm3_R]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c3 _ ⟨hK, hm, hu3, hhp⟩ _ => by
        have hm3_R : m3 (hp + 128 + 31) = hpDyn := by
          dsimp only [m3, m2, m1]; simp (discharger := omega) only [Function.update_of_ne, hsR']
        have hmem4 : (execs csD c3).data.mem = m4 := by
          det_simp [csD, ldScr, sRes, hK.2.2.1, hm, hu3, hhp, hm3_R]
          dsimp only [m4, mSp, chSpineMem, m3, m2, m1]
          simp only [show hp_sp + 11 + 1 = hp_sp + 12 by omega]
          rw [Function.update_comm (by omega : hp_sp + 12 ≠ hp_sp + 5),
              Function.update_comm (by omega : hp_sp + 11 ≠ hp_sp + 5)]
        exact ⟨keep_av hK (by rfl), hmem4,
          by det_simp [csD, ldScr, hhp],
          by det_simp [csD, ldScr, hhp],
          by det_simp [csD, ldScr, hhp]⟩) le_rfl
  have dE : DetB (spec := spec) w M p (oS + 62) 15
      (fun c4 => KeepC c4 ∧ c4.data.mem = m4 ∧ c4.data.regs regHp = hp_sp + 13 ∧
        c4.data.regs u1 = hp_sp + 11 ∧ c4.data.regs u2 = hp_sp + 12) (execs csE)
      (fun _ c1 => OuterLinksInv ℓ Pt w fp hp hpDyn (hp_sp + 11) q0 bs ch m_in mSp ch.linkCnt c1) 15 :=
    (det_straight_len csE (oS + 62) 15 hbE (by simp [csE, stScr, ldSlotLo])).mono'
      (fun c4 ⟨hK, hm, _, hu1, hu2⟩ => by
        det_simp [csE, stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hK.2.2.1, hm, hu1, hu2]
        and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit; omega))
      (fun c4 _ ⟨hK, hm, hhp, hu1, hu2⟩ _ => by
        have hK' := keep_av (code := csE) hK (by rfl)
        have hhp' := (execs_avoidRegs [regHp] csE c4 (by rfl) regHp (by decide)).trans hhp
        have hmem5 : (execs csE c4).data.mem = m5 := by
          det_simp [csE, m5, stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hK.2.2.1, hm, hu1, hu2]
        have hsl19' : m4 (hp + 128 - 64 - 45) = ch.linkCnt := by
          rw [show hp + 128 - 64 - 45 = hp + 19 by omega]
          dsimp only [m4, mSp]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            chSpineMem_below (by omega) (by omega), hlo_p _ (by omega), hsl19]
        have hu2' : (execs csE c4).data.regs u2 = 0 := by det_simp [csE, stScr, ldSlotLo]
        have hu4' : (execs csE c4).data.regs u4 = ch.linkCnt := by
          det_simp [csE, stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hK.2.2.1, hm]
          simp (discharger := omega) only [ite_eq_right, hsl19']
        have hkeep_sp : ∀ z, z < hp_sp + 11 → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) →
            (execs csE c4).data.mem z = mSp z := fun z hz hnot => by
          rw [hmem5]; dsimp only [m5, m4]; simp (discharger := omega) only [Function.update_of_ne]
        have hmSp_lo : ∀ z, z < hp_sp → z ≠ hpDyn + 4 → mSp z = m_pre z :=
          fun _ hz hne => chSpineMem_below hz hne
        exact ⟨le_rfl,
          ⟨hK'.1, hK'.2.1, by simp only [Nat.sub_self, List.take_zero, linksHeapSum, Nat.add_zero]; exact hhp',
           hK'.2.2.1, hhd, by simp only [Nat.sub_self, List.take_zero, linksHeapSum, Nat.add_zero]; omega,
           by rw [hkeep_sp _ (by unfold sRes; omega) (by unfold sRes; omega),
                hmSp_lo _ (by unfold sRes; omega) (by unfold sRes; omega)]; exact hsR',
           by rw [hkeep_sp _ (by omega) (by omega), hmSp_lo _ (by omega) (by omega)]; exact hm0_p,
           by rw [hkeep_sp _ (by omega) (by omega), hmSp_lo _ (by omega) (by omega)]; exact hm2_p,
           fun z hz => by rw [hkeep_sp z (by omega) (by omega), hmSp_lo z (by omega) (by omega)]; exact hlo_p z hz,
           fun z hz1 hz2 => by rw [hkeep_sp z (by omega) (by omega), hmSp_lo z (by omega) (by omega)]; exact hch_p z hz1 hz2⟩,
          hK'.2.2.2, by simp only [Nat.sub_self]; exact hu2', hu4',
          by rw [hmem5]; dsimp only [m5, sLnkHdr]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem5]; dsimp only [m5, sLnkIdx]; simp only [Nat.sub_self]; exact Function.update_self ..,
          hkeep_sp, hp_sp + 12, [], [],
          by rw [hmem5]; dsimp only [m5, sLnkTl]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          by simp only [Nat.sub_self, List.take_zero, List.map_nil, linksHeapSum, Nat.add_zero]
             exact tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) _ _ (by omega) le_rfl⟩) le_rfl
  exact seq_ex ⟨_, dA⟩ (seq_ex ⟨_, dB⟩ (seq_ex ⟨_, dC⟩ (seq_ex ⟨_, dD⟩ ⟨_, dE⟩)))

private def chFinCode : List (RAMInstr numRegs) :=
  ldScr sLnkHdr u1 +++ ldSlotLo 19 u2 +++ [.store u1 u2]

private theorem chFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (oF : Nat) (hbFin : BlockAt p oF chFinCode)
    (bs : Bytes) (ch : FlatChain)
    (cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote)
    (outVal : Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (fp hp hpDyn q0 hp2 hp_c1 hp_c2 hp_c3 hp_sp hp_lhdr prm_ptr hp3 : Nat)
    (m2 m_in mC mSp : Nat → Nat)
    (hw : 64 ≤ w) (hhp2_in : hpDyn + 5 ≤ hp2)
    (hsl19 : m_in (hp + 19) = ch.linkCnt) (hcnt_le : ch.linkCnt ≤ 4)
    (hc1_lt : hp2 < hp_c1) (hc2_lt : hp_c1 < hp_c2)
    (hc3_lt : hp_c2 < hp_c3) (hsp_gt : hp_c3 < hp_sp)
    (hlhdr_eq : hp_lhdr = hp_sp + 11)
    (hp3_eq : hp3 = hp_lhdr + 2 + linksHeapSum w ch.links4)
    (hhp3_bound : hp3 ≤ hp2 + 195000)
    (hfit_ol : Fits w (hp_lhdr + 2 + 4 * 48600))
    (hopt_eq : outVal =
      some (BitVec.ofNat 32 ch.dir,
        (BitVec.ofNat 64 ch.curEpoch,
          (ch.links4.map (linkV bs),
            ((ch.nextRoot.bytes bs).take 64,
              (BitVec.ofNat 64 ch.sendEpoch, cpOptV))))))
    (hmSp_below : ∀ z, z < hp_sp → z ≠ hpDyn + 4 → mSp z = mC z)
    (hmSp_reads : mSp (hpDyn + 4) = hp_sp ∧
      mSp hp_sp = hp_sp + 1 ∧ mSp (hp_sp + 1) = hp2 ∧
      mSp (hp_sp + 2) = hp_sp + 3 ∧ mSp (hp_sp + 3) = hp_c1 ∧
      mSp (hp_sp + 4) = hp_sp + 5 ∧ mSp (hp_sp + 5) = hp_sp + 11 ∧
      mSp (hp_sp + 6) = hp_sp + 7 ∧ mSp (hp_sp + 7) = hp_c2 ∧
      mSp (hp_sp + 8) = hp_sp + 9 ∧ mSp (hp_sp + 9) = hp_c3 ∧
      mSp (hp_sp + 10) = prm_ptr)
    (hagC : AgreeOn (hpDyn + 5) hp2 m2 mC)
    (h1C : mC (hpDyn + 1) = m2 (hpDyn + 1))
    (h3C : mC (hpDyn + 3) = m2 (hpDyn + 3))
    (hRDC : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC
      U32 (BitVec.ofNat 32 ch.dir) hp2)
    (hRCC : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC
      U64 (BitVec.ofNat 64 ch.curEpoch) hp_c1)
    (hRNC : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC
      (B 32) ((ch.nextRoot.bytes bs).take 64) hp_c2)
    (hRSC : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC
      U64 (BitVec.ofNat 64 ch.sendEpoch) hp_c3)
    (hRPC : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC
      (.opt spqrParamsT) cpOptV prm_ptr) :
    DetB (spec := spec) w M p oF 9
      (OuterLinksInv ℓ Pt w fp hp hpDyn hp_lhdr q0 bs ch m_in mSp 0)
      (execs chFinCode)
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp3 c' ∧
        hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 195000 ∧
        AgreeOn (hpDyn + 5) hp2 m2 c'.data.mem ∧
        c'.data.mem (hpDyn + 1) = m2 (hpDyn + 1) ∧
        c'.data.mem (hpDyn + 3) = m2 (hpDyn + 3) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c'.data.mem
          (.opt spqrChainT) outVal (c'.data.mem (hpDyn + 4)))
      9 := by
  refine (det_straight_len chFinCode oF 9 hbFin (by simp [chFinCode])).mono'
    (fun cL ⟨_, ⟨_, _, _, hxF, hhd', hcur', _⟩, _, _, _, hsLH, _⟩ => by
      clear hopt_eq hmSp_below hmSp_reads hagC h1C h3C hRDC hRCC hRNC hRSC hRPC
      simp only [Nat.sub_zero] at hcur'
      have hsLH' : cL.data.mem (hp + 128 + 26) = hp_lhdr := hsLH
      det_simp [chFinCode, ldScr, ldSlotLo, sLnkHdr, hxF, hsLH']
      and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfit_ol; omega))
    (fun cL _ ⟨_, hI, _, _, _, hsLH, _, hkL, tail_slot, e_los, cells, _, hTL⟩ _ => ?_) le_rfl
  simp only [Nat.sub_zero] at hI hTL
  have hlinks4_eq : ([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take ch.linkCnt = ch.links4 := rfl
  rw [hlinks4_eq] at hI hTL
  generalize hLsum : linksHeapSum w ch.links4 = Lsum at hp3_eq hI hTL
  have hhd' := hI.2.2.2.2.1; have hcur' := hI.2.2.2.2.2.1
  set c' := execs chFinCode cL
  have hsLH' : cL.data.mem (hp + 128 + 26) = hp_lhdr := hsLH
  have hsl19' : cL.data.mem (hp + 128 - 64 - 45) = ch.linkCnt := by
    rw [show hp + 128 - 64 - 45 = hp + 19 by clear * -; omega]
    exact (hI.2.2.2.2.2.2.2.2.2.1 (hp + 19) (by clear * -; omega)).trans hsl19
  have hmem_fin : c'.data.mem = Function.update cL.data.mem hp_lhdr ch.linkCnt := by
    det_simp [c', chFinCode, ldScr, ldSlotLo, sLnkHdr, hI.2.2.2.1, hsLH', hsl19']
  have hkeep_fin : ∀ z, z ≠ hp_lhdr → c'.data.mem z = cL.data.mem z :=
    fun z hne => by rw [hmem_fin, Function.update_of_ne hne]
  have hOut_fin : OutInv fp hp hpDyn q0 m_in hp3 c' := by
    rw [hp3_eq]; exact outInv_of_upd hI (by rfl)
      (fun z hz => hkeep_fin z (by clear * - hz hhd' hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq; dsimp only [AutoTemplatesSpqrOutV1Len.sRes] at hz; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega))
  clear_value c'
  have hbelow_lhdr : ∀ z, z < hp_lhdr → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) →
      c'.data.mem z = mSp z := fun z hz hnot => (hkeep_fin z (by clear * - hz; omega)).trans (hkL z hz hnot)
  obtain ⟨hrd4, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩ := hmSp_reads
  have hle_sp3 : hp_sp ≤ hp3 := by clear * - hlhdr_eq hp3_eq; omega
  have hle_23 : hp2 ≤ hp3 := by clear * - hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq hp3_eq; omega
  have hsp_at : ∀ off, off ≤ 10 → c'.data.mem (hp_sp + off) = mSp (hp_sp + off) := fun off hoff =>
    hbelow_lhdr (hp_sp + off) (by clear * - hlhdr_eq hoff; omega) (by clear * - hhd' hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt; omega)
  have hag_sp : AgreeOn hp2 hp_sp mC c'.data.mem := fun z hz1 hz2 =>
    (hbelow_lhdr z (by clear * - hlhdr_eq hz2; omega) (by clear * - hhd' hhp2_in hz1; omega)).trans
      (hmSp_below z hz2 (by clear * - hhp2_in hz1; omega))
  refine ⟨hOut_fin, hle_23, hhp3_bound,
    fun z hz1 hz2 => ((hbelow_lhdr z (by clear * - hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq hz2; omega)
        (by clear * - hhd' hz1; omega)).trans (hmSp_below z (by clear * - hc1_lt hc2_lt hc3_lt hsp_gt hz2; omega) (by omega))).trans (hagC z hz1 hz2),
    ((hbelow_lhdr (hpDyn + 1) (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq; omega) (by clear * - hhd'; omega)).trans
      (hmSp_below (hpDyn + 1) (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt; omega) (by omega))).trans h1C,
    ((hbelow_lhdr (hpDyn + 3) (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq; omega) (by clear * - hhd'; omega)).trans
      (hmSp_below (hpDyn + 3) (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt; omega) (by omega))).trans h3C, ?_⟩
  rw [hopt_eq, (hbelow_lhdr (hpDyn + 4) (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq; omega)
    (by clear * - hhd'; omega)).trans hrd4]
  have up := fun {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {pt : Nat}
      (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp mC t v pt) =>
    repr_lift hhp2_in hle_sp3 hag_sp t v pt hR
  have hlen_lks : (ch.links4.map (@linkV ℓ Pt bs)).length = ch.linkCnt := by
    rw [List.length_map]; unfold FlatChain.links4; simp [Nat.min_eq_left hcnt_le]
  have hRL' := Repr_mono_hb (by clear * - hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq; omega : hpDyn + 5 ≤ hp_lhdr)
    (.list spqrEpochLinkT) _ hp_lhdr (hp3_eq ▸ tailListInv_finish hTL
      (by rw [hlen_lks]; exact fits_64 hw (lt_of_le_of_lt hcnt_le (by decide)))
      (by rw [hmem_fin, Function.update_self, hlen_lks]) hkeep_fin)
  have hbd : ∀ k, k ≤ 9 → 0 < hp_sp + k ∧ hpDyn + 5 ≤ hp_sp + k ∧ hp_sp + k + 2 ≤ hp3 := fun k hk => by
    clear * - hhd' hhp2_in hc1_lt hc2_lt hc3_lt hsp_gt hlhdr_eq hp3_eq hk; omega
  have hP5 := repr_prod_mk (up hRSC) (up hRPC) ((hsp_at 9 (by decide)).trans hr9) ((hsp_at 10 (by decide)).trans hr10)
    (hbd 9 (by decide)).1 (hbd 9 (by decide)).2.1 (hbd 9 (by decide)).2.2
  have hP4 := repr_prod_mk (up hRNC) hP5 ((hsp_at 7 (by decide)).trans hr7) ((hsp_at 8 (by decide)).trans hr8)
    (hbd 7 (by decide)).1 (hbd 7 (by decide)).2.1 (hbd 7 (by decide)).2.2
  have hP3 := repr_prod_mk hRL' hP4 (hlhdr_eq ▸ (hsp_at 5 (by decide)).trans hr5) ((hsp_at 6 (by decide)).trans hr6)
    (hbd 5 (by decide)).1 (hbd 5 (by decide)).2.1 (hbd 5 (by decide)).2.2
  have hP2 := repr_prod_mk (up hRCC) hP3 ((hsp_at 3 (by decide)).trans hr3) ((hsp_at 4 (by decide)).trans hr4)
    (hbd 3 (by decide)).1 (hbd 3 (by decide)).2.1 (hbd 3 (by decide)).2.2
  have hP1 := repr_prod_mk (up hRDC) hP2 ((hsp_at 1 (by decide)).trans hr1) ((hsp_at 2 (by decide)).trans hr2)
    (hbd 1 (by decide)).1 (hbd 1 (by decide)).2.1 (hbd 1 (by decide)).2.2
  exact repr_some_mk hP1 (by simpa using (hsp_at 0 (by decide)).trans hr0)
    (hbd 0 (by decide)).1 (hbd 0 (by decide)).2.1 (by clear * - hlhdr_eq hp3_eq; omega)

/-- Stage 3 (`buildOptChCode`): materializes `st.ch.toOptChainV bs` into `mem[hpDyn + 4]` in
`≤ 9,465,000` steps and `≤ 195,000` heap words, leaving `[hpDyn + 5, hp2)` and
`mem[hpDyn + 1]`, `mem[hpDyn + 3]` completely untouched! -/
private theorem buildOptCh_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o (buildOptChCode w o))
    (bs : Bytes) (ch : FlatChain) (hb0 fp dst hp hpDyn x q0 hp2 : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1) (hchV : ch.Valid bs.length)
    (hsl10 : m_in (hp + 10) = ch.present) (hsl11 : m_in (hp + 11) = ch.dir)
    (hsl12 : m_in (hp + 12) = ch.curEpoch) (hsl13 : m_in (hp + 13) = ch.nextRoot.pos)
    (hsl14 : m_in (hp + 14) = ch.nextRoot.len) (hsl15 : m_in (hp + 15) = ch.sendEpoch)
    (hsl16 : m_in (hp + 16) = ch.cpPresent) (hsl17 : m_in (hp + 17) = ch.cp.maxJump)
    (hsl18 : m_in (hp + 18) = ch.cp.maxOoo) (hsl19 : m_in (hp + 19) = ch.linkCnt)
    (hlk0Eq : readLinkAt (fun k => m_in (hp + k)) 20 = ch.lk0)
    (hlk1Eq : readLinkAt (fun k => m_in (hp + k)) 32 = ch.lk1)
    (hlk2Eq : readLinkAt (fun k => m_in (hp + k)) 44 = ch.lk2)
    (hlk3Eq : readLinkAt (fun k => m_in (hp + k)) 56 = ch.lk3)
    (hfBs : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp2 + 195000)) :
    let hp3 := hp2 + if ch.present = 1 then
      4 + ((9 * min ch.nextRoot.len 64) / w + 2) + 2 +
        (if ch.cpPresent = 1 then 7 else 0) + 13 + linksHeapSum w ch.links4 else 0
    ∀ m2 : Nat → Nat,
    ∃ g, DetB (spec := spec) w M p o 799
      (fun c => OutInv fp hp hpDyn q0 m_in hp2 c ∧ c.data.mem = m2) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp3 c' ∧
        hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 195000 ∧
        AgreeOn (hpDyn + 5) hp2 m2 c'.data.mem ∧
        c'.data.mem (hpDyn + 1) = m2 (hpDyn + 1) ∧
        c'.data.mem (hpDyn + 3) = m2 (hpDyn + 3) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c'.data.mem
          (.opt spqrChainT) (ch.toOptChainV bs) (c'.data.mem (hpDyn + 4)))
      9465000 := by
  intro hp3 m2
  by_cases hbound_in : hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp2
  swap
  · exact detVacEx fun _ ⟨hI, _⟩ => hbound_in ⟨hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  obtain ⟨hhd_in, hhp2_in⟩ := hbound_in
  obtain ⟨hpres01, hdir_lt, hcur_lt, hnrV, hsnd_lt, hcp01, hcpV, hcnt_le,
    hlk0V, hlk1V, hlk2V, hlk3V⟩ := hchV
  have hdiv64 : (9 * min ch.nextRoot.len 64) / w ≤ 9 := by
    have := Nat.div_le_div (show 9 * min ch.nextRoot.len 64 ≤ 576 by omega) hw (by decide : 64 ≠ 0); omega
  have hlks_len : ch.links4.length ≤ 4 := by unfold FlatChain.links4; simp
  have hsum_le : linksHeapSum w ch.links4 ≤ 4 * 48600 := by
    have := linksHeapSum_le ch.links4 hw; omega
  have hhp3_bound : hp3 ≤ hp2 + 195000 := by dsimp only [hp3]; split_ifs <;> omega
  unfold buildOptChCode at hb
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 15) hb
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil,
      initBitRegsCode_length, ldSlotLo_length])
  obtain ⟨gPre, dPre⟩ := initPresCheck_det (spec := spec) (M := M) o 10 ch.present hbPre fp hp hpDyn
    q0 hp2 m_in hw (by decide) hsl10 (fits_mono hfh (by omega))
  have hPre : ∃ g, DetB (spec := spec) w M p o 15
      (fun c => OutInv fp hp hpDyn q0 m_in hp2 c ∧ c.data.mem = m2) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp2 c1 ∧ BitRegs w c1 ∧ c1.data.mem = m2 ∧
        c1.data.regs xA = ch.present ∧ c1.data.regs u1 = 0) 15 :=
    lift_ex dPre (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hB, hmem, hxA, hu1⟩ =>
      ⟪hI, hB, hmem.trans hm, hxA, hu1⟫)
  clear hb hbPre gPre dPre
  rcases (show ch.present = 0 ∨ ch.present = 1 by omega) with hcp0 | hcp1
  · have hp3_eq : hp3 = hp2 := by simp [hp3, hcp0]
    have hopt_eq : ch.toOptChainV (ℓ := ℓ) (Pt := Pt) bs = none := by simp [FlatChain.toOptChainV, hcp0]
    have hbT := ite_then_blk (o' := o + 792) hbIte (ho := by
      simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
        buildOptParamsCode_length, ldScr_length, linksOuterLoop_length])
    obtain ⟨gT, dT⟩ := writeResNone_det (spec := spec) (M := M) (o + 792) 4 u2 u1 hbT fp hp hpDyn q0 hp2
      m_in hw (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩) (fits_mono hfh (by omega))
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 792) 7
        (fun c => OutInv fp hp hpDyn q0 m_in hp2 c ∧ c.data.mem = m2) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp3 c' ∧ hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 195000 ∧
          AgreeOn (hpDyn + 5) hp2 m2 c'.data.mem ∧ c'.data.mem (hpDyn + 1) = m2 (hpDyn + 1) ∧
          c'.data.mem (hpDyn + 3) = m2 (hpDyn + 3) ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c'.data.mem
            (.opt spqrChainT) (ch.toOptChainV bs) (c'.data.mem (hpDyn + 4))) 7 := by
      rw [hp3_eq, hopt_eq]
      exact lift_ex dT (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, h0, hupd⟩ =>
        ⟨hI, le_rfl, by omega, fun z hz1 _ => (hupd z (by omega)).trans (congrFun hm z),
         (hupd _ (by omega)).trans (congrFun hm _), (hupd _ (by omega)).trans (congrFun hm _), h0⟩)
    exact seq_ex hPre (iteTrue (L := 784) hbIte hThen
      (fun c _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hcp0])
      (fun _ _ ⟨hI, _, hm, _, _⟩ => ⟨hI, hm⟩)
      (hoT := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
        buildOptParamsCode_length, ldScr_length, linksOuterLoop_length])
      (hlt := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotLo_length,
        allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
        buildOptParamsCode_length, ldScr_length, linksOuterLoop_length]))
  · let hp_c1 := hp2 + 2
    let hp_c2 := hp_c1 + 2
    let hp_c3 := hp_c2 + (9 * min ch.nextRoot.len 64) / w + 2
    have hle_c23 : hp_c2 ≤ hp_c3 := by
      dsimp only [hp_c3]; generalize (9 * min ch.nextRoot.len 64) / w = q; omega
    let hp_c4 := hp_c3 + 2
    let hp_sp := hp_c4 + if ch.cpPresent = 1 then 7 else 0
    let hp_lhdr := hp_sp + 11
    have hp3_eq : hp3 = hp_lhdr + 2 + linksHeapSum w ch.links4 := by
      simp only [hp3, hcp1, ↓reduceIte, hp_lhdr, hp_sp, hp_c4, hp_c3, hp_c2, hp_c1]; omega
    clear_value hp3
    let cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote :=
      (if ch.cpPresent = 1 then some ch.cp.toPB else none).map spqrParamsToV
    have hopt_eq : ch.toOptChainV (ℓ := ℓ) (Pt := Pt) bs =
        some (BitVec.ofNat 32 ch.dir, (BitVec.ofNat 64 ch.curEpoch,
          (ch.links4.map (linkV bs), ((ch.nextRoot.bytes bs).take 64,
            (BitVec.ofNat 64 ch.sendEpoch, cpOptV))))) := by
      simp only [FlatChain.toOptChainV, hcp1, ↓reduceIte, spqrChainToV, cpOptV]
      rw [List.take_of_length_le (by rw [List.length_map]; exact hlks_len), List.map_map]; rfl
    have hbElse := ite_else_blk (o' := o + 16) hbIte
    have hbE : BlockAt p (o + 16)
        ((ldSlotLo 11 xA +++ allocWordBlobCode 32 +++ stScr sTmp0 u2) +++
         ((ldSlotLo 12 xA +++ allocWordBlobCode 64 +++ stScr sTmp1 u2) +++
          ((ldSlotLo 13 xS +++ (ldSlotLo 14 xE +++ (allocClampedSliceCode 64 (o + 58) +++ stScr sTmp2 u2))) +++
           ((ldSlotLo 15 xA +++ allocWordBlobCode 64 +++ stScr sTmp4 u2) +++
            (buildOptParamsCode 16 (o + 138) ++ (chSpineInitCode ++ (linksOuterLoop (o + 267) ++ chFinCode))))))) := by
      simpa only [chSpineInitCode, chFinCode, List.append_assoc] using hbElse
    obtain ⟨hbD, r1⟩ := blk_split (oB := o + 32) hbE
      (ho := by simp only [List.length_append, ldSlotLo_length, allocWordBlobCode_length, stScr_length])
    obtain ⟨hbC, r2⟩ := blk_split (oB := o + 48) r1
      (ho := by simp only [List.length_append, ldSlotLo_length, allocWordBlobCode_length, stScr_length])
    obtain ⟨hbN, r3⟩ := blk_split (oB := o + 122) r2
      (ho := by simp only [List.length_append, ldSlotLo_length, allocClampedSliceCode_length, stScr_length])
    obtain ⟨hbS, r4⟩ := blk_split (oB := o + 138) r3
      (ho := by simp only [List.length_append, ldSlotLo_length, allocWordBlobCode_length, stScr_length])
    obtain ⟨hbPrm, r5⟩ := blk_split (oB := o + 190) r4
    obtain ⟨hbSpI, r6⟩ := blk_split (oB := o + 267) r5
      (ho := by simp only [chSpineInitCode, List.length_append, List.length_cons, List.length_nil,
        ldScr_length, stScr_length, ldSlotLo_length])
    obtain ⟨hbOL, hbFin⟩ := blk_split (oB := o + 782) r6
    clear hbElse hbE r1 r2 r3 r4 r5 r6
    obtain ⟨_, dD⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 16) 11 32 sTmp0 ch.dir hbD
      fp hp hpDyn q0 hp2 m_in hw (by decide) (by decide) (by decide) hsl11 (fits_mono hfh (by omega))
    obtain ⟨_, dC⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 32) 12 64 sTmp1 ch.curEpoch hbC
      fp hp hpDyn q0 hp_c1 m_in hw (by decide) (by decide) (by decide) hsl12
      (fits_mono hfh (by dsimp only [hp_c1]; omega))
    obtain ⟨_, dS⟩ := allocSlotWord_det (spec := spec) (M := M) (o + 122) 15 64 sTmp4 ch.sendEpoch hbS
      fp hp hpDyn q0 hp_c3 m_in hw (by decide) (by decide) (by decide) hsl15
      (fits_mono hfh (by dsimp only [hp_c3, hp_c2, hp_c1]; omega))
    let KeepB (m : Nat → Nat) : Prop :=
      AgreeOn (hpDyn + 5) hp2 m2 m ∧ m (hpDyn + 1) = m2 (hpDyn + 1) ∧ m (hpDyn + 3) = m2 (hpDyn + 3)
    let R0 (hpe : Nat) (m : Nat → Nat) : Prop :=
      m (hp + 128 + sTmp0) = hp2 ∧ KeepB m ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hpe m U32 (BitVec.ofNat 32 ch.dir) hp2
    let R1 (hpe : Nat) (m : Nat → Nat) : Prop :=
      R0 hpe m ∧ m (hp + 128 + sTmp1) = hp_c1 ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hpe m U64 (BitVec.ofNat 64 ch.curEpoch) hp_c1
    let R2 (hpe : Nat) (m : Nat → Nat) : Prop :=
      R1 hpe m ∧ m (hp + 128 + sTmp2) = hp_c2 ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hpe m (B 32) ((ch.nextRoot.bytes bs).take 64) hp_c2
    let R3 (hpe : Nat) (m : Nat → Nat) : Prop :=
      R2 hpe m ∧ m (hp + 128 + sTmp4) = hp_c3 ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hpe m U64 (BitVec.ofNat 64 ch.sendEpoch) hp_c3
    have sD : ∃ g, DetB (spec := spec) w M p (o + 16) 16
        (fun c => OutInv fp hp hpDyn q0 m_in hp2 c ∧ BitRegs w c ∧ c.data.mem = m2) g
        (fun _ cD => OutInv fp hp hpDyn q0 m_in hp_c1 cD ∧ BitRegs w cD ∧ R0 hp_c1 cD.data.mem) 16 :=
      lift_ex dD (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩) (fun _ cD ⟨_, _, hm⟩ ⟨hI, hB, hs0', hmL, hmV, hk⟩ =>
        ⟪hI, hB, ⟨hs0', ⟨fun z _ hz2 => (hk z hz2 (by unfold sTmp0; omega)).trans (congrFun hm z),
          (hk (hpDyn + 1) (by omega) (by unfold sTmp0; omega)).trans (congrFun hm _),
          (hk (hpDyn + 3) (by omega) (by unfold sTmp0; omega)).trans (congrFun hm _)⟩,
          u32_repr hw cD.data.mem hp2 hp_c1 hp2 (BitVec.ofNat 32 ch.dir) (by omega) le_rfl le_rfl hmL
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdir_lt]; exact hmV)⟩⟫)
    have sC : ∃ g, DetB (spec := spec) w M p (o + 32) 16
        (fun cD => OutInv fp hp hpDyn q0 m_in hp_c1 cD ∧ BitRegs w cD ∧ R0 hp_c1 cD.data.mem) g
        (fun _ cC => OutInv fp hp hpDyn q0 m_in hp_c2 cC ∧ BitRegs w cC ∧ R1 hp_c2 cC.data.mem) 16 :=
      lift_ex dC (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩) (fun _ cC ⟨_, _, hs0', ⟨hag, h1', h3'⟩, hRD⟩ ⟨hI, hB, hs1', hmL, hmV, hk⟩ =>
        ⟪hI, hB, ⟨⟨(hk _ (by unfold sTmp0; dsimp only [hp_c1]; omega) (scr_ne hp sTmp0 sTmp1)).trans hs0',
          ⟨agreeOn_keep_ne hag (by dsimp only [hp_c1]; omega) (by unfold sTmp1; omega) hk,
           (hk _ (by dsimp only [hp_c1]; omega) (by unfold sTmp1; omega)).trans h1',
           (hk _ (by dsimp only [hp_c1]; omega) (by unfold sTmp1; omega)).trans h3'⟩,
          repr_keep_ne (by dsimp only [hp_c2]; omega) (by unfold sTmp1; omega) hk U32 _ hp2 hRD⟩,
          hs1', u64_repr hw cC.data.mem hp2 hp_c2 hp_c1 (BitVec.ofNat 64 ch.curEpoch)
            (by dsimp only [hp_c1]; omega) (by dsimp only [hp_c1]; omega) le_rfl hmL
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]; exact hmV)⟩⟫)
    have sN : ∃ g, DetB (spec := spec) w M p (o + 48) 74
        (fun cA => OutInv fp hp hpDyn q0 m_in hp_c2 cA ∧ BitRegs w cA ∧ R1 hp_c2 cA.data.mem) g
        (fun _ cB => OutInv fp hp hpDyn q0 m_in hp_c3 cB ∧ BitRegs w cB ∧ R2 hp_c3 cB.data.mem) 2470 := by
      refine det_param_ex (fun c => c.data.mem) fun mA => ?_
      obtain ⟨_, dN⟩ := allocSlotSlice_det (spec := spec) (M := M) ℓ Pt 13 14 64 sTmp2 (o + 48) hbN
        bs ch.nextRoot hb0 fp dst hp hpDyn x q0 hp_c2 m0 m_in hw (by decide) (by decide) (by decide)
        (by decide) hdst_hb0 hlow0 hBlob hs0 hsl13 hsl14 hnrV hfBs
        (fits_mono hfh (by dsimp only [hp_c3, hp_c2, hp_c1]; omega)) mA
      exact lift_ex dN (fun _ ⟨⟨hI, hB, _⟩, hm⟩ => ⟨hI, hB, hm⟩)
        (fun _ _ ⟨⟨_, _, ⟨hs0', ⟨hag, h1', h3'⟩, hRD⟩, hs1', hRC⟩, hm⟩ ⟨hI, hB, hs2', hk, hRN⟩ =>
          have hle2 : hp2 ≤ hp_c2 := by dsimp only [hp_c2, hp_c1]; omega
          have hle23 : hp_c2 ≤ hp_c3 := hle_c23
          have hk' : ∀ z, z < hp_c2 → z ≠ hp + 128 + sTmp2 → _ := fun z hz hne => (hk z hz hne).trans (congrFun hm.symm z)
          ⟪hI, hB, ⟨⟨⟨(hk' _ (by unfold sTmp0; omega) (scr_ne hp sTmp0 sTmp2)).trans hs0',
            ⟨agreeOn_keep_ne hag hle2 (by unfold sTmp2; omega) hk',
             (hk' _ (by omega) (by unfold sTmp2; omega)).trans h1',
             (hk' _ (by omega) (by unfold sTmp2; omega)).trans h3'⟩,
            repr_keep_ne hle23 (by unfold sTmp2; omega) hk' U32 _ hp2 hRD⟩,
            (hk' _ (by unfold sTmp1; omega) (scr_ne hp sTmp1 sTmp2)).trans hs1',
            repr_keep_ne hle23 (by unfold sTmp2; omega) hk' U64 _ hp_c1 hRC⟩,
            hs2', Repr_mono_hb hle2 (B 32) _ hp_c2 hRN⟩⟫)
    have sS : ∃ g, DetB (spec := spec) w M p (o + 122) 16
        (fun cB => OutInv fp hp hpDyn q0 m_in hp_c3 cB ∧ BitRegs w cB ∧ R2 hp_c3 cB.data.mem) g
        (fun _ cS => OutInv fp hp hpDyn q0 m_in hp_c4 cS ∧ BitRegs w cS ∧ R3 hp_c4 cS.data.mem) 16 :=
      lift_ex dS (fun _ ⟨hI, hB, _⟩ => ⟨hI, hB⟩)
        (fun _ cS ⟨_, _, ⟨⟨hs0', ⟨hag, h1', h3'⟩, hRD⟩, hs1', hRC⟩, hs2', hRN⟩ ⟨hI, hB, hs4', hmL, hmV, hk⟩ =>
          have hle3 : hp2 ≤ hp_c3 := by dsimp only [hp_c2, hp_c1] at hle_c23; omega
          have hle34 : hp_c3 ≤ hp_c4 := by dsimp only [hp_c4]; omega
          ⟪hI, hB, ⟨⟨⟨⟨(hk _ (by unfold sTmp0; omega) (scr_ne hp sTmp0 sTmp4)).trans hs0',
            ⟨agreeOn_keep_ne hag hle3 (by unfold sTmp4; omega) hk,
             (hk _ (by omega) (by unfold sTmp4; omega)).trans h1',
             (hk _ (by omega) (by unfold sTmp4; omega)).trans h3'⟩,
            repr_keep_ne hle34 (by unfold sTmp4; omega) hk U32 _ hp2 hRD⟩,
            (hk _ (by unfold sTmp1; omega) (scr_ne hp sTmp1 sTmp4)).trans hs1',
            repr_keep_ne hle34 (by unfold sTmp4; omega) hk U64 _ hp_c1 hRC⟩,
            (hk _ (by unfold sTmp2; omega) (scr_ne hp sTmp2 sTmp4)).trans hs2',
            repr_keep_ne hle34 (by unfold sTmp4; omega) hk (B 32) _ hp_c2 hRN⟩,
            hs4', u64_repr hw cS.data.mem hp2 hp_c4 hp_c3 (BitVec.ofNat 64 ch.sendEpoch)
              (by omega) hle3 le_rfl hmL (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsnd_lt]; exact hmV)⟩⟫)
    have sPrm : ∃ g, DetB (spec := spec) w M p (o + 138) 52
        (fun cS => OutInv fp hp hpDyn q0 m_in hp_c4 cS ∧ BitRegs w cS ∧ R3 hp_c4 cS.data.mem) g
        (fun _ cC => OutInv fp hp hpDyn q0 m_in hp_sp cC ∧ BitRegs w cC ∧ R3 hp_sp cC.data.mem ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp cC.data.mem (.opt spqrParamsT) cpOptV (cC.data.regs u2)) 55 := by
      refine det_param_ex (fun c => c.data.mem) fun mS => ?_
      obtain ⟨_, dP⟩ := buildOptParams_det (spec := spec) (M := M) ℓ Pt 16 (o + 138) hbPrm
        ch.cpPresent ch.cp fp hp hpDyn q0 hp_c4 m_in hw (by decide) hcp01 hcpV
        hsl16 hsl17 hsl18 (fits_mono hfh (by dsimp only [hp_c4, hp_c3, hp_c2, hp_c1]; omega)) mS
      exact lift_ex dP (fun _ ⟨⟨hI, hB, _⟩, hm⟩ => ⟨hI, hB, hm⟩)
        (fun _ _ ⟨⟨_, _, ⟨⟨⟨hs0', ⟨hag, h1', h3'⟩, hRD⟩, hs1', hRC⟩, hs2', hRN⟩, hs4', hRS⟩, hm⟩ ⟨hI, hB, hk, hRP⟩ =>
          have hle4 : hp2 ≤ hp_c4 := by dsimp only [hp_c4]; dsimp only [hp_c2, hp_c1] at hle_c23; omega
          have hle4s : hp_c4 ≤ hp_sp := by dsimp only [hp_sp]; split_ifs <;> omega
          have hk' : ∀ z, z < hp_c4 → z ≠ hp + 128 + sTmp3 → _ := fun z hz hne => (hk z hz hne).trans (congrFun hm.symm z)
          ⟪hI, hB, ⟨⟨⟨⟨(hk' _ (by unfold sTmp0; omega) (scr_ne hp sTmp0 sTmp3)).trans hs0',
            ⟨agreeOn_keep_ne hag hle4 (by unfold sTmp3; omega) hk',
             (hk' _ (by omega) (by unfold sTmp3; omega)).trans h1',
             (hk' _ (by omega) (by unfold sTmp3; omega)).trans h3'⟩,
            repr_keep_ne hle4s (by unfold sTmp3; omega) hk' U32 _ hp2 hRD⟩,
            (hk' _ (by unfold sTmp1; omega) (scr_ne hp sTmp1 sTmp3)).trans hs1',
            repr_keep_ne hle4s (by unfold sTmp3; omega) hk' U64 _ hp_c1 hRC⟩,
            (hk' _ (by unfold sTmp2; omega) (scr_ne hp sTmp2 sTmp3)).trans hs2',
            repr_keep_ne hle4s (by unfold sTmp3; omega) hk' (B 32) _ hp_c2 hRN⟩,
            (hk' _ (by unfold sTmp4; omega) (scr_ne hp sTmp4 sTmp3)).trans hs4',
            repr_keep_ne hle4s (by unfold sTmp3; omega) hk' U64 _ hp_c3 hRS⟩,
            Repr_mono_hb hle4 (.opt spqrParamsT) _ _ hRP⟫)
    have s4 : ∃ g, DetB (spec := spec) w M p (o + 190) 601
        (fun cC => OutInv fp hp hpDyn q0 m_in hp_sp cC ∧ BitRegs w cC ∧ R3 hp_sp cC.data.mem ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hp2 hp_sp cC.data.mem (.opt spqrParamsT) cpOptV (cC.data.regs u2)) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp3 c' ∧ hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 195000 ∧
          KeepB c'.data.mem ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c'.data.mem
            (.opt spqrChainT) (ch.toOptChainV bs) (c'.data.mem (hpDyn + 4))) 9457100 := by
      clear hbIte hbD hbC hbN hbS hbPrm dD dC dS sD sC sN sS sPrm
      refine detParamWit (fun c => (c.data.mem, c.data.regs u2)) fun ⟨mC, prm_ptr⟩ hpairw => ?_
      obtain ⟨cw, ⟨_, _, ⟨⟨⟨⟨_, ⟨hagC, h1C, h3C⟩, hRDC⟩, _, hRCC⟩, _, hRNC⟩, _, hRSC⟩, hRPC⟩, hpair⟩ := hpairw
      obtain ⟨hmC, hprm⟩ := Prod.mk.inj hpair
      rw [hmC] at hagC h1C h3C hRDC hRCC hRNC hRSC hRPC; rw [hprm] at hRPC
      have hfit_sp : Fits w (hp_sp + 13) :=
        fits_mono hfh (by dsimp only [hp_sp, hp_c4, hp_c3, hp_c2, hp_c1]; split_ifs <;> omega)
      have hfit_ol : Fits w (hp_lhdr + 2 + 4 * 48600) :=
        fits_mono hfh (by dsimp only [hp_lhdr, hp_sp, hp_c4, hp_c3, hp_c2, hp_c1]; split_ifs <;> omega)
      have hc1_lt : hp2 < hp_c1 := by dsimp only [hp_c1]; omega
      have hc2_lt : hp_c1 < hp_c2 := by dsimp only [hp_c2]; omega
      have hc3_lt : hp_c2 < hp_c3 := by
        dsimp only [hp_c3]; generalize (9 * min ch.nextRoot.len 64) / w = q; omega
      have hc4_lt : hp_c3 < hp_c4 := by dsimp only [hp_c4]; omega
      have hsp_ge : hp_c4 ≤ hp_sp := by dsimp only [hp_sp]; split_ifs <;> omega
      clear_value hp_c1 hp_c2 hp_c3 hp_c4 hp_sp
      let mSp := chSpineMem mC hpDyn hp_sp hp2 hp_c1 hp_c2 hp_c3 prm_ptr
      obtain ⟨_, dSI⟩ := chSpineInit_det (spec := spec) (M := M) ℓ Pt (o + 190) hbSpI
        bs ch fp hp hpDyn q0 hp_sp hp2 hp_c1 hp_c2 hp_c3 prm_ptr m_in mC hw hsl19 hfit_sp
      have dOL := linksOuterLoop_det (spec := spec) (M := M) ℓ Pt (o + 267) hbOL
        bs ch hb0 fp dst hp hpDyn x hp_lhdr q0 m0 m_in mSp hw hdst_hb0 hlow0 hBlob
        hs0 hsl19 hlk0Eq hlk1Eq hlk2Eq hlk3Eq hcnt_le hlk0V hlk1V hlk2V hlk3V
        hhd_in (by dsimp only [hp_lhdr]; omega) hfBs hfit_ol
      have dFin := chFin_det (spec := spec) (M := M) ℓ Pt (o + 782) hbFin bs ch cpOptV
        (ch.toOptChainV bs) fp hp hpDyn q0 hp2 hp_c1 hp_c2 hp_c3 hp_sp hp_lhdr prm_ptr hp3
        m2 m_in mC mSp hw hhp2_in hsl19 hcnt_le hc1_lt hc2_lt hc3_lt (by omega) rfl hp3_eq
        hhp3_bound hfit_ol hopt_eq (fun _ hz hne => chSpineMem_below hz hne)
        (chSpineMem_reads mC hpDyn hp_sp hp2 hp_c1 hp_c2 hp_c3 prm_ptr (by omega))
        hagC h1C h3C hRDC hRCC hRNC hRSC hRPC
      exact seq_ex (lift_ex dSI (fun _ ⟨⟨hI, hB, ⟨⟨⟨⟨hs0', _⟩, hs1', _⟩, hs2', _⟩, hs4', _⟩, _⟩, hp_eq⟩ =>
        ⟨hI, hB, (Prod.mk.inj hp_eq).1, (Prod.mk.inj hp_eq).2, hs0', hs1', hs2', hs4'⟩)
        (fun _ _ _ h => h)) (seq_ex (oB := o + 782) (lb := 9) (l := 524) (tB := 9) (t := 9457009) dOL
          (lift_ex dFin (fun _ h => h) (fun _ _ _ ⟨hI, h1, h2, h3, h4, h5, h6⟩ => ⟨hI, h1, h2, ⟨h3, h4, h5⟩, h6⟩)))
    exact seq_ex hPre (iteFalse (L := 784) hbIte
      (fun c pc' ⟨hI, h1, h2, h3, h4, h5, h6⟩ => ⟨outInv_goto c pc' hI, h1, h2, h3, h4, h5, h6⟩)
      (detMonoEx (seq_ex (t := 9460000) sD (seq_ex sC (seq_ex sN (seq_ex sS (seq_ex (t := 9457175) sPrm s4)))))
        (fun _ h => h) (fun _ _ _ ⟨hI, h1, h2, ⟨h3, h4, h5⟩, h6⟩ => ⟨hI, h1, h2, h3, h4, h5, h6⟩))
      (fun _ _ ⟨_, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hcp1])
      (fun _ _ ⟨hI, hB, hm, _, _⟩ => ⟨hI, hB, hm⟩) (hoE := rfl)
      (hle := by clear * -; simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotLo_length, allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
        buildOptParamsCode_length, ldScr_length, linksOuterLoop_length])
      (hL := by clear * -; simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotLo_length, allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
        buildOptParamsCode_length, ldScr_length, linksOuterLoop_length]))

/-! ### 3d. Top-level `rSpqrOk = 1` specification (`spqrSplitOut_some_det`) -/

private theorem nat_lk_le (L s1 s2 s3 : Nat) :
    17 * L ≤ 17 * L + s1 + s2 + s3 :=
  Nat.le_trans (Nat.le_add_right _ s1)
    (Nat.le_trans (Nat.le_add_right _ s2) (Nat.le_add_right _ s3))

private theorem nat_3_le_17 {L K : Nat} (hLK : 17 * L ≤ K) : 3 * L ≤ K :=
  Nat.le_trans (Nat.mul_le_mul_right L (Nat.le_of_ble_eq_true rfl : 3 ≤ 17)) hLK

private theorem someAll_time_le (K : Nat) :
    16 + ((K + 4492020) + (2700 + (9465000 + 6))) ≤ K + 13999995 := by
  have h1 : 16 + ((K + 4492020) + (2700 + (9465000 + 6))) =
      K + (16 + (4492020 + (2700 + (9465000 + 6)))) := by ac_rfl
  rw [h1]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) K

private theorem ite_time_le (K : Nat) :
    (K + 13999995) + 2 ≤ K + 13999998 := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) K

private theorem top_time_le (K : Nat) :
    2 + (K + 13999998) ≤ K + 14000000 := by
  have h1 : 2 + (K + 13999998) = K + (2 + 13999998) := by ac_rfl
  rw [h1]

private theorem hp_bounds_aux {hpDyn hp1 hp2 hp3 L K : Nat}
    (hLK : 17 * L ≤ K)
    (hlo1 : hpDyn + 5 ≤ hp1)
    (hhi1 : hp1 ≤ hpDyn + 3 * L + 9008) :
    hpDyn + 5 ≤ hpDyn + (K + 14000000) ∧
    hpDyn + 3 * L + 9010 ≤ hpDyn + (K + 14000000) ∧
    hp1 + 30 ≤ hpDyn + (K + 14000000) ∧
    (hp2 ≤ hp1 + 30 → hp2 + 195000 ≤ hpDyn + (K + 14000000)) ∧
    (hp1 ≤ hp2 → hp2 ≤ hp3 → hpDyn ≤ hp3) ∧
    (hp2 ≤ hp1 + 30 → hp3 ≤ hp2 + 195000 → hp3 ≤ hpDyn + (K + 14000000)) ∧
    hpDyn ≤ hpDyn + (K + 14000000) := by
  have h3 : 3 * L ≤ K := by omega
  refine ⟨by omega, by omega, by omega, fun h => by omega, fun h1 h2 => by omega,
    fun h1 h2 => Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right h1 195000) (by omega)), by omega⟩

private theorem buildOptV1Code_eq (w o : Nat) :
    buildOptV1Code w o = AutoTemplatesSpqrOutV1Len.buildOptV1Code w o := by
  have h1 : ∀ k, revAll3Code k = AutoTemplatesSpqrOutV1Len.revAll3Code k := fun _ => rfl
  have h2 : ∀ k, calcAuthAndUcLenCode k = AutoTemplatesSpqrOutV1Len.calcAuthAndUcLenCode k := fun _ => rfl
  have h3 : ∀ k, calcEncDecLenCode k = AutoTemplatesSpqrOutV1Len.calcEncDecLenCode k := fun _ => rfl
  have h4 : ∀ k, calcChkLenCode k = AutoTemplatesSpqrOutV1Len.calcChkLenCode k := fun _ => rfl
  have h5 : openV1OutCode w = AutoTemplatesSpqrOutV1Len.openV1OutCode w := rfl
  have h6 : ∀ k, emitV1OuterHdr k = AutoTemplatesSpqrOutV1Len.emitV1OuterHdr k := fun _ => rfl
  have h7 : ∀ k, emitV1UcCode k = AutoTemplatesSpqrOutV1Len.emitV1UcCode k := fun _ => rfl
  have h8 : ∀ k, emitV1EncDecCode k = AutoTemplatesSpqrOutV1Len.emitV1EncDecCode k := fun _ => rfl
  have h9 : closeBytesBlobCode = AutoTemplatesSpqrOutV1Len.closeBytesBlobCode := rfl
  unfold buildOptV1Code AutoTemplatesSpqrOutV1Len.buildOptV1Code
    v1NonZeroArm AutoTemplatesSpqrOutV1Len.v1NonZeroArm
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; rfl

/-- **`rSpqrOk = 1` specification of `spqrSplitOut`**: consumes `FlatSpqrSlots` at `mem[hp .. hpDyn)`
and materializes `Repr … (.opt spqrStatePartsT) (some (st.toParts bs))` at `mem[fp + dst]` in
`≤ spqrOutBound st` steps and `≤ spqrOutBound st` heap words, for **every** `rHpBase : Fin numRegs`
(zero register side-conditions on `rHpBase`). -/
theorem spqrSplitOut_some_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (rHpBase : Fin numRegs) (dst oOut hb0 fp hp hpDyn x q0 : Nat) (m0 : Nat → Nat)
    (bs : Bytes) (st : FlatPqState) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut))
    (hhd : hp + 256 ≤ hpDyn) (hdst_hb0 : fp + dst < hb0) (hhb0 : hb0 ≤ hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hstV : st.Valid bs.length)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfDst : Fits w (fp + dst))
    (hfHp : Fits w (hpDyn + spqrOutBound st)) :
    ∃ g, DetB (spec := spec) w M p oOut spqrSplitOutLen
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs rSpqrOk = 1 ∧ c.data.regs rHpBase = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a) ∧
        FlatSpqrSlots c.data.mem hp hpDyn x st)
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        hpDyn ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hpDyn + spqrOutBound st ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (st.toParts bs)) (c'.data.mem (fp + dst)))
      (spqrOutBound st) := by
  obtain ⟨hvnV, hchV, hv1V⟩ := hstV
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := oOut + 2) hb
  have hbSome : BlockAt p (oOut + 8) (spqrOutSome w dst (oOut + 8)) :=
    ite_then_blk (o' := oOut + 8) hbIte
      (ho := by simp only [spqrOutNone_length])
  have hbSR : BlockAt p (oOut + 8)
      (initSomeCode +++ (buildOptV1Code w (oOut + 24) +++ (buildOptVnCode w (oOut + 1547) +++
        (buildOptChCode w (oOut + 1766) +++ finishOutCode dst)))) := by
    have hEq : spqrOutSome w dst (oOut + 8) =
        initSomeCode +++ (buildOptV1Code w (oOut + 24) +++ (buildOptVnCode w (oOut + 1547) +++
          (buildOptChCode w (oOut + 1766) +++ finishOutCode dst))) := by
      simp only [spqrOutSome, List.append_assoc,
        show oOut + 8 + 16 = oOut + 24 by omega,
        show oOut + 8 + 1539 = oOut + 1547 by omega,
        show oOut + 8 + 1758 = oOut + 1766 by omega]
    exact hEq ▸ hbSome
  obtain ⟨hbInit, sr1⟩ := blk_split (oB := oOut + 24) hbSR
  obtain ⟨hbV1, sr2⟩ := blk_split (oB := oOut + 1547) sr1
  obtain ⟨hbVn, sr3⟩ := blk_split (oB := oOut + 1766) sr2
    (ho := by simp only [buildOptVnCode, List.length_append, List.length_cons, List.length_nil,
      initBitRegsCode_length, ldSlotLo_length, iteCode_length, allocClampedSliceCode_length,
      stScr_length, allocWordBlobCode_length, buildOptParamsCode_length, ldScr_length])
  obtain ⟨hbCh, hbFin⟩ := blk_split (oB := oOut + 2565) sr3
    (ho := by simp only [buildOptChCode, List.length_append, List.length_cons, List.length_nil,
      initBitRegsCode_length, ldSlotLo_length, iteCode_length, allocWordBlobCode_length,
      stScr_length, allocClampedSliceCode_length, buildOptParamsCode_length, ldScr_length,
      linksOuterLoop_length])
  clear hb hbSome hbSR sr1 sr2 sr3
  refine detParamWit (fun c => c.data.mem) fun m_in hmw => ?_
  obtain ⟨cw, ⟨_, _, _, _, _, hlow0, hs0, encPtsRev, encPolysRev, decPtsRev, hstEq, hSCPts, hSCPol, hSCDec⟩, hm_cw⟩ := hmw
  rw [hm_cw] at hlow0 hs0 hstEq hSCPts hSCPol hSCDec
  -- Extract slot equalities from `slotsToFlat (fun k => m_in (hp + k)) ... = st`
  have hvnEq : st.vn = (slotsToFlat (fun k => m_in (hp + k)) encPtsRev encPolysRev decPtsRev).vn :=
    congrArg FlatPqState.vn hstEq.symm
  have hchEq : st.ch = (slotsToFlat (fun k => m_in (hp + k)) encPtsRev encPolysRev decPtsRev).ch :=
    congrArg FlatPqState.ch hstEq.symm
  have hv1Eq : st.v1 = (slotsToFlat (fun k => m_in (hp + k)) encPtsRev encPolysRev decPtsRev).v1 :=
    congrArg FlatPqState.v1 hstEq.symm
  -- Pre-branch 2 instructions: `[.copy xF rHpBase, .const u4 1]` (works for EVERY `rHpBase`!)
  have dPre : DetB (spec := spec) w M p oOut 2
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs rSpqrOk = 1 ∧ c.data.regs rHpBase = hp ∧ c.data.mem = m_in)
      (execs [.copy xF rHpBase, .const u4 1])
      (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hpDyn ∧
        c1.data.regs rSpqrOk = 1 ∧ c1.data.regs u4 = 1 ∧
        c1.data.regs xF = hp ∧ c1.data.mem = m_in) 2 := by
    refine (det_straight_len [.copy xF rHpBase, .const u4 1] oOut 2 hbPre rfl).mono'
      (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
      (fun c _ ⟨hq, hfp, hhp, hok, hbase, hm⟩ _ =>
        ⟨by simp [execs_queries, hq], by det_simp [hfp], by det_simp [hhp],
         by det_simp [rSpqrOk, hok], by det_simp [], by det_simp [hbase], hm⟩) le_rfl
  -- Heap milestones across Stages 1, 2, 3
  let hp1 := v1HeapEnd w hpDyn bs st.v1
  let hp2 := hp1 + if st.vn.present = 1 then
    ((9 * min st.vn.auth.len 64) / w + 2) + 4 + (if st.vn.cpPresent = 1 then 7 else 0) + 7 else 0
  let hp3 := hp2 + if st.ch.present = 1 then
    4 + ((9 * min st.ch.nextRoot.len 64) / w + 2) + 2 +
      (if st.ch.cpPresent = 1 then 7 else 0) + 13 + linksHeapSum w st.ch.links4 else 0
  have hhp1_bounds : hpDyn + 5 ≤ hp1 ∧
      hp1 ≤ hpDyn + 3 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) + 9008 :=
    v1HeapEnd_bounds hpDyn bs st.v1 hw
  obtain ⟨hhp1_lo, hhp1_hi⟩ := hhp1_bounds
  let Kout := 17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
    (st.v1.encPts.map SliceRef.len).sum +
    (st.v1.encPolys.map SliceRef.len).sum +
    (st.v1.decPts.map SliceRef.len).sum
  let Lout := st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length
  have hLK_out : 17 * Lout ≤ Kout := nat_lk_le Lout _ _ _
  obtain ⟨hbnd_init, hbnd_v1, hbnd_vn, hbnd_ch, hbnd_lo3, hbnd_hi3, hbnd_fin⟩ :=
    hp_bounds_aux (hp2 := hp2) (hp3 := hp3) hLK_out hhp1_lo hhp1_hi
  have hfit_v1 : Fits w (hpDyn + 3 * (st.v1.encPts.length + st.v1.encPolys.length +
      st.v1.decPts.length) + 9010) :=
    fits_mono hfHp hbnd_v1
  -- Stage 0: initSome_det (16 instrs at oOut + 8)
  have sInit := initSome_det (spec := spec) (M := M) (oOut + 8) hbInit fp hp hpDyn q0 m_in hw
    hhd (fits_mono hfHp hbnd_init)
  -- Stage 1: buildOptV1_det (1523 instrs at oOut + 24)
  have sV1 : ∃ g, DetB (spec := spec) w M p (oOut + 24) 1523
      (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c'.data.mem (hpDyn + 1)))
      (Kout + 4492020) :=
    AutoTemplatesSpqrOutV1.buildOptV1_det (spec := spec) (M := M) ℓ Pt (oOut + 24)
      (buildOptV1Code_eq w (oOut + 24) ▸ hbV1) bs st.v1
    encPtsRev encPolysRev decPtsRev hb0 fp dst hp hpDyn x q0 m0 m_in hw hhd hdst_hb0 hlow0 hBlob
    hs0 hv1V
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    hSCPts hSCPol hSCDec
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl)
    (by rw [hv1Eq]; rfl)
    hfBs hfit_v1
  -- Stage 2: buildOptVn_det (219 instrs at oOut + 1547), transporting V1's Repr
  have sVn : ∃ g, DetB (spec := spec) w M p (oOut + 1547) 219
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp1 c1 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c1.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c1.data.mem (hpDyn + 1))) g
      (fun _ c2 => OutInv fp hp hpDyn q0 m_in hp2 c2 ∧
        hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c2.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c2.data.mem (hpDyn + 1)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c2.data.mem
          (.opt spqrVnT) ((st.vn.toOptPB bs).map spqrVnToV) (c2.data.mem (hpDyn + 3)))
      2700 := by
    refine det_param_ex (fun c => c.data.mem) (fun m1 => ?_)
    obtain ⟨gVn, dVn⟩ := buildOptVn_det (spec := spec) (M := M) ℓ Pt (oOut + 1547) hbVn bs st.vn
      hb0 fp dst hp hpDyn x q0 hp1 m0 m_in hw hdst_hb0 hlow0 hBlob hs0 hvnV
      (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl)
      (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl)
      hfBs (fits_mono hfHp hbnd_vn) m1
    exact lift_ex dVn (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
      (fun _ c2 ⟨⟨_, hRV1⟩, hm⟩ ⟨hI, hle12, hhi12, hag12, hd1_eq, hRVn⟩ =>
        ⟨hI, hle12, hhi12,
         hd1_eq.symm ▸ Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ hle12 (.opt (B 32)) _ _
           (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag12 (.opt (B 32)) _ _ (hm ▸ hRV1)),
         hRVn⟩)
  -- Stage 3: buildOptCh_det (799 instrs at oOut + 1766), transporting V1's and Vn's Repr
  have sCh : ∃ g, DetB (spec := spec) w M p (oOut + 1766) 799
      (fun c2 => OutInv fp hp hpDyn q0 m_in hp2 c2 ∧
        hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c2.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c2.data.mem (hpDyn + 1)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp2 c2.data.mem
          (.opt spqrVnT) ((st.vn.toOptPB bs).map spqrVnToV) (c2.data.mem (hpDyn + 3))) g
      (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp3 c3 ∧
        hpDyn ≤ hp3 ∧ hp3 ≤ hpDyn + spqrOutBound st ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c3.data.mem (hpDyn + 1)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt spqrVnT) ((st.vn.toOptPB bs).map spqrVnToV) (c3.data.mem (hpDyn + 3)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt spqrChainT) (st.ch.toOptChainV bs) (c3.data.mem (hpDyn + 4)))
      9465000 := by
    refine detParamWit (fun c => c.data.mem) fun m2 hmw => ?_
    obtain ⟨cw, ⟨_, hle12, hhi12, _⟩, _⟩ := hmw
    obtain ⟨gCh, dCh⟩ := buildOptCh_det (spec := spec) (M := M) ℓ Pt (oOut + 1766) hbCh bs st.ch
      hb0 fp dst hp hpDyn x q0 hp2 m0 m_in hw hdst_hb0 hlow0 hBlob hs0 hchV
      (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl)
      (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl)
      (by rw [hchEq]; rfl) (by rw [hchEq]; rfl)
      (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl)
      hfBs (fits_mono hfHp (hbnd_ch hhi12)) m2
    exact lift_ex dCh (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
      (fun _ c3 ⟨⟨_, _, _, hRV1, hRVn⟩, hm⟩ ⟨hI, hle23, hhi23, hag23, hd1_eq, hd3_eq, hRCh⟩ =>
        ⟨hI, hbnd_lo3 hle12 hle23, hbnd_hi3 hhi12 hhi23,
         hd1_eq.symm ▸ Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ hle23 (.opt (B 32)) _ _
           (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag23 (.opt (B 32)) _ _ (hm ▸ hRV1)),
         hd3_eq.symm ▸ Repr_mono w (@sEnc (atomicSig ℓ Pt) _) _ hle23 (.opt spqrVnT) _ _
           (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag23 (.opt spqrVnT) _ _ (hm ▸ hRVn)),
         hRCh⟩)
  -- Stage 4: finishOut_det (6 instrs at oOut + 2565)
  have sFin : ∃ g, DetB (spec := spec) w M p (oOut + 2565) 6
      (fun c3 => OutInv fp hp hpDyn q0 m_in hp3 c3 ∧
        hpDyn ≤ hp3 ∧ hp3 ≤ hpDyn + spqrOutBound st ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt (B 32)) (st.v1.toOptBytes bs) (c3.data.mem (hpDyn + 1)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt spqrVnT) ((st.vn.toOptPB bs).map spqrVnToV) (c3.data.mem (hpDyn + 3)) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp3 c3.data.mem
          (.opt spqrChainT) (st.ch.toOptChainV bs) (c3.data.mem (hpDyn + 4))) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        hpDyn ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hpDyn + spqrOutBound st ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (st.toParts bs)) (c'.data.mem (fp + dst)))
      6 := by
    obtain ⟨gFin, dFin⟩ := finishOut_det (spec := spec) (M := M) ℓ Pt dst (oOut + 2565) hbFin
      hb0 fp hp hpDyn hp3 q0 m0 m_in (st.v1.toOptBytes bs) ((st.vn.toOptPB bs).map spqrVnToV)
      (st.ch.toOptChainV bs) hw hhb0 (lt_of_lt_of_le hdst_hb0 hhb0) hfDst
      (fits_mono hfHp hbnd_fin) hlow0
    exact lift_ex dFin
      (fun _ ⟨hI, _, _, h1, h2, h3⟩ => ⟨hI, h1, h2, h3⟩)
      (fun _ c' ⟨_, hlo3, hhi3, _⟩ ⟨hq', hfp', hhp', hlow', hR⟩ =>
        ⟨hq', hfp', hhp' ▸ hlo3, hhp' ▸ hhi3, hlow', hR⟩)
  -- Compose spqrOutSome (2563 instrs at oOut + 8)
  have sChFin := seq_ex sCh sFin (ho := by clear * -; omega)
  have sVnEnd := seq_ex sVn sChFin (ho := by clear * -; omega)
  have sV1End := seq_ex sV1 sVnEnd (ho := by clear * -; omega)
  have hSomeAll : ∃ g, DetB (spec := spec) w M p (oOut + 8) 2563
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs xF = hp ∧ c.data.mem = m_in) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        hpDyn ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hpDyn + spqrOutBound st ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (st.toParts bs)) (c'.data.mem (fp + dst)))
      (Kout + 13999995) :=
    seq_ex (t := Kout + 13999995) sInit sV1End
      (ho := by clear * -; omega)
      (ht := someAll_time_le Kout)
  have hIte : ∃ g, DetB (spec := spec) w M p (oOut + 2) (spqrSplitOutLen - 2)
      (fun c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hpDyn ∧
        c1.data.regs rSpqrOk = 1 ∧ c1.data.regs u4 = 1 ∧
        c1.data.regs xF = hp ∧ c1.data.mem = m_in) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        hpDyn ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hpDyn + spqrOutBound st ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (st.toParts bs)) (c'.data.mem (fp + dst)))
      (Kout + 13999998) :=
    ite_true_ex (.eq rSpqrOk u4) (spqrOutNone dst) (spqrOutSome w dst (oOut + 8))
      (oOut + 2) hbIte hSomeAll
      (fun c _ ⟨_, _, _, hok, hu4, _⟩ => by simp [condHolds, hok, hu4])
      (fun _ _ ⟨hq, hfp, hhp, _, _, hxF, hm⟩ => ⟨hq, hfp, hhp, hxF, hm⟩)
      (hoT := by simp only [spqrOutNone_length])
      (hlt := by simp only [spqrOutSome_length])
      (hL := by unfold spqrSplitOutLen; simp only [spqrOutNone_length, spqrOutSome_length])
      (ht := ite_time_le Kout)
  exact lift_ex
    (seq_ex (l := spqrSplitOutLen) (t := spqrOutBound st) ⟨execs _, dPre⟩ hIte
      (ho := by clear * -; omega)
      (hl := by unfold spqrSplitOutLen; clear * -; omega)
      (ht := top_time_le Kout)).choose_spec
    (fun _ ⟨⟨hq, hfp, hhp, hok, hbase, _, _⟩, hm⟩ => ⟨hq, hfp, hhp, hok, hbase, hm⟩)
    (fun _ _ _ h => h)

end Det

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut
