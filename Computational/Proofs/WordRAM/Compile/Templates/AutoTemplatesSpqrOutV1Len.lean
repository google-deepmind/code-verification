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
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Stage 1a/1b (`revAll3` & byte-length pass) proof module for `Templates/SpqrStateSplitOut`

Shard-internal helper module isolating the Stage 1a (`revAll3_det`) and Stage 1b
(`calcAuthAndUcLen_det`, `calcEncDecLen_det`, `calcChkLen_det`) proofs and shared `OutInv`/`BitRegs`
helpers from `AutoTemplatesSpqrOutV1` and `SpqrStateSplitOut`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len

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
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatParams FlatVn
  FlatDir FlatLink FlatChain v1MaxBytesTag v1EncTag v1DecTag FlatV1 FlatPqState readDirAt
  readLinkAt slotsToFlat rSpqrOk SliceChain FlatSpqrSlots)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs blkSplit detLiftEx
  detLoopDone detLoopStep detMonoEx detParamEx detParamWit detSeqEx detStraightLen detVacEx detWhileEx
  execs_avoidRegs execs_noStore execs_regOnly loopParts RegOnlyAvoid reg_upd_apply repr_congr_ptr
  repr_congr_val repr_of_mem_eq repr_upd_outside upd_at_ne upd_ne_eq upd_self_eq)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteFalse iteTrue iteTrueNil)


section PureSplit

private theorem vspec_unique_local {n : Nat} {a b : List (BitVec 8)}
    (ha : VSpec n a) (hb : VSpec n b) : a = b := by
  have hlen : a.length = b.length := by
    have ha0 := ha.len_pos
    have hb0 := hb.len_pos
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := ha.last_lt
      have h2 := hb.cont_ge (a.length - 1) (by omega)
      omega
    · have h1 := hb.last_lt
      have h2 := ha.cont_ge (b.length - 1) (by omega)
      omega
  refine List.ext_getElem hlen fun j hj1 hj2 => ?_
  apply BitVec.eq_of_toNat_eq
  rw [ha.bytes j hj1, hb.bytes j hj2]

private theorem vspec_singleton_local {n : Nat} (hn : n < 128) :
    VSpec n [BitVec.ofNat 8 n] := by
  refine ⟨by simp, fun j hj => ?_, by simp [hn], fun _ hi => by simp at hi⟩
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256),
    vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hn]
  omega

theorem leb_of_lt128 {n : Nat} (hn : n < 128) : leb n = [BitVec.ofNat 8 n] :=
  vspec_unique_local (leb_facts n).1 (vspec_singleton_local hn)

theorem esr_leb_vspec (n : Nat) :
    VSpec n (Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 128
    · rw [leb_lt128 hlt]
      exact vspec_singleton_local hlt
    · have hge : 128 ≤ n := by omega
      rw [leb_ge128 hge]
      have hv := ih (n / 128) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
            vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]
          omega
        · simp only [List.getElem_cons_succ]
          rw [← vbyte_succ]
          exact hv.bytes j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m,
            (Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb
              (n / 128)).length = m + 1 :=
          ⟨(Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb
              (n / 128)).length - 1, by have := hv.len_pos; omega⟩
        have hlast := hv.last_lt
        rw [hm] at hlast ⊢
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; exact hge
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact hv.cont_ge i (by omega)

theorem leb_eq_esr (n : Nat) :
    leb n = Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb n :=
  vspec_unique_local (leb_facts n).1 (esr_leb_vspec n)

theorem leb_length_eq_lebLen (n : Nat) : (leb n).length = lebLen n := by
  unfold lebLen
  rw [leb_eq_esr]

theorem leb_pos (n : Nat) : 1 ≤ (leb n).length := (leb_facts n).1.len_pos

@[expose] def lebLen64 (n : Nat) : Nat := (leb (n % 2 ^ 64)).length

@[expose] def u64FldLen (u : Nat) : Nat := if u = 0 then 0 else 1 + (leb u).length

@[expose] def bytesUncondLen (L : Nat) : Nat := 1 + lebLen64 L + L

@[expose] def bytesFldLen (L : Nat) : Nat := if L = 0 then 0 else bytesUncondLen L

@[expose] def repSlicesLen (l : List SliceRef) : Nat :=
  (l.map fun s => bytesUncondLen s.len).sum

@[expose] def encRepSlices (tb : BitVec 8) (bs : Bytes) (l : List SliceRef) : Bytes :=
  l.flatMap fun s => encBytesUncond tb (s.bytes bs)

theorem sliceRef_bytes_length {s : SliceRef} {bs : Bytes} (hs : s.Valid bs.length) :
    (s.bytes bs).length = s.len := by
  unfold SliceRef.bytes
  rw [List.length_take, List.length_drop]
  unfold SliceRef.Valid at hs
  omega

theorem sliceRef_bytes_take {s : SliceRef} (bs : Bytes) (K : Nat) :
    (s.bytes bs).take K = (bs.drop s.pos).take (min s.len K) := by
  unfold SliceRef.bytes
  rw [List.take_take, Nat.min_comm]

private theorem testBit_eq_div_mod (m k : Nat) :
    m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
  have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h : (m / 2 ^ k) % 2 with _ | _ | _
  · rfl
  · rfl
  · omega

private theorem or_two_mul8 (k : Nat) : (k * 8) ||| 2 = k * 8 + 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  rcases i with _ | _ | i
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]
    apply decide_eq_decide.mpr; omega
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]
    apply decide_eq_decide.mpr; omega
  · have h2 : (2 : Nat).testBit (i + 2) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h2, Bool.or_false, testBit_eq_div_mod, testBit_eq_div_mod]
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [Nat.pow_add]; ring
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hdiv : (k * 8 + 2) / 4 = (k * 8) / 4 := by omega
    rw [hdiv]

private theorem encodeKey_varint (k : Nat) (hk : k < 16) :
    encodeKey (BitVec.ofNat 32 k) .varint = [BitVec.ofNat 8 (8 * k)] := by
  unfold encodeKey WireType.toU32
  rw [encodeVarint_eq_leb]
  have hval : (((BitVec.ofNat 32 k <<< 3) ||| 0#32).zeroExtend 64).toNat = 8 * k := by
    simp only [BitVec.or_zero, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    norm_num
    omega
  rw [hval, leb_of_lt128 (by omega)]

private theorem encodeKey_lenDelim (k : Nat) (hk : k < 16) :
    encodeKey (BitVec.ofNat 32 k) .lengthDelimited = [BitVec.ofNat 8 (8 * k + 2)] := by
  unfold encodeKey WireType.toU32
  rw [encodeVarint_eq_leb]
  have hval : (((BitVec.ofNat 32 k <<< 3) ||| 2#32).zeroExtend 64).toNat = 8 * k + 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    have hm1 : (k % 4294967296 * 8) % 4294967296 = k * 8 := by omega
    have hm2 : (2 : Nat) % 4294967296 = 2 := by norm_num
    rw [hm1, hm2, or_two_mul8]
    omega
  rw [hval, leb_of_lt128 (by omega)]

theorem encodeUint32_eq_u64Fld (k u : Nat) (hk : k < 16) (hu : u < 2 ^ 32) :
    encodeUint32Field (BitVec.ofNat 32 k) (BitVec.ofNat 32 u) =
      encU64Field (BitVec.ofNat 8 (8 * k)) u := by
  unfold encodeUint32Field encU64Field
  have hto : (BitVec.ofNat 32 u).toNat = u := Nat.mod_eq_of_lt hu
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hbne : (BitVec.ofNat 32 u == 0#32) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hu0 (by have := congrArg BitVec.toNat h; simpa [hto] using this))
    have hze : ((BitVec.ofNat 32 u).zeroExtend 64).toNat = u := by
      rw [BitVec.toNat_setWidth, hto, Nat.mod_eq_of_lt (lt_trans hu (by decide))]
    simp [hbne, hu0, encodeKey_varint k hk, encodeVarint_eq_leb, hze]

theorem encodeUint64_eq_u64Fld (k u : Nat) (hk : k < 16) (hu : u < 2 ^ 64) :
    encodeUint64Field (BitVec.ofNat 32 k) (BitVec.ofNat 64 u) =
      encU64Field (BitVec.ofNat 8 (8 * k)) u := by
  unfold encodeUint64Field encU64Field
  have hto : (BitVec.ofNat 64 u).toNat = u := Nat.mod_eq_of_lt hu
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hbne : (BitVec.ofNat 64 u == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hu0 (by have := congrArg BitVec.toNat h; simpa [hto] using this))
    simp [hbne, hu0, encodeKey_varint k hk, encodeVarint_eq_leb, hto]

theorem encodeBool4_eq (c : Nat) :
    encodeBoolField 4#32 (decide (c = 1)) = if c = 1 then [0x20#8, 0x01#8] else [] := by
  unfold encodeBoolField
  have hk := encodeKey_varint 4 (by decide)
  by_cases hc : c = 1 <;> simp [hc, hk]

theorem encodeBytesUncond_eq_v1 (k : Nat) (hk : k < 16) (s : Bytes) :
    encodeBytesUncond (BitVec.ofNat 32 k) s =
      encBytesUncond (BitVec.ofNat 8 (8 * k + 2)) s := by
  unfold encodeBytesUncond encBytesUncond
  rw [encodeKey_lenDelim k hk, encodeVarint_eq_leb]
  rfl

theorem encodeBytesField_eq_v1 (k : Nat) (hk : k < 16) (s : Bytes) :
    encodeBytesField (BitVec.ofNat 32 k) s =
      encBytesField (BitVec.ofNat 8 (8 * k + 2)) s := by
  unfold encodeBytesField encBytesField
  rw [encodeBytesUncond_eq_v1 k hk]

theorem encodeRepBytes_eq_v1 (k : Nat) (hk : k < 16) (bs : Bytes) (l : List SliceRef) :
    encodeRepeatedBytes (BitVec.ofNat 32 k) (l.map (·.bytes bs)) =
      encRepSlices (BitVec.ofNat 8 (8 * k + 2)) bs l := by
  unfold encodeRepeatedBytes encRepSlices
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.flatMap_cons]
    rw [encodeBytesUncond_eq_v1 k hk, ih]

theorem encodeMsg_id_eq_subMsg (k : Nat) (hk : k < 16) (raw : Bytes) :
    encodeMessage id (BitVec.ofNat 32 k) raw =
      encSubMsg (BitVec.ofNat 8 (8 * k + 2)) raw := by
  unfold encodeMessage encSubMsg id
  dsimp only
  rw [encodeKey_lenDelim k hk, encodeVarint_eq_leb]
  rfl

theorem encU64Field_length (tb : BitVec 8) (u : Nat) :
    (encU64Field tb u).length = u64FldLen u := by
  unfold encU64Field u64FldLen
  split_ifs <;> simp [Nat.add_comm]

theorem encBytesUncond_length (tb : BitVec 8) (s : Bytes) :
    (encBytesUncond tb s).length = bytesUncondLen s.length := by
  unfold encBytesUncond bytesUncondLen lebLen64
  simp
  omega

theorem encBytesField_length (tb : BitVec 8) (s : Bytes) :
    (encBytesField tb s).length = bytesFldLen s.length := by
  unfold encBytesField bytesFldLen
  cases s <;> simp [encBytesUncond_length]

theorem encSubMsg_length (tb : BitVec 8) (raw : Bytes) :
    (encSubMsg tb raw).length = bytesUncondLen raw.length := by
  unfold encSubMsg bytesUncondLen lebLen64
  simp
  omega

theorem encRepSlices_length (tb : BitVec 8) (bs : Bytes) (l : List SliceRef)
    (hl : ∀ s ∈ l, s.Valid bs.length) :
    (encRepSlices tb bs l).length = repSlicesLen l := by
  unfold encRepSlices repSlicesLen
  induction l with
  | nil => simp
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [encBytesUncond_length, sliceRef_bytes_length (hl s (.head _)),
      ih (fun x hx => hl x (.tail _ hx))]

theorem bytesUncondLen_bound (L : Nat) :
    bytesUncondLen L ≤ 2 + 2 * L := by
  unfold bytesUncondLen lebLen64
  by_cases hlt : L < 128
  · have hm : L % 2 ^ 64 = L := Nat.mod_eq_of_lt (lt_trans hlt (by decide))
    rw [hm, leb_of_lt128 hlt]
    simp; omega
  · have hle := leb_len_mod64 L
    omega

theorem repSlicesLen_le (l : List SliceRef) :
    repSlicesLen l ≤ 2 * l.length + 2 * (l.map SliceRef.len).sum := by
  unfold repSlicesLen
  induction l with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hb := bytesUncondLen_bound s.len
    omega

theorem bytesFldLen_le (L : Nat) : bytesFldLen L ≤ L + 11 := by
  unfold bytesFldLen bytesUncondLen lebLen64
  split_ifs
  · omega
  · have := leb_len_mod64 L; omega

theorem five_n_plus_88_fits {w n : Nat} (hw : 64 ≤ w) (hf : Fits w (9 * n + 1)) :
    Fits w (5 * n + 88) := by
  by_cases hn : n ≤ 22
  · exact fits_64 hw (by omega)
  · exact fits_mono hf (by omega)

end PureSplit

local macro:65 a:term:65 " +++ " b:term:66 : term => `(($a : List (RAMInstr numRegs)) ++ ($b : List (RAMInstr numRegs)))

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

/-! ### `@[simp]` block lengths -/

@[simp] theorem ldScr_length (s : Nat) (d : Fin numRegs) : (ldScr s d).length = 3 := rfl
@[simp] theorem stScr_length (s : Nat) (src : Fin numRegs) : (stScr s src).length = 3 := rfl
@[simp] theorem ldSlotHi_length (k : Nat) (d : Fin numRegs) : (ldSlotHi k d).length = 3 := rfl
@[simp] theorem ldSlotLo_length (k : Nat) (d : Fin numRegs) : (ldSlotLo k d).length = 5 := rfl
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

end Code

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

local syntax "⟪" term,+ "⟫" : term
local macro_rules
  | `(⟪ $x ⟫) => `($x)
  | `(⟪ $x, $xs,* ⟫) => `(And.intro $x ⟪ $xs,* ⟫)

theorem blk_split {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  blkSplit h ho

theorem seq_ex {o la lb oB l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p oB lb Mid gB (fun _ c'' => Post c'') tB)
    (ho : o + la = oB := by omega)
    (hl : la + lb = l := by first | rfl | omega)
    (ht : tA + tB ≤ t := by first | exact Nat.le_refl _ | omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t :=
  detSeqEx hA hB ho hl ht

theorem lift_ex {o l t : Nat} {Pre Pre' Post : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Q c c' → Post c') :
    ∃ g', DetB (spec := spec) w M p o l Pre' g' (fun _ c' => Post c') t :=
  detLiftEx h hPre hPost

theorem det_param_ex {α : Type} {o l t : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (param : RAMCfg numRegs → α)
    (h : ∀ v : α, ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ param c = v) g
      (fun _ c' => Post c') t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  detParamEx param h

theorem scr_ne (hp a b : Nat) (h : a ≠ b := by decide) :
    hp + 128 + a ≠ hp + 128 + b := by omega

theorem det_straight_len (code : List (RAMInstr numRegs)) (o len : Nat)
    (hb : BlockAt p o code) (hlen : code.length = len := by simp) :
    DetB (spec := spec) w M p o len (SafeAll w code) (execs code) (fun _ _ => True) len :=
  detStraightLen code o len hb hlen

private theorem v1LenStr {code : List (RAMInstr numRegs)} {o len : Nat}
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o code)
    (hs : ∀ c, Pre c → SafeAll w code c) (hp : ∀ c, Pre c → Post (execs code c))
    (hlen : code.length = len := by simp [ldScr, stScr, ldSlotHi, ldSlotLo]) :
    ∃ g, DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') len :=
  ⟨execs code, (det_straight_len code o len hb hlen).mono' hs (fun c _ hc _ => hp c hc) le_rfl⟩

theorem sb_slice_eq {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hw0 : 0 < w)
    (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length)
    (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega),
    ← gD_drop, ← fl_drop, ← gD_take (n := 9 * slice.length) hi,
    ← fl_take, hslice, ← enc_gD_fl slice hi]

theorem bytes_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {hbase hp_cur p_ptr : Nat}
    {mem : Nat → Nat} (slice : List (BitVec 8))
    (hp0 : 0 < p_ptr) (hfL : Fits w (9 * slice.length + 1))
    (hBlob : BlobAt w mem hbase hp_cur p_ptr (BitCodec.encode slice)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp_cur mem (B 32) slice p_ptr := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  have hlen : (BitCodec.encode slice).length = 9 * slice.length + 1 := enc_len slice
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, hlen]
  exact ⟨hp0, hfL, hBlob⟩

theorem repr_some_mk {S : Sig} {hb hp_cur p_ptr x1 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {mem : Nat → Nat}
    {t : Ty S} {a : t.denote}
    (h1 : Repr w enc hb hp_cur mem t a x1)
    (hm1 : mem p_ptr = x1) (hp0 : 0 < p_ptr) (hbp : hb ≤ p_ptr) (hp1 : p_ptr + 1 ≤ hp_cur) :
    Repr w enc hb hp_cur mem (.opt t) (some a) p_ptr :=
  ⟨hp0, hbp, hp1, hm1 ▸ h1⟩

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

theorem outInv_goto {fp hp hpDyn q0 hp_cur : Nat} {m_in : Nat → Nat}
    (c : RAMCfg numRegs) (pc' : Nat) (h : OutInv fp hp hpDyn q0 m_in hp_cur c) :
    OutInv fp hp hpDyn q0 m_in hp_cur (goto c pc') := h

/-- Bit-stream register invariant (`xW = w`, `xMask = 2^w - 1`, `xB = 511`). -/
@[expose] def BitRegs (w : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511

theorem bitRegs_goto (c : RAMCfg numRegs) (pc' : Nat) (h : BitRegs w c) :
    BitRegs w (goto c pc') := h

theorem bitRegs_of_eq {c c' : RAMCfg numRegs} (hB : BitRegs w c)
    (hW : c'.data.regs xW = c.data.regs xW)
    (hM : c'.data.regs xMask = c.data.regs xMask)
    (hxB : c'.data.regs xB = c.data.regs xB) : BitRegs w c' :=
  ⟨hW.trans hB.1, hM.trans hB.2.1, hxB.trans hB.2.2⟩

theorem outInv_regOnly {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_cur : Nat}
    {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (hI : OutInv fp hp hpDyn q0 m_in hp_cur c)
    (hR : RegOnlyAvoid [regFp, regHp, xF] code = true) :
    OutInv fp hp hpDyn q0 m_in hp_cur (execs code c) := by
  have ⟨hm, hregs⟩ := execs_regOnly [regFp, regHp, xF] code c hR
  exact ⟨by rw [execs_queries]; exact hI.1,
    (hregs regFp (by decide)).trans hI.2.1, (hregs regHp (by decide)).trans hI.2.2.1,
    (hregs xF (by decide)).trans hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
    by rw [hm]; exact hI.2.2.2.2.2.2.1, by rw [hm]; exact hI.2.2.2.2.2.2.2.1,
    by rw [hm]; exact hI.2.2.2.2.2.2.2.2.1, by rw [hm]; exact hI.2.2.2.2.2.2.2.2.2.1,
    by rw [hm]; exact hI.2.2.2.2.2.2.2.2.2.2⟩

theorem bitRegs_avoid {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hB : BitRegs w c) (hA : AvoidRegs [xW, xMask, xB] code = true) :
    BitRegs w (execs code c) :=
  ⟨(execs_avoidRegs [xW, xMask, xB] code c hA xW (by decide)).trans hB.1,
   (execs_avoidRegs [xW, xMask, xB] code c hA xMask (by decide)).trans hB.2.1,
   (execs_avoidRegs [xW, xMask, xB] code c hA xB (by decide)).trans hB.2.2⟩

theorem outInv_of_upd {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_cur : Nat}
    {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (hI : OutInv fp hp hpDyn q0 m_in hp_cur c)
    (hA : AvoidRegs [regFp, regHp, xF] code = true)
    (hkeep : ∀ z, z < hp + 128 ∨ z = hp + 128 + sRes ∨
        (hp + 256 ≤ z ∧ z < hpDyn) ∨ z = hpDyn ∨ z = hpDyn + 2 →
      (execs code c).data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_cur (execs code c) := by
  have hregs := execs_avoidRegs [regFp, regHp, xF] code c hA
  exact ⟨by rw [execs_queries]; exact hI.1,
    (hregs regFp (by decide)).trans hI.2.1, (hregs regHp (by decide)).trans hI.2.2.1,
    (hregs xF (by decide)).trans hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
    (hkeep _ (.inr (.inl rfl))).trans hI.2.2.2.2.2.2.1,
    (hkeep _ (.inr (.inr (.inr (.inl rfl))))).trans hI.2.2.2.2.2.2.2.1,
    (hkeep _ (.inr (.inr (.inr (.inr rfl))))).trans hI.2.2.2.2.2.2.2.2.1,
    fun z hz => (hkeep z (.inl hz)).trans (hI.2.2.2.2.2.2.2.2.2.1 z hz),
    fun z hz1 hz2 => (hkeep z (.inr (.inr (.inl ⟨hz1, hz2⟩)))).trans
      (hI.2.2.2.2.2.2.2.2.2.2 z hz1 hz2)⟩

theorem outInv_of_scr_keep {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_cur : Nat}
    {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (hI : OutInv fp hp hpDyn q0 m_in hp_cur c)
    (hA : AvoidRegs [regFp, regHp, xF] code = true)
    (hk : ∀ z, ¬(hp + 128 ≤ z ∧ z < hp + 128 + sRes) → (execs code c).data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_cur (execs code c) :=
  outInv_of_upd hI hA fun z hz => hk z (by
    have hhd := hI.2.2.2.2.1; unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega)

theorem outInv_of_keep {fp hp hpDyn q0 hp_cur hp_next : Nat} {m_in : Nat → Nat}
    {c c' : RAMCfg numRegs} (hI : OutInv fp hp hpDyn q0 m_in hp_cur c)
    (hq : c'.queries = q0) (hfp : c'.data.regs regFp = fp)
    (hhp : c'.data.regs regHp = hp_next) (hxF : c'.data.regs xF = hp + 128)
    (hle : hp_cur ≤ hp_next) (hkeep : ∀ z, z < hp_cur → c'.data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_next c' := by
  obtain ⟨_, _, _, _, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩ := hI
  exact ⟨hq, hfp, hhp, hxF, hhd, by omega,
    (hkeep _ (by unfold sRes; omega)).trans hsR, (hkeep _ (by omega)).trans hm0,
    (hkeep _ (by omega)).trans hm2, fun z hz => (hkeep z (by omega)).trans (hlo z hz),
    fun z hz1 hz2 => (hkeep z (by omega)).trans (hch z hz1 hz2)⟩

theorem outInv_of_scr_hp {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_cur hp_next : Nat}
    {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (hI : OutInv fp hp hpDyn q0 m_in hp_cur c)
    (hA : AvoidRegs [regFp, xF] code = true)
    (hhp : (execs code c).data.regs regHp = hp_next) (hle : hp_cur ≤ hp_next)
    (hk : ∀ z, z < hpDyn + 5 → ¬(hp + 128 ≤ z ∧ z < hp + 128 + sRes) →
      (execs code c).data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_next (execs code c) := by
  have hr := execs_avoidRegs [regFp, xF] code c hA
  obtain ⟨hq, hfp, _, hxF, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩ := hI
  exact ⟨by rw [execs_queries, hq], (hr regFp (by decide)).trans hfp, hhp, (hr xF (by decide)).trans hxF,
    hhd, by omega, (hk _ (by unfold sRes; omega) (by unfold sRes; omega)).trans hsR,
    (hk _ (by omega) (by unfold sRes; omega)).trans hm0,
    (hk _ (by omega) (by unfold sRes; omega)).trans hm2,
    fun z hz => (hk z (by omega) (by unfold sRes; omega)).trans (hlo z hz),
    fun z hz1 hz2 => (hk z (by omega) (by unfold sRes; omega)).trans (hch z hz1 hz2)⟩

local macro_rules
  | `(tactic| det_frame) => `(tactic| first
      | exact outInv_regOnly (by assumption) (by first | rfl | decide)
      | exact bitRegs_avoid (by assumption) (by first | rfl | decide))

theorem ldScr_det (o s : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldScr s d))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hs : s ≤ 31) (hd_ne : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xF ∧ d ≠ u5)
    (hfh : Fits w hp_cur) :
    DetB (spec := spec) w M p o 3 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (ldScr s d))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + 128 + s) ∧
        ∀ r : Fin numRegs, r ≠ d → r ≠ u5 → c'.data.regs r = c.data.regs r) 3 := by
  det_blk hb [ldScr] unfolding [OutInv]

theorem stScr_det (o s : Nat) (src : Fin numRegs) (hb : BlockAt p o (stScr s src))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hs : s < 31) (hsrc : src ≠ u5) (hfh : Fits w hp_cur) :
    DetB (spec := spec) w M p o 3 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (stScr s src))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + s) (c.data.regs src) ∧
        ∀ r : Fin numRegs, r ≠ u5 → c'.data.regs r = c.data.regs r) 3 := by
  det_blk hb [stScr, sRes] unfolding [OutInv]

theorem ldSlotHi_det (o k : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldSlotHi k d))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w)
    (hk1 : 64 ≤ k) (hk2 : k < 128)
    (hd_ne : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xF ∧ d ≠ u5) (hfh : Fits w hp_cur) :
    DetB (spec := spec) w M p o 3 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (ldSlotHi k d))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = m_in (hp + k) ∧
        ∀ r : Fin numRegs, r ≠ d → r ≠ u5 → c'.data.regs r = c.data.regs r) 3 := by
  have haddr : hp + 128 - (128 - k) = hp + k := by omega
  det_blk hb [ldSlotHi, haddr] unfolding [OutInv]


/-! ### 3b. Stage 1 (`buildOptV1_det`): `revAll3`, byte-length pass, and `64000`-byte `V1OutSt` emitter -/

local macro "somega" : tactic => `(tactic|
  (try dsimp only [sRem, sCur, sPtsFwd, sPolFwd, sDecFwd, sPtsSum, sPolSum, sDecSum,
    sAuthL, sUcL, sEncL, sDecL, sChkL, sTmp0, sTmp1, sTmp2, sTmp3, sTmp4,
    sDirPtr, sDirCtr, sDirNxt, sEntHdr, sEntTl, sEntCnt, sEntRem, sCurPos,
    sLnkHdr, sLnkTl, sLnkIdx, sSide, sSndOpt, sRes] at *; omega))

theorem sliceChain_mono {mem1 mem2 : Nat → Nat} {lo1 hi1 lo2 hi2 ptr : Nat}
    {l : List SliceRef} (h : SliceChain mem1 lo1 hi1 ptr l)
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (hag : AgreeOn lo1 hi1 mem1 mem2) :
    SliceChain mem2 lo2 hi2 ptr l := by
  induction l generalizing ptr with
  | nil => exact h
  | cons s rest ih =>
    obtain ⟨h1, h2, hm0, hm1, hrest⟩ := h
    have hp0 : mem2 ptr = s.pos := (hag ptr h1 (by omega)).trans hm0
    have hp1 : mem2 (ptr + 1) = s.len := (hag (ptr + 1) (by omega) (by omega)).trans hm1
    have hp2 : mem2 (ptr + 2) = mem1 (ptr + 2) := hag (ptr + 2) (by omega) (by omega)
    exact ⟨by omega, by omega, hp0, hp1, hp2 ▸ ih hrest⟩

private theorem repSlicesLen_reverse (l : List SliceRef) :
    repSlicesLen l.reverse = repSlicesLen l := by
  unfold repSlicesLen
  rw [List.map_reverse, List.sum_reverse]

private theorem pow64_calc :
    1 <<< 63 = 2 ^ 63 ∧ (2 ^ 63 - 1) + 2 ^ 63 = 2 ^ 64 - 1 ∧
    2 ^ 63 + (2 ^ 63 - 1) = 2 ^ 64 - 1 := by
  decide

theorem lift_ex_t {o l t t' : Nat} {Pre Pre' Post : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Q c c' → Post c')
    (ht : t ≤ t' := by omega) :
    ∃ g', DetB (spec := spec) w M p o l Pre' g' (fun _ c' => Post c') t' :=
  ⟨g, h.mono' hPre (fun c _ hc hq => hPost c (g c) hc hq) ht⟩

@[simp] theorem lebLenCode_length (o : Nat) : (lebLenCode o).length = 10 := rfl

theorem fits_rev_of_emit {hp_rev z : Nat}
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) (hz : z ≤ hp_rev + 2) : Fits w z :=
  fits_mono hfh (Nat.le_trans hz (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem mask64XA_det (o : Nat) (hb : BlockAt p o mask64XACode)
    (fp hp hpDyn q0 hp_cur val : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.regs xA = val)
      (execs mask64XACode)
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = val % 2 ^ 64 ∧
        ∀ r : Fin numRegs, r ≠ xA → r ≠ u3 → r ≠ u4 → r ≠ u5 → c'.data.regs r = c.data.regs r) 6 := by
  have hm64 : (1 <<< 63 + (1 <<< 63 - 1) : Nat) = 2 ^ 64 - 1 := by decide
  det_blk hb [mask64XACode, hm64, and_two_pow_sub_one] unfolding [OutInv]

private theorem addMod64_det (o : Nat) (hb : BlockAt p o (addMod64Code o))
    (fp hp hpDyn q0 hp_cur a b : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w)
    (ha : a < 2 ^ 64) (hb_lt : b < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 12
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = a ∧ c.data.regs xS = b) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs xA = (a + b) % 2 ^ 64) 12 := by
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 6) hb
  have hm64 : (1 <<< 63 + (1 <<< 63 - 1) : Nat) = 2 ^ 64 - 1 := by decide
  have dPre : ∃ g, DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = a ∧ c.data.regs xS = b) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = a ∧ c1.data.regs xS = b ∧ c1.data.regs u2 = (2 ^ 64 - 1) - a) 6 := by
    det_blk hbPre [hm64] unfolding [OutInv]
  by_cases hlt : (2 ^ 64 - 1) - a < b
  · have hmod_eq : b - ((2 ^ 64 - 1) - a) - 1 = (a + b) % 2 ^ 64 := by
      have hsub : (a + b) % 2 ^ 64 = (a + b - 2 ^ 64) % 2 ^ 64 := by
        conv_lhs => rw [show a + b = (a + b - 2 ^ 64) + 2 ^ 64 by omega]
        exact Nat.add_mod_right _ _
      rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
    have hbT := ite_then_blk (o' := o + 9) hbIte
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 9) 3
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
          c.data.regs xS = b ∧ c.data.regs u2 = (2 ^ 64 - 1) - a) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
          c'.data.regs xA = (a + b) % 2 ^ 64) 3 := by
      det_blk hbT [hmod_eq] unfolding [OutInv]
    exact seq_ex dPre (iteTrue hbIte hThen
      (fun c _ ⟨_, _, _, hxS, hu2⟩ => by simp only [condHolds, hxS, hu2, decide_eq_true_eq]; omega)
      (fun _ _ ⟨hI, hm, _, hxS, hu2⟩ => ⟨hI, hm, hxS, hu2⟩))
  · have hmod_eq : (a + b) % 2 ^ 64 = a + b := Nat.mod_eq_of_lt (by omega)
    have hbE := ite_else_blk (o' := o + 7) hbIte
    have hElse : ∃ g, DetB (spec := spec) w M p (o + 7) 1
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
          c.data.regs xA = a ∧ c.data.regs xS = b) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
          c'.data.regs xA = (a + b) % 2 ^ 64) 1 := by
      det_blk hbE [hmod_eq] unfolding [OutInv]
    exact seq_ex dPre (iteFalse hbIte
      (fun c pc' ⟨hI, hm, hx⟩ => ⟨outInv_goto c pc' hI, hm, hx⟩) hElse
      (fun c _ ⟨_, _, _, hxS, hu2⟩ => by simp only [condHolds, hxS, hu2, decide_eq_false_iff_not]; omega)
      (fun _ _ ⟨hI, hm, hxA, hxS, _⟩ => ⟨hI, hm, hxA, hxS⟩))

private theorem lebLen_div_pow_pos {n j : Nat} (hj : j < lebLen n - 1) :
    1 ≤ (n / 128) / 128 ^ j := by
  by_contra h0
  have h0' : (n / 128) / 128 ^ j = 0 := Nat.eq_zero_of_not_pos h0
  have hz : n / (128 * 128 ^ j) = 0 := by rw [← Nat.div_div_eq_div_mul, h0']
  have hlt : n < 128 ^ (j + 1) := by
    have hd := Nat.div_add_mod n (128 * 128 ^ j)
    have hm := Nat.mod_lt n (show 0 < 128 * 128 ^ j by positivity)
    rw [hz, Nat.mul_zero, Nat.zero_add] at hd
    rw [Nat.pow_succ']; omega
  have hle_pow : ∀ k m, 0 < k → m < 128 ^ k → lebLen m ≤ k := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro m _ hm
      by_cases hm128 : m < 128
      · unfold lebLen; rw [leb_lt128 hm128]; simp
      · rw [lebLen_step (by omega)]
        rcases k with _ | k'
        · simp at hm; omega
        · have hdiv : m / 128 < 128 ^ (k' + 1) := by
            rw [Nat.pow_succ'] at hm
            exact Nat.div_lt_of_lt_mul (by omega)
          have := ih (m / 128) (by omega) hdiv
          omega
  have := hle_pow (j + 1) n (by omega) hlt
  omega

private theorem lebLen_div_pow_end (n : Nat) :
    (n / 128) / 128 ^ (lebLen n - 1) = 0 := by
  have hstep : ∀ m, m / 128 ^ (lebLen m - 1) < 128 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm128 : m < 128
      · have : lebLen m = 1 := by unfold lebLen; rw [leb_lt128 hm128]; rfl
        rw [this]; simp [hm128]
      · rw [lebLen_step (by omega)]
        have hp' : 1 ≤ lebLen (m / 128) := lebLen_pos _
        rw [show lebLen (m / 128) + 1 - 1 = (lebLen (m / 128) - 1) + 1 by omega,
          Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact ih (m / 128) (Nat.div_lt_self (by omega) (by decide))
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt (hstep n)

private theorem revSlow_det (oS : Nat) (hb : BlockAt p oS (revSlowCode oS))
    (fp hp hpDyn q0 hp_cur acc0 L next_ptr fwd_ptr : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hfP : Fits w (acc0 + bytesUncondLen L)) :
    ∃ g, DetB (spec := spec) w M p oS 11
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
        c.data.regs u2 = L ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧
        c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧
        c.data.regs xA = next_ptr ∧ c.data.regs xD = fwd_ptr ∧
        c.data.regs xP = acc0 + L + 2) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u4 = 0 ∧ c'.data.regs u5 = 1 ∧
        c'.data.regs xW = 2 ∧ c'.data.regs xMask = 3 ∧ c'.data.regs xB = 128 ∧
        c'.data.regs xA = next_ptr ∧ c'.data.regs xD = fwd_ptr ∧
        c'.data.regs xP = acc0 + bytesUncondLen L) 44 := by
  set n := L % 2 ^ 64; set K := lebLen n - 1
  have hn_lt : n < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hleb_eq : lebLen n = lebLen64 L := by unfold lebLen64; rw [leb_length_eq_lebLen]
  have hK_le : K ≤ 9 := by have := leb_len_mod64 L; rw [leb_length_eq_lebLen] at this; dsimp only [K, n]; omega
  have hpos_leb : 1 ≤ lebLen n := lebLen_pos n
  have hbu_eq : acc0 + L + 2 + K = acc0 + bytesUncondLen L := by unfold bytesUncondLen; rw [← hleb_eq]; dsimp only [K]; omega
  obtain ⟨hbPre, hbLoop⟩ := blk_split (oB := oS + 7) hb
  let cPre : List (RAMInstr numRegs) := [.const u1 63, .bin .shiftLeft u3 u5 u1, .bin .sub u1 u3 u5, .bin .add u1 u3 u1,
    .bin .and xS u2 u1, .const xE 7, .bin .shiftRight xS xS xE]
  let cStep : List (RAMInstr numRegs) := [.bin .add xP xP u5, .bin .shiftRight xS xS xE]
  obtain ⟨hbr, hbInBody, hjmp⟩ := loopParts 2 (show BlockAt p (oS + 7) (.branch (.eq xS u4) ((oS + 7) + 2 + 2) :: (cStep ++ [.jump (oS + 7)])) from hbLoop) rfl
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    k ≤ K ∧ OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
    c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧ c.data.regs xE = 7 ∧
    c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧
    c.data.regs xA = next_ptr ∧ c.data.regs xD = fwd_ptr ∧
    c.data.regs xS = (n / 128) / 128 ^ (K - k) ∧ c.data.regs xP = acc0 + L + 2 + (K - k)
  have dPre : ∃ g, DetB (spec := spec) w M p oS 7
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
        c.data.regs u2 = L ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧
        c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧
        c.data.regs xA = next_ptr ∧ c.data.regs xD = fwd_ptr ∧ c.data.regs xP = acc0 + L + 2) g
      (fun _ c1 => Inv K c1) 7 :=
    v1LenStr (code := cPre) hbPre
      (fun _ ⟨_, _, hu2, _, hu5, _⟩ => by
        det_simp [cPre, hu2, hu5]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
          lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)), fits_64 hw (by decide),
          lt_of_le_of_lt (Nat.shiftRight_le _ _) (lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)))⟩)
      (fun c ⟨hI, hm, hu2, hu4, hu5, hW, hM, hB, hA, hD, hxP⟩ => by
        have hav := execs_avoidRegs [u4, u5, xW, xMask, xB, xA, xD, xP] cPre c (by rfl)
        have hn_and : (L &&& (1 <<< 63 + (1 <<< 63 - 1))) = n := by
          rw [show (1 <<< 63 + (1 <<< 63 - 1) : Nat) = 2 ^ 64 - 1 by decide, and_two_pow_sub_one]
        exact ⟨le_rfl, outInv_regOnly hI (by rfl), hm,
          (hav u4 (by decide)).trans hu4, (hav u5 (by decide)).trans hu5, by det_simp [cPre],
          (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM,
          (hav xB (by decide)).trans hB, (hav xA (by decide)).trans hA, (hav xD (by decide)).trans hD,
          by det_simp [Nat.sub_self, Nat.pow_zero, Nat.div_one, cPre, hu2, hu5, hn_and, Nat.shiftRight_eq_div_pow],
          by simp only [Nat.sub_self, Nat.add_zero]; exact (hav xP (by decide)).trans hxP⟩) rfl
  have hBody : ∀ k, DetB (spec := spec) w M p ((oS + 7) + 1) 2 (Inv (k + 1)) (execs cStep) (fun _ c' => Inv k c') 2 := by
    intro k
    by_cases hk : k + 1 ≤ K
    swap
    · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) ((oS + 7) + 1) 2 2 _ (fun _ _ => False)).mono'
        (fun _ h => hk h.1) (fun _ _ _ h => h.elim) le_rfl
    have hj_succ : K - k = (K - (k + 1)) + 1 := by omega
    refine (det_straight_len cStep ((oS + 7) + 1) 2 hbInBody rfl).mono'
      (fun _ ⟨_, _, _, _, hu5, hxE, _, _, _, _, _, hxS, hxP⟩ => by
        det_simp [cStep, hu5, hxE, hxS, hxP]
        exact ⟨fits_mono hfP (by rw [← hbu_eq]; omega),
          fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt)))⟩)
      (fun c _ ⟨_, hI, hm, hu4, hu5, hxE, hW, hM, hB, hA, hD, hxS, hxP⟩ _ => by
        have hav := execs_avoidRegs [u4, u5, xE, xW, xMask, xB, xA, xD] cStep c (by rfl)
        exact ⟨by omega, outInv_regOnly hI (by rfl), hm,
          (hav u4 (by decide)).trans hu4, (hav u5 (by decide)).trans hu5, (hav xE (by decide)).trans hxE,
          (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM, (hav xB (by decide)).trans hB,
          (hav xA (by decide)).trans hA, (hav xD (by decide)).trans hD,
          by det_simp [cStep, hxE, hxS]; rw [Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 by decide, hj_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul],
          by det_simp [cStep, hu5, hxP, hj_succ]; omega⟩) le_rfl
  have dLoop : ∃ g, DetB (spec := spec) w M p (oS + 7) 4 (Inv K) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u4 = 0 ∧ c'.data.regs u5 = 1 ∧ c'.data.regs xW = 2 ∧
        c'.data.regs xMask = 3 ∧ c'.data.regs xB = 128 ∧ c'.data.regs xA = next_ptr ∧
        c'.data.regs xD = fwd_ptr ∧ c'.data.regs xP = acc0 + bytesUncondLen L) 37 :=
    ⟨_, (det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xS u4) Inv hbr hjmp
      (fun _ _ _ h => h)
      (fun c _ hI => by
        have hzero : n / 128 / 128 ^ K = 0 := lebLen_div_pow_end n
        have hxS : c.data.regs xS = 0 := by simpa only [Nat.sub_zero, hzero] using hI.2.2.2.2.2.2.2.2.2.2.2.1
        simp [condHolds, hxS, hI.2.2.2.1])
      (fun k _ _ hI => by
        have hpos := lebLen_div_pow_pos (n := n) (j := K - (k + 1)) (by dsimp only [K]; omega)
        simp only [condHolds, hI.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.1, decide_eq_false_iff_not]; omega)
      hBody K).mono' (fun _ h => h)
      (fun _ _ _ ⟨_, hI, hm, hu4, hu5, _, hW, hM, hB, hA, hD, _, hxP⟩ =>
        ⟨hI, hm, hu4, hu5, hW, hM, hB, hA, hD, by simpa only [Nat.sub_zero, hbu_eq] using hxP⟩) (by omega)⟩
  exact seq_ex (t := 44) dPre dLoop


/-! #### General `while`-loop & branch-skip combinators -/

private theorem br_skip_true_ex {o lb : Nat} (cnd : RAMCond numRegs)
    {Pre Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 1)))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPost : ∀ c, Pre c → Post (goto c (o + lb + 1))) :
    ∃ g, DetB (spec := spec) w M p o (lb + 1) Pre g (fun _ c' => Post c') 1 := by
  have h0 := (Computational.Proofs.WordRAM.RamLib.Instr.spec_branch (spec := spec)
    (w := w) (M := M) (o := o) cnd (o + lb + 1) hbr (by omega)).mono
    (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  have h1 := Computational.Proofs.WordRAM.RamLib.Spec.CodeSpec.widen
    (lo := o) (hi := o + (lb + 1)) ⟨le_rfl, by omega⟩ h0
    (fun c c' ⟨hc, hp0⟩ h => by
      rw [h, hcnd c hc hp0]
      simp only [ite_true, Computational.Proofs.WordRAM.RamLib.Instr.goto_pc,
        Computational.Proofs.WordRAM.RamLib.Run.InR]; omega)
  refine ⟨fun c => goto c (o + lb + 1), Computational.Proofs.WordRAM.Compile.MacroExtDet.det_of
    ((h1.mono (fun _ h => h) ?_ le_rfl).congr_f ?_)⟩
  · rintro c c' ⟨hc, hp0⟩ rfl
    rw [hcnd c hc hp0]
    exact ⟨by simp [Nat.add_assoc], hPost c hp0⟩
  · rintro c ⟨hc, hp0⟩
    simp [hcnd c hc hp0]

private theorem br_skip_false_ex {o lb tB : Nat} (cnd : RAMCond numRegs)
    {Pre Mid Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 1)))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hMid : ∀ c, Pre c → Mid (goto c (o + 1)))
    (hB : ∃ gB, DetB (spec := spec) w M p (o + 1) lb Mid gB (fun _ c' => Post c') tB) :
    ∃ g, DetB (spec := spec) w M p o (lb + 1) Pre g (fun _ c' => Post c') (1 + tB) := by
  obtain ⟨gB, hgB⟩ := hB
  have hBS : Computational.Proofs.WordRAM.RamLib.Spec.CodeSpec (spec := spec) w M p
      (o + 1) (o + (lb + 1)) (fun c => c.pc = o + 1 ∧ Mid c)
      (fun _ c' => c'.pc = o + (lb + 1) ∧ Post c') tB (fun c => pure (some (gB c))) := by
    rw [show o + (lb + 1) = (o + 1) + lb by omega]
    exact hgB.mono (fun _ h => h) (fun _ _ _ h => And.intro h.1 h.2.2) le_rfl
  have hBW := Computational.Proofs.WordRAM.RamLib.Spec.CodeSpec.widen
    (lo := o) (hi := o + (lb + 1)) ⟨by omega, le_rfl⟩ hBS
    (fun _ _ _ ⟨hpc, _⟩ => by
      simp only [Computational.Proofs.WordRAM.RamLib.Run.InR]; omega)
  have hA := (Computational.Proofs.WordRAM.RamLib.Instr.spec_branch (spec := spec)
    (w := w) (M := M) (o := o) cnd (o + lb + 1) hbr (by omega)).mono
    (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  have hSeq := ((Computational.Proofs.WordRAM.RamLib.Spec.CodeSpec.seq'
    (lo := o) (hi := o + (lb + 1)) ⟨le_rfl, by omega⟩
    hA hBW
    (fun c c' ⟨hc, hp0⟩ h => by
      rw [h, hcnd c hc hp0]
      exact ⟨by simp, hMid c hp0⟩)).congr_f
    (f' := fun c => pure (some (gB (goto c (o + 1)))))
    (fun c ⟨hc, hp0⟩ => by
      simp [hcnd c hc hp0, Computational.Proofs.WordRAM.RamLib.Run.obind_pure_some])).mono
    (Post' := fun _ c' => c'.pc = o + (lb + 1) ∧ Post c') (t' := 1 + tB)
    (fun _ h => h) (fun _ _ _ ⟨_, _, hc', hp⟩ => ⟨hc', hp⟩) le_rfl
  exact ⟨fun c => gB (goto c (o + 1)),
    Computational.Proofs.WordRAM.Compile.MacroExtDet.det_of hSeq⟩

theorem det_while_ex {α : Type} {oL lb : Nat} (cnd : RAMCond numRegs)
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hdone : ∀ a, meas a = 0 → 1 ≤ cost a ∧ ∀ c, c.pc = oL → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = oL → St a c → condHolds c cnd = false) ∧
      ∃ a' tB gB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        DetB (spec := spec) w M p (oL + 1) lb (St a) gB (fun _ c' => St a' c') tB)
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      ∃ g, DetB (spec := spec) w M p oL (lb + 2) (St a0) g (fun _ c' => St a_end c') (cost a0) :=
  detWhileEx cnd St meas cost hbr hjmp hgoto hdone hstep a0

/-! #### Stage 1a: `revAndSumLoop_det` and `revAll3_det` -/

private structure RevSt where
  ptr      : Nat
  revLeft  : List SliceRef
  fwdDone  : List SliceRef
  fwdPtr   : Nat
  sumAcc   : Nat

private theorem bytesUncondLen_of_lt128 {L : Nat} (hL : L < 128) :
    bytesUncondLen L = L + 2 := by
  unfold bytesUncondLen lebLen64
  rw [Nat.mod_eq_of_lt (lt_trans hL (by decide : 128 < 2 ^ 64)), leb_of_lt128 hL]
  simp; omega

private theorem revAndSumLoop_det (oL : Nat) (hb : BlockAt p oL (revAndSumLoop oL))
    (bs : Bytes) (rev0 : List SliceRef)
    (fp hp hpDyn q0 hp_start ptr0 : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w)
    (_hhd : hp + 256 ≤ hpDyn) (_hstart : hpDyn + 5 ≤ hp_start)
    (hvalid : ∀ s ∈ rev0, s.Valid bs.length)
    (hsum_le : (rev0.map SliceRef.len).sum ≤ bs.length)
    (hlen_le : rev0.length ≤ bs.length)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_start + 3 * rev0.length)) :
    let hp_end := hp_start + 3 * rev0.length
    ∃ g, DetB (spec := spec) w M p oL 28
      (fun c => OutInv fp hp hpDyn q0 m_in hp_start c ∧ c.data.mem = m_pre ∧
        SliceChain m_in (hp + 256) hpDyn ptr0 rev0 ∧
        c.data.regs xA = ptr0 ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧
        c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧
        c.data.regs xD = 0 ∧ c.data.regs xP = 0) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_end c' ∧
        (∀ z, z < hp_start → c'.data.mem z = m_pre z) ∧
        SliceChain c'.data.mem hp_start hp_end (c'.data.regs xD) rev0.reverse ∧
        c'.data.regs xP = repSlicesLen rev0.reverse)
      (17 * rev0.length + (rev0.map SliceRef.len).sum + 1) := by
  intro hp_end
  have hf5 : Fits w (5 * bs.length + 88) := five_n_plus_88_fits hw hfBs
  have hrep0_le : repSlicesLen rev0 ≤ 4 * bs.length := by have := repSlicesLen_le rev0; omega
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 26 (by simpa [revAndSumLoop, show oL + 28 = oL + 26 + 2 by omega] using hb)
  let nodePre : List (RAMInstr numRegs) :=
    [.load u1 xA, .bin .add u3 xA u5, .load u2 u3, .bin .add u3 xA xW, .load xA u3,
     .store regHp u1, .bin .add u3 regHp u5, .store u3 u2, .bin .add u3 regHp xW, .store u3 xD,
     .copy xD regHp, .bin .add regHp regHp xMask, .bin .add xP xP u2, .bin .add xP xP xW]
  obtain ⟨hbNPre, hbNTail⟩ := blk_split (oB := oL + 15) (a := nodePre)
    (b := .branch (.lt u2 xB) (oL + 27) :: revSlowCode (oL + 16))
    (by have hEq : revNodeBody (oL + 1) = nodePre ++ (.branch (.lt u2 xB) (oL + 27) :: revSlowCode (oL + 16)) := by
          simp only [revNodeBody, nodePre, show oL + 1 + 26 = oL + 27 by omega, show oL + 1 + 15 = oL + 16 by omega]; rfl
        exact hEq ▸ hbBody)
    (ho := by simp [nodePre])
  have hbrFast : p[oL + 15]? = some (.branch (.lt u2 xB) ((oL + 15) + 11 + 1)) := by
    simpa [show (oL + 15) + 11 + 1 = oL + 27 by omega] using (hbNTail.left (b₁ := [_]) (b₂ := revSlowCode (oL + 16))).singleton
  have hbSlow : BlockAt p (oL + 16) (revSlowCode (oL + 16)) := hbNTail.right (b₁ := [_]) (b₂ := revSlowCode (oL + 16))
  let St : RevSt → RAMCfg numRegs → Prop := fun a c =>
    let hp_a := hp_start + 3 * a.fwdDone.length
    a.revLeft.reverse ++ a.fwdDone = rev0.reverse ∧ a.fwdDone.length + a.revLeft.length = rev0.length ∧
    a.sumAcc + repSlicesLen a.revLeft = repSlicesLen rev0 ∧ (∀ s ∈ a.revLeft, s.Valid bs.length) ∧
    SliceChain m_in (hp + 256) hpDyn a.ptr a.revLeft ∧ OutInv fp hp hpDyn q0 m_in hp_a c ∧
    (∀ z, z < hp_start → c.data.mem z = m_pre z) ∧ SliceChain c.data.mem hp_start hp_a a.fwdPtr a.fwdDone ∧
    c.data.regs xA = a.ptr ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧ c.data.regs xW = 2 ∧
    c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧ c.data.regs xD = a.fwdPtr ∧ c.data.regs xP = a.sumAcc
  let cost : RevSt → Nat := fun a => 17 * a.revLeft.length + (a.revLeft.map SliceRef.len).sum + 1
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := oL) (lb := 26)
    (.eq xA u4) St (fun a => a.revLeft.length) cost hbr hjmp (fun _ _ _ h => h)
    (fun a hm0 => ⟨by dsimp only [cost]; omega, fun c _ ⟨_, _, _, _, hSC, _, _, _, hxA, hu4, _⟩ => by
      rw [List.eq_nil_of_length_eq_zero hm0] at hSC; have hp0 : a.ptr = 0 := hSC; simp [condHolds, hxA, hu4, hp0]⟩)
    (fun a hpos => ?_) ⟨ptr0, rev0, [], 0, 0⟩
  · obtain ⟨a_end, hend0, gL, hgL⟩ := hWh
    exact lift_ex hgL
      (fun _ ⟨hI, hm, hSC, hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩ =>
        ⟨by simp, by simp, by simp, hvalid, hSC, hI, fun z _ => congrFun hm z, rfl, hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩)
      (fun _ _ _ ⟨hrev, hlen, hsum, _, _, hI, hlow, hSCF, _, _, _, _, _, _, hxD, hxP⟩ => by
        rw [List.eq_nil_of_length_eq_zero hend0] at hrev hlen hsum
        simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero, repSlicesLen, List.map_nil, List.sum_nil] at hrev hlen hsum
        rw [hlen] at hI; rw [hrev, List.length_reverse] at hSCF
        exact ⟨hI, hlow, hxD ▸ hSCF, hxP.trans (hsum.trans (repSlicesLen_reverse rev0).symm)⟩)
  · cases hrl : a.revLeft with
    | nil => simp [hrl] at hpos
    | cons s rest =>
      refine ⟨fun c _ ⟨_, _, _, _, hSC, _, _, _, hxA, hu4, _⟩ => by
        rw [hrl] at hSC; have := hSC.1; simp only [condHolds, hxA, hu4, decide_eq_false_iff_not]; omega, ?_⟩
      let next_ptr := m_in (a.ptr + 2)
      let a' : RevSt := ⟨next_ptr, rest, s :: a.fwdDone, hp_start + 3 * a.fwdDone.length, a.sumAcc + bytesUncondLen s.len⟩
      refine ⟨a', 15 + s.len, ?_⟩
      suffices hEx : ∃ gB, DetB (spec := spec) w M p (oL + 1) 26 (St a) gB (fun _ c' => St a' c') (15 + s.len) by
        obtain ⟨gB, hgB⟩ := hEx
        exact ⟨gB, by simp [a'], by simp only [cost, a', hrl, List.length_cons, List.map_cons, List.sum_cons]; omega, hgB⟩
      by_cases hA_ok : a.revLeft.reverse ++ a.fwdDone = rev0.reverse ∧ a.fwdDone.length + a.revLeft.length = rev0.length ∧
          a.sumAcc + repSlicesLen a.revLeft = repSlicesLen rev0 ∧ (∀ s' ∈ a.revLeft, s'.Valid bs.length) ∧
          SliceChain m_in (hp + 256) hpDyn a.ptr a.revLeft
      swap
      · exact detVacEx fun _ ⟨h1, h2, h3, h4, h5, _⟩ => hA_ok ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hrev_a, hlen_a, hsum_a, hval_a, hSC_a⟩ := hA_ok
      rw [hrl] at hSC_a; obtain ⟨hptr_lo, hptr_hi, hm_pos, hm_len, hSC_rest⟩ := hSC_a
      have hs_le : s.pos + s.len ≤ bs.length := hval_a s (by simp [hrl])
      have hsum_step : a.sumAcc + bytesUncondLen s.len + repSlicesLen rest = repSlicesLen rev0 := by
        rw [hrl] at hsum_a; simpa only [repSlicesLen, List.map_cons, List.sum_cons, Nat.add_assoc] using hsum_a
      let hp_cur := hp_start + 3 * a.fwdDone.length
      have hfit_cur3 : Fits w (hp_cur + 3) := fits_mono hfh (by dsimp only [hp_cur, hp_end]; rw [hrl] at hlen_a; simp at hlen_a; omega)
      have hfP_next : Fits w (a.sumAcc + bytesUncondLen s.len) := fits_mono hf5 (by omega)
      let MidPre : RAMCfg numRegs → Prop := fun c1 =>
        OutInv fp hp hpDyn q0 m_in (hp_cur + 3) c1 ∧ (∀ z, z < hp_start → c1.data.mem z = m_pre z) ∧
        SliceChain c1.data.mem hp_start (hp_cur + 3) hp_cur (s :: a.fwdDone) ∧ c1.data.regs u2 = s.len ∧
        c1.data.regs u4 = 0 ∧ c1.data.regs u5 = 1 ∧ c1.data.regs xW = 2 ∧ c1.data.regs xMask = 3 ∧
        c1.data.regs xB = 128 ∧ c1.data.regs xA = next_ptr ∧ c1.data.regs xD = hp_cur ∧ c1.data.regs xP = a.sumAcc + s.len + 2
      have dNPre : ∃ g, DetB (spec := spec) w M p (oL + 1) 14 (St a) g (fun _ c1 => MidPre c1) 14 :=
        v1LenStr hbNPre
          (fun c ⟨_, _, _, _, _, ⟨_, _, hhp_c, _, _, _, _, _, _, _, hch⟩, _, _, hxA, _, hu5, hW, hM, _, _, hxP⟩ => by
            have hm1 : c.data.mem (a.ptr + 1) = s.len := (hch (a.ptr + 1) (by omega) (by omega)).trans hm_len
            have hbu_ge : s.len + 2 ≤ bytesUncondLen s.len := by unfold bytesUncondLen lebLen64; have := leb_pos (s.len % 2 ^ 64); omega
            det_simp [nodePre, hhp_c, hxA, hu5, hW, hM, hxP, hm1]
            exact ⟨fits_mono hfit_cur3 (by dsimp only [hp_cur]; omega), fits_mono hfit_cur3 (by dsimp only [hp_cur]; omega),
              fits_mono hfit_cur3 (by omega), fits_mono hfit_cur3 (by omega), hfit_cur3,
              fits_mono hfP_next (by omega), fits_mono hfP_next (by omega)⟩)
          (fun c ⟨_, _, _, _, _, hI, hlow_p, hSCF, hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩ => by
            have hch := hI.2.2.2.2.2.2.2.2.2.2
            have hm0_p : c.data.mem a.ptr = s.pos := (hch a.ptr hptr_lo (by omega)).trans hm_pos
            have hm1_p : c.data.mem (a.ptr + 1) = s.len := (hch (a.ptr + 1) (by omega) (by omega)).trans hm_len
            have hm2_p : c.data.mem (a.ptr + 2) = next_ptr := hch (a.ptr + 2) (by omega) (by omega)
            have hmem1 : (execs nodePre c).data.mem =
                Function.update (Function.update (Function.update c.data.mem hp_cur s.pos) (hp_cur + 1) s.len) (hp_cur + 2) a.fwdPtr := by
              det_simp [hp_cur, nodePre, hI.2.2.1, hxA, hu5, hW, hxD, hm0_p, hm1_p]
            have hkeep1 : ∀ z, z < hp_cur → (execs nodePre c).data.mem z = c.data.mem z := fun z hz => by
              rw [hmem1]; simp (discharger := omega) only [Function.update_of_ne]
            have hav := execs_avoidRegs [regFp, xF, u4, u5, xW, xMask, xB] nodePre c (by rfl)
            exact ⟨outInv_of_keep hI (by rw [execs_queries, hI.1]) ((hav regFp (by decide)).trans hI.2.1)
                (by det_simp [hp_cur, nodePre, hI.2.2.1, hM]) ((hav xF (by decide)).trans hI.2.2.2.1) (by omega) hkeep1,
              fun z hz => (hkeep1 z (by dsimp only [hp_cur]; omega)).trans (hlow_p z hz),
              ⟨by dsimp only [hp_cur]; omega, le_rfl,
               by rw [hmem1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
               by rw [hmem1]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
               by have hm_fp : (execs nodePre c).data.mem (hp_cur + 2) = a.fwdPtr := by rw [hmem1]; exact Function.update_self ..
                  rw [hm_fp]; exact sliceChain_mono hSCF le_rfl (by omega) (fun z _ hz2 => hkeep1 z hz2)⟩,
              by det_simp [nodePre, hxA, hu5, hm1_p], (hav u4 (by decide)).trans hu4, (hav u5 (by decide)).trans hu5,
              (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM, (hav xB (by decide)).trans hB,
              by det_simp [nodePre, hxA, hW, hm2_p], by det_simp [hp_cur, nodePre, hI.2.2.1],
              by det_simp [nodePre, hxA, hu5, hW, hxP, hm1_p]⟩) (by simp [nodePre])
      have hrev_next : rest.reverse ++ (s :: a.fwdDone) = rev0.reverse := by
        rw [← hrev_a, hrl, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hlen_next : (s :: a.fwdDone).length + rest.length = rev0.length := by
        rw [hrl] at hlen_a; simp only [List.length_cons] at hlen_a ⊢; omega
      have hval_next : ∀ s' ∈ rest, s'.Valid bs.length := fun s' hs' => hval_a s' (by simp [hrl, hs'])
      by_cases hlt128 : s.len < 128
      · have hbu_fast : a.sumAcc + s.len + 2 = a.sumAcc + bytesUncondLen s.len := by rw [bytesUncondLen_of_lt128 hlt128]; omega
        exact seq_ex (t := 15 + s.len) dNPre (br_skip_true_ex (o := oL + 15) (lb := 11) (.lt u2 xB) hbrFast
          (fun _ _ ⟨_, _, _, hu2, _, _, _, _, hB, _⟩ => by simp [condHolds, hu2, hB, hlt128])
          (fun c ⟨hI, hlow, hSCF, _, hu4, hu5, hW, hM, hB, hxA, hxD, hxP⟩ =>
            ⟨hrev_next, hlen_next, hsum_step, hval_next, hSC_rest, outInv_goto c _ hI, hlow, hSCF,
             hxA, hu4, hu5, hW, hM, hB, hxD, hxP.trans hbu_fast⟩)) (ht := by omega)
      · have dSlowWrap : ∃ g, DetB (spec := spec) w M p (oL + 16) 11 MidPre g (fun _ c' => St a' c') 44 :=
          det_param_ex (fun c => c.data.mem) fun m1 =>
            lift_ex (revSlow_det (spec := spec) (M := M) (oL + 16) hbSlow fp hp hpDyn q0 (hp_cur + 3) a.sumAcc
                s.len next_ptr hp_cur m_in m1 hw hfP_next).choose_spec
              (fun _ ⟨⟨hI, _, _, hu2, hu4, hu5, hW, hM, hB, hxA, hxD, hxP⟩, hm⟩ => ⟨hI, hm, hu2, hu4, hu5, hW, hM, hB, hxA, hxD, hxP⟩)
              (fun _ _ ⟨⟨_, hlow, hSCF, _⟩, hm⟩ ⟨hI, hm', hu4, hu5, hW, hM, hB, hxA, hxD, hxP⟩ =>
                ⟨hrev_next, hlen_next, hsum_step, hval_next, hSC_rest, hI,
                 fun z hz => ((congrFun hm' z).trans (congrFun hm.symm z)).trans (hlow z hz),
                 sliceChain_mono hSCF le_rfl le_rfl (fun z _ _ => (congrFun hm' z).trans (congrFun hm.symm z)),
                 hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩)
        exact seq_ex (t := 15 + s.len) dNPre (br_skip_false_ex (.lt u2 xB) hbrFast
          (fun _ _ ⟨_, _, _, hu2, _, _, _, _, hB, _⟩ => by simp only [condHolds, hu2, hB, decide_eq_false_iff_not]; omega)
          (fun c ⟨hI, rest⟩ => ⟨outInv_goto c _ hI, rest⟩) dSlowWrap) (ht := by omega)

private theorem copySlotHiToScr_det (slot scr o : Nat)
    (hb : BlockAt p o (ldSlotHi slot u1 +++ stScr scr u1))
    (fp hp hpDyn q0 hp_cur v : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hs1 : 64 ≤ slot) (hs2 : slot < 128) (hscr : scr < sRes)
    (hsl : m_in (hp + slot) = v) (hfh : Fits w hp_cur) :
    DetB (spec := spec) w M p o 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre)
      (execs (ldSlotHi slot u1 +++ stScr scr u1))
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem = Function.update m_pre (hp + 128 + scr) v) 6 := by
  have ha : hp + 128 - (128 - slot) = hp + slot := by omega
  unfold sRes at hscr
  have d1 : DetB (spec := spec) w M p o 6 (OutInv fp hp hpDyn q0 m_in hp_cur)
      (execs (ldSlotHi slot u1 +++ stScr scr u1))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + scr) v) 6 := by
    det_blk hb [ldSlotHi, stScr, sRes, ha, hsl] unfolding [OutInv]
  exact d1.mono' (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hmem⟩ => ⟨hI, hm ▸ hmem⟩) le_rfl

private theorem rev3BodyPre_det (o : Nat)
    (hb : BlockAt p o (ldScr sCur u2 +++
      [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
       .const u4 0, .const u5 1, .const xW 2, .const xMask 3,
       .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0]))
    (fp hp hpDyn q0 idx hp_cur ptr_i : Nat) (m_in m0_i : Nat → Nat)
    (hw : 64 ≤ w) (hidx : idx < 3) (hfit_c : Fits w hp_cur) :
    DetB (spec := spec) w M p o 15
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧
        c.data.mem (hp + 128 + sCur) = idx ∧
        c.data.mem (hp + 128 + (13 + idx)) = ptr_i ∧ c.data.mem = m0_i)
      (execs (ldScr sCur u2 +++
        [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
         .const u4 0, .const u5 1, .const xW 2, .const xMask 3,
         .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0]))
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m0_i ∧
        c1.data.regs xA = ptr_i ∧ c1.data.regs u4 = 0 ∧ c1.data.regs u5 = 1 ∧
        c1.data.regs xW = 2 ∧ c1.data.regs xMask = 3 ∧ c1.data.regs xB = 128 ∧
        c1.data.regs xD = 0 ∧ c1.data.regs xP = 0) 15 :=
  (det_straight_len _ o 15 hb (by simp [ldScr])).mono'
    (fun _ ⟨hI, hsC, _, _⟩ => by
      have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
      have hsC' : _ = idx := hsC
      det_simp [ldScr, sCur, sTmp0, hxF, hsC']
      and_intros <;> fits_close)
    (fun _ _ ⟨hI, hsC, hptr, hm⟩ _ => by
      have hxF := hI.2.2.2.1; have hsC' : _ = idx := hsC
      refine ⟨outInv_of_scr_keep hI (by decide) (fun _ _ => rfl), hm, ?_⟩
      det_simp [ldScr, sCur, sTmp0, hxF, hsC', hptr]) le_rfl

private theorem rev3BodyPost_det (o : Nat)
    (hb : BlockAt p o (ldScr sCur u2 +++
      [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
       .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP,
       .const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 3]))
    (fp hp hpDyn q0 idx hp_next fwd_v sum_v : Nat) (m_in m2 : Nat → Nat)
    (hw : 64 ≤ w) (hidx : idx < 3) (hfit_n : Fits w hp_next) :
    ∃ g, DetB (spec := spec) w M p o 17
      (fun c2 => OutInv fp hp hpDyn q0 m_in hp_next c2 ∧
        c2.data.mem (hp + 128 + sCur) = idx ∧
        c2.data.regs xD = fwd_v ∧ c2.data.regs xP = sum_v ∧ c2.data.mem = m2) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧
        c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = 3 ∧
        c'.data.mem = Function.update (Function.update (Function.update m2
          (hp + 128 + (2 + idx)) fwd_v) (hp + 128 + (5 + idx)) sum_v) (hp + 128 + 1) (idx + 1)) 17 := by
  let pA : List (RAMInstr numRegs) := ldScr sCur u2 +++ [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
    .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP]
  let pB : List (RAMInstr numRegs) := [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 3]
  obtain ⟨hbA, hbB⟩ := blk_split (oB := o + 11) (a := pA) (b := pB)
    (by simpa only [pA, pB, List.append_assoc, List.cons_append, List.nil_append] using hb) (ho := by simp [pA, ldScr_length])
  let m2' := Function.update (Function.update m2 (hp + 128 + (2 + idx)) fwd_v) (hp + 128 + (5 + idx)) sum_v
  have dA : ∃ g, DetB (spec := spec) w M p o 11
      (fun c2 => OutInv fp hp hpDyn q0 m_in hp_next c2 ∧ c2.data.mem (hp + 128 + sCur) = idx ∧
        c2.data.regs xD = fwd_v ∧ c2.data.regs xP = sum_v ∧ c2.data.mem = m2) g
      (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp_next c3 ∧ c3.data.regs u2 = idx ∧ c3.data.mem = m2') 11 :=
    v1LenStr hbA
      (fun _ ⟨hI, hsC, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1; have hsC' : _ = idx := hsC
        det_simp [pA, ldScr, sCur, sPtsFwd, sPtsSum, hI.2.2.2.1, hsC']; and_intros <;> fits_close)
      (fun c2 ⟨hI, hsC, hxD, hxP, hm⟩ => by
        have hsC' : m2 (hp + 128 + 1) = idx := hm ▸ hsC
        have hmemA : (execs pA c2).data.mem = m2' := by det_simp [m2', pA, ldScr, sCur, sPtsFwd, sPtsSum, hI.2.2.2.1, hxD, hxP, hm, hsC']
        exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmemA]; dsimp only [m2']; simp (discharger := somega) only [Function.update_of_ne, hm]),
          by det_simp [pA, ldScr, sCur, hI.2.2.2.1, hm, hsC'], hmemA⟩) (by simp [pA, ldScr])
  have dB : ∃ g, DetB (spec := spec) w M p (o + 11) 6
      (fun c3 => OutInv fp hp hpDyn q0 m_in hp_next c3 ∧ c3.data.regs u2 = idx ∧ c3.data.mem = m2') g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_next c' ∧ c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = 3 ∧
        c'.data.mem = Function.update m2' (hp + 128 + 1) (idx + 1)) 6 :=
    v1LenStr hbB
      (fun _ ⟨hI, hu2, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [pB, stScr, sCur, hI.2.2.2.1, hu2]; and_intros <;> fits_close)
      (fun c3 ⟨hI, hu2, hm⟩ => by
        have hmemB : (execs pB c3).data.mem = Function.update m2' (hp + 128 + 1) (idx + 1) := by det_simp [pB, stScr, sCur, hI.2.2.2.1, hu2, hm]
        exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmemB, Function.update_of_ne (by somega), hm]),
          by det_simp [pB, stScr, hu2], by det_simp [pB, stScr], hmemB⟩) (by simp [pB, stScr])
  exact seq_ex dA dB

theorem revAll3_det (o : Nat) (hb : BlockAt p o (revAll3Code o))
    (bs : Bytes) (v1 : FlatV1) (encPtsRev encPolysRev decPtsRev : List SliceRef)
    (fp hp hpDyn q0 : Nat) (m_in : Nat → Nat)
    (hw : 64 ≤ w)
    (hhd : hp + 256 ≤ hpDyn)
    (hv1V : v1.Valid bs.length)
    (heqPts : encPtsRev.reverse = v1.encPts)
    (heqPol : encPolysRev.reverse = v1.encPolys)
    (heqDec : decPtsRev.reverse = v1.decPts)
    (hSCPts : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) encPtsRev)
    (hSCPol : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) encPolysRev)
    (hSCDec : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) decPtsRev)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length))) :
    let hp_rev := hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)
    ∃ g, DetB (spec := spec) w M p o 85
      (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_rev c' ∧
        SliceChain c'.data.mem (hpDyn + 5) hp_rev
          (c'.data.mem (hp + 128 + sPtsFwd)) v1.encPts ∧
        SliceChain c'.data.mem (hpDyn + 5) hp_rev
          (c'.data.mem (hp + 128 + sPolFwd)) v1.encPolys ∧
        SliceChain c'.data.mem (hpDyn + 5) hp_rev
          (c'.data.mem (hp + 128 + sDecFwd)) v1.decPts ∧
        c'.data.mem (hp + 128 + sPtsSum) = repSlicesLen v1.encPts ∧
        c'.data.mem (hp + 128 + sPolSum) = repSlicesLen v1.encPolys ∧
        c'.data.mem (hp + 128 + sDecSum) = repSlicesLen v1.decPts)
      (17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
        (v1.encPts.map SliceRef.len).sum +
        (v1.encPolys.map SliceRef.len).sum +
        (v1.decPts.map SliceRef.len).sum + 130) := by
  intro hp_rev
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hvPts, hvPol, _, _, _, _, hvDec, _, hcnt_all, hsum_all⟩ := hv1V
  have hlen0 : encPtsRev.length = v1.encPts.length := by rw [← heqPts, List.length_reverse]
  have hlen1 : encPolysRev.length = v1.encPolys.length := by rw [← heqPol, List.length_reverse]
  have hlen2 : decPtsRev.length = v1.decPts.length := by rw [← heqDec, List.length_reverse]
  have hsum0 : (encPtsRev.map SliceRef.len).sum = (v1.encPts.map SliceRef.len).sum := by
    rw [← heqPts, List.map_reverse, List.sum_reverse]
  have hsum1 : (encPolysRev.map SliceRef.len).sum = (v1.encPolys.map SliceRef.len).sum := by
    rw [← heqPol, List.map_reverse, List.sum_reverse]
  have hsum2 : (decPtsRev.map SliceRef.len).sum = (v1.decPts.map SliceRef.len).sum := by
    rw [← heqDec, List.map_reverse, List.sum_reverse]
  have hvPtsR : ∀ s ∈ encPtsRev, s.Valid bs.length := fun s hs => hvPts s (heqPts ▸ List.mem_reverse.mpr hs)
  have hvPolR : ∀ s ∈ encPolysRev, s.Valid bs.length := fun s hs => hvPol s (heqPol ▸ List.mem_reverse.mpr hs)
  have hvDecR : ∀ s ∈ decPtsRev, s.Valid bs.length := fun s hs => hvDec s (heqDec ▸ List.mem_reverse.mpr hs)
  let rTail : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3]
  have hbR : BlockAt p o ((ldSlotHi 97 u1 +++ stScr sTmp0 u1) +++ ((ldSlotHi 98 u1 +++ stScr sTmp1 u1) +++
      ((ldSlotHi 102 u1 +++ stScr sTmp2 u1) +++ (rTail +++ rev3Loop (o + 23))))) := by
    simpa only [revAll3Code, rTail, List.append_assoc] using hb
  obtain ⟨hbC0, rr1⟩ := blk_split (oB := o + 6) hbR (ho := by simp [ldSlotHi_length, stScr_length])
  obtain ⟨hbC1, rr2⟩ := blk_split (oB := o + 12) rr1 (ho := by simp [ldSlotHi_length, stScr_length])
  obtain ⟨hbC2, rr3⟩ := blk_split (oB := o + 18) rr2 (ho := by simp [ldSlotHi_length, stScr_length])
  obtain ⟨hbRT, hbLoop⟩ := blk_split (oB := o + 23) rr3 (ho := by simp [rTail, stScr_length])
  clear hb hbR rr1 rr2 rr3
  let hp_r0 := hpDyn + 5
  let hp_r1 := hp_r0 + 3 * v1.encPts.length
  let hp_r2 := hp_r1 + 3 * v1.encPolys.length
  have hhp_rev_eq : hp_rev = hp_r2 + 3 * v1.decPts.length := by dsimp only [hp_rev, hp_r2, hp_r1, hp_r0]; omega
  let BaseInv : Nat → RAMCfg numRegs → Prop := fun idx c =>
    c.data.regs u2 = idx ∧ c.data.regs u4 = 3 ∧
    c.data.mem (hp + 128 + sCur) = idx ∧
    c.data.mem (hp + 128 + sTmp0) = m_in (hp + 97) ∧
    c.data.mem (hp + 128 + sTmp1) = m_in (hp + 98) ∧
    c.data.mem (hp + 128 + sTmp2) = m_in (hp + 102)
  let hpAt : Nat → Nat | 0 => hp_r0 | 1 => hp_r1 | 2 => hp_r2 | _ => hp_rev
  let St3 : Nat → RAMCfg numRegs → Prop := fun idx c =>
    idx ≤ 3 ∧ BaseInv idx c ∧ OutInv fp hp hpDyn q0 m_in (hpAt idx) c ∧
    (1 ≤ idx → SliceChain c.data.mem hp_r0 (hpAt idx) (c.data.mem (hp + 128 + sPtsFwd)) v1.encPts ∧
      c.data.mem (hp + 128 + sPtsSum) = repSlicesLen v1.encPts) ∧
    (2 ≤ idx → SliceChain c.data.mem hp_r0 (hpAt idx) (c.data.mem (hp + 128 + sPolFwd)) v1.encPolys ∧
      c.data.mem (hp + 128 + sPolSum) = repSlicesLen v1.encPolys) ∧
    (3 ≤ idx → SliceChain c.data.mem hp_r0 (hpAt idx) (c.data.mem (hp + 128 + sDecFwd)) v1.decPts ∧
      c.data.mem (hp + 128 + sDecSum) = repSlicesLen v1.decPts)
  have sPre : ∃ g, DetB (spec := spec) w M p o 23 (OutInv fp hp hpDyn q0 m_in hp_r0) g (fun _ c1 => St3 0 c1) 23 := by
    refine det_param_ex (fun c => c.data.mem) fun m0 => ?_
    have hf0 : Fits w hp_r0 := fits_mono hfh (by dsimp only [hp_r0]; omega)
    let m1 := Function.update m0 (hp + 128 + sTmp0) (m_in (hp + 97))
    let m2 := Function.update m1 (hp + 128 + sTmp1) (m_in (hp + 98))
    let m3 := Function.update m2 (hp + 128 + sTmp2) (m_in (hp + 102))
    have d0 := copySlotHiToScr_det (spec := spec) (M := M) 97 sTmp0 o hbC0 fp hp hpDyn q0 hp_r0 (m_in (hp + 97)) m_in m0 hw (by decide) (by decide) (by decide) rfl hf0
    have d1 := copySlotHiToScr_det (spec := spec) (M := M) 98 sTmp1 (o + 6) hbC1 fp hp hpDyn q0 hp_r0 (m_in (hp + 98)) m_in m1 hw (by decide) (by decide) (by decide) rfl hf0
    have d2 := copySlotHiToScr_det (spec := spec) (M := M) 102 sTmp2 (o + 12) hbC2 fp hp hpDyn q0 hp_r0 (m_in (hp + 102)) m_in m2 hw (by decide) (by decide) (by decide) rfl hf0
    have dT : DetB (spec := spec) w M p (o + 18) 5 (fun c => OutInv fp hp hpDyn q0 m_in hp_r0 c ∧ c.data.mem = m3)
        (execs rTail) (fun _ c1 => St3 0 c1) 5 :=
      (det_straight_len rTail (o + 18) 5 hbRT (by simp [rTail, stScr])).mono'
        (fun _ ⟨hI, _⟩ => by
          have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
          det_simp [rTail, stScr, sCur, hxF]; and_intros <;> fits_close)
        (fun c _ ⟨hI, hm⟩ _ => by
          have hxF := hI.2.2.2.1
          have hmem : (execs rTail c).data.mem = Function.update m3 (hp + 128 + sCur) 0 := by
            det_simp [rTail, stScr, sCur, hxF, hm]
          exact ⟨by decide, ⟨by det_simp [rTail, stScr], by det_simp [rTail, stScr],
              by rw [hmem, Function.update_self],
              by rw [hmem]; dsimp only [m3, m2, m1]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
              by rw [hmem]; dsimp only [m3, m2]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
              by rw [hmem]; dsimp only [m3]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self]⟩,
            outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem, Function.update_of_ne (by somega), hm]),
            fun h => by omega, fun h => by omega, fun h => by omega⟩) le_rfl
    exact seq_ex ⟨_, d0⟩ (seq_ex ⟨_, d1⟩ (seq_ex ⟨_, d2⟩ ⟨_, dT⟩))
  obtain ⟨hbr3, hbB3, hjmp3⟩ := loopParts 60 (by simpa [rev3Loop, show o + 23 + 62 = o + 23 + 60 + 2 by omega] using hbLoop)
  let b3Pre : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
      .const u4 0, .const u5 1, .const xW 2, .const xMask 3,
      .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0]
  let b3Post : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
      .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP,
      .const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 3]
  have hbB3R : BlockAt p (o + 24) (b3Pre ++ (revAndSumLoop (o + 39) ++ b3Post)) := by
    have hEq : rev3Body (o + 24) = b3Pre ++ (revAndSumLoop (o + 39) ++ b3Post) := by
      simp only [rev3Body, b3Pre, b3Post, List.append_assoc, show o + 24 + 15 = o + 39 by omega]
    exact hEq ▸ hbB3
  obtain ⟨hb3Pr, r3⟩ := blk_split (oB := o + 39) hbB3R
    (ho := by simp only [b3Pre, List.length_append, List.length_cons, List.length_nil, ldScr_length])
  obtain ⟨hb3Lp, hb3Po⟩ := blk_split (oB := o + 67) r3
  clear hbLoop hbB3 hbB3R r3
  let revAt : Nat → List SliceRef | 0 => encPtsRev | 1 => encPolysRev | _ => decPtsRev
  let fwdAt : Nat → List SliceRef | 0 => v1.encPts | 1 => v1.encPolys | _ => v1.decPts
  let ptrAt : Nat → Nat | 0 => m_in (hp + 97) | 1 => m_in (hp + 98) | _ => m_in (hp + 102)
  let tAt : Nat → Nat := fun idx => 17 * (fwdAt idx).length + ((fwdAt idx).map SliceRef.len).sum + 33
  let cost3 : Nat → Nat | 0 => tAt 0 + tAt 1 + tAt 2 + 7 | 1 => tAt 1 + tAt 2 + 5 | 2 => tAt 2 + 3 | _ => 1
  have hStep : ∀ idx, idx < 3 → ∃ gB, DetB (spec := spec) w M p (o + 24) 60 (St3 idx) gB
      (fun _ c' => St3 (idx + 1) c') (tAt idx) := fun idx hidx =>
    detParamWit (fun c => c.data.mem) fun m0_i ⟨cw, ⟨_, ⟨_, _, hsC, hsT0, hsT1, hsT2⟩, _, hp0w, hp1w, _⟩, hmw⟩ => by
      subst hmw
      have hhp_le : hp_r0 ≤ hpAt idx := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [hpAt, hp_r2, hp_r1, hp_r0] <;> omega
      have hhp_step : hpAt (idx + 1) = hpAt idx + 3 * (fwdAt idx).length := by
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [hpAt, fwdAt, hp_r1, hp_r2, hhp_rev_eq]
      have hhp_le_rev : hpAt (idx + 1) ≤ hp_rev := by
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [hpAt, hp_r2, hp_r1, hp_r0, hhp_rev_eq] <;> omega
      have hfit_i : Fits w (hpAt idx) := fits_mono hfh (by dsimp only [hp_rev] at hhp_le_rev ⊢; omega)
      have hfit_n : Fits w (hpAt (idx + 1)) := fits_mono hfh (by dsimp only [hp_rev] at hhp_le_rev ⊢; omega)
      have hlen_i : (revAt idx).length = (fwdAt idx).length := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> assumption
      have hsum_i : ((revAt idx).map SliceRef.len).sum = ((fwdAt idx).map SliceRef.len).sum := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> assumption
      have heq_i : (revAt idx).reverse = fwdAt idx := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> assumption
      have hv_i : ∀ s ∈ revAt idx, s.Valid bs.length := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> assumption
      have hSC_i : SliceChain m_in (hp + 256) hpDyn (ptrAt idx) (revAt idx) := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> assumption
      have hptr_eq : cw.data.mem (hp + 128 + (13 + idx)) = ptrAt idx := by
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl
        · exact hsT0
        · exact hsT1
        · exact hsT2
      have hcnt_i : (revAt idx).length ≤ bs.length := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [revAt] <;> omega
      have hsum_le_i : ((revAt idx).map SliceRef.len).sum ≤ bs.length := by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [revAt] <;> omega
      have d1 := rev3BodyPre_det (spec := spec) (M := M) (o + 24) hb3Pr fp hp hpDyn q0 idx (hpAt idx) (ptrAt idx) m_in cw.data.mem hw hidx hfit_i
      have d2 : ∃ g, DetB (spec := spec) w M p (o + 39) 28
          (fun c => OutInv fp hp hpDyn q0 m_in (hpAt idx) c ∧ c.data.mem = cw.data.mem ∧
            SliceChain m_in (hp + 256) hpDyn (ptrAt idx) (revAt idx) ∧
            c.data.regs xA = ptrAt idx ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧
            c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧ c.data.regs xB = 128 ∧
            c.data.regs xD = 0 ∧ c.data.regs xP = 0) g
          (fun _ c2 => OutInv fp hp hpDyn q0 m_in (hpAt (idx + 1)) c2 ∧
            (∀ z, z < hpAt idx → c2.data.mem z = cw.data.mem z) ∧
            SliceChain c2.data.mem (hpAt idx) (hpAt (idx + 1)) (c2.data.regs xD) (fwdAt idx) ∧
            c2.data.regs xP = repSlicesLen (fwdAt idx))
          (17 * (fwdAt idx).length + ((fwdAt idx).map SliceRef.len).sum + 1) := by
        obtain ⟨gR, dR⟩ := revAndSumLoop_det (spec := spec) (M := M) (o + 39) hb3Lp bs (revAt idx)
          fp hp hpDyn q0 (hpAt idx) (ptrAt idx) m_in cw.data.mem hw hhd hhp_le hv_i hsum_le_i hcnt_i hfBs
          (by rw [hlen_i, ← hhp_step]; exact hfit_n)
        rw [hlen_i, hsum_i, heq_i, ← hhp_step] at dR
        exact ⟨gR, dR⟩
      have sPost : ∃ g, DetB (spec := spec) w M p (o + 67) 17
          (fun c2 => OutInv fp hp hpDyn q0 m_in (hpAt (idx + 1)) c2 ∧
            (∀ z, z < hpAt idx → c2.data.mem z = cw.data.mem z) ∧
            SliceChain c2.data.mem (hpAt idx) (hpAt (idx + 1)) (c2.data.regs xD) (fwdAt idx) ∧
            c2.data.regs xP = repSlicesLen (fwdAt idx)) g (fun _ c' => St3 (idx + 1) c') 17 :=
        det_param_ex (fun c2 => (c2.data.mem, c2.data.regs xD)) fun ⟨m2, fwd_v⟩ =>
          detMonoEx (rev3BodyPost_det (spec := spec) (M := M) (o + 67) hb3Po fp hp hpDyn q0 idx (hpAt (idx + 1)) fwd_v (repSlicesLen (fwdAt idx)) m_in m2 hw hidx hfit_n)
            (fun _ ⟨⟨hI, hlow, _, hxP⟩, hp_eq⟩ =>
              ⟨hI, (hlow _ (by unfold sCur; dsimp only [hp_r0] at hhp_le; omega)).trans hsC,
               (Prod.mk.inj hp_eq).2, hxP, (Prod.mk.inj hp_eq).1⟩)
            (fun _ c' ⟨⟨_, hlow, hSCn, _⟩, hp_eq⟩ ⟨hI, hu2, hu4, hmem'⟩ => by
              have hm2 := (Prod.mk.inj hp_eq).1; have hfd := (Prod.mk.inj hp_eq).2
              have hag_old : AgreeOn hp_r0 (hpAt idx) cw.data.mem c'.data.mem := fun z hz1 hz2 => by
                rw [hmem']; dsimp only [hp_r0] at hz1; simp (discharger := omega) only [Function.update_of_ne]
                rw [← hm2]; exact hlow z hz2
              have hag_new : AgreeOn (hpAt idx) (hpAt (idx + 1)) m2 c'.data.mem := fun z hz1 _ => by
                rw [hmem']; dsimp only [hp_r0] at hhp_le; simp (discharger := omega) only [Function.update_of_ne]
              have hSC_new : SliceChain c'.data.mem hp_r0 (hpAt (idx + 1)) fwd_v (fwdAt idx) :=
                sliceChain_mono (hm2 ▸ hfd ▸ hSCn) hhp_le le_rfl hag_new
              have hkeep_slot : ∀ s, s ≠ 1 → s ≠ 2 + idx → s ≠ 5 + idx → s < 128 →
                  c'.data.mem (hp + 128 + s) = cw.data.mem (hp + 128 + s) := fun s h1 h2 h3 hs => by
                rw [hmem']; simp (discharger := omega) only [Function.update_of_ne]; rw [← hm2]
                exact hlow _ (by dsimp only [hp_r0] at hhp_le; omega)
              have hupd_fwd : c'.data.mem (hp + 128 + (2 + idx)) = fwd_v := by
                rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
              have hupd_sum : c'.data.mem (hp + 128 + (5 + idx)) = repSlicesLen (fwdAt idx) := by
                rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
              have hB' : BaseInv (idx + 1) c' :=
                ⟨hu2, hu4, by rw [hmem']; exact Function.update_self ..,
                 (hkeep_slot sTmp0 (by decide) (by somega) (by somega) (by decide)).trans hsT0,
                 (hkeep_slot sTmp1 (by decide) (by somega) (by somega) (by decide)).trans hsT1,
                 (hkeep_slot sTmp2 (by decide) (by somega) (by somega) (by decide)).trans hsT2⟩
              refine ⟨by omega, hB', hI, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
              · rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl
                · exact ⟨by simpa [sPtsFwd, fwdAt] using hupd_fwd ▸ hSC_new, by simpa [sPtsSum, fwdAt] using hupd_sum⟩
                · exact ⟨(hkeep_slot sPtsFwd (by decide) (by decide) (by decide) (by decide)).symm ▸
                    sliceChain_mono (hp0w (by decide)).1 le_rfl (by omega) hag_old,
                    (hkeep_slot sPtsSum (by decide) (by decide) (by decide) (by decide)).trans (hp0w (by decide)).2⟩
                · exact ⟨(hkeep_slot sPtsFwd (by decide) (by decide) (by decide) (by decide)).symm ▸
                    sliceChain_mono (hp0w (by decide)).1 le_rfl (by omega) hag_old,
                    (hkeep_slot sPtsSum (by decide) (by decide) (by decide) (by decide)).trans (hp0w (by decide)).2⟩
              · rcases (show idx = 1 ∨ idx = 2 by omega) with rfl | rfl
                · exact ⟨by simpa [sPolFwd, fwdAt] using hupd_fwd ▸ hSC_new, by simpa [sPolSum, fwdAt] using hupd_sum⟩
                · exact ⟨(hkeep_slot sPolFwd (by decide) (by decide) (by decide) (by decide)).symm ▸
                    sliceChain_mono (hp1w (by decide)).1 le_rfl (by omega) hag_old,
                    (hkeep_slot sPolSum (by decide) (by decide) (by decide) (by decide)).trans (hp1w (by decide)).2⟩
              · obtain rfl : idx = 2 := by omega
                exact ⟨by simpa [sDecFwd, fwdAt] using hupd_fwd ▸ hSC_new, by simpa [sDecSum, fwdAt] using hupd_sum⟩)
      exact seq_ex (t := tAt idx)
        (lift_ex d1 (fun _ ⟨⟨_, hB, hI, _⟩, hm⟩ => ⟨hI, hB.2.2.1, hm.symm ▸ hptr_eq, hm⟩)
          (fun _ _ _ ⟨hI, hm, hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩ => ⟨hI, hm, hSC_i, hxA, hu4, hu5, hW, hM, hB, hxD, hxP⟩))
        (seq_ex d2 sPost) (ht := by dsimp only [tAt]; omega)
  have hcost3_ge3 : ∀ idx, 3 ≤ idx → cost3 idx = 1 := by rintro (_ | _ | _ | n) h <;> first | omega | rfl
  have hWh3 := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := o + 23) (lb := 60)
    (.eq u2 u4) St3 (fun idx => 3 - idx) cost3 hbr3 hjmp3 (fun _ _ _ h => h)
    (fun idx hm0 => ⟨by rw [hcost3_ge3 idx (by omega)],
      fun _ _ ⟨hle, ⟨hu2, hu4, _⟩, _⟩ => by
        have h3 : idx = 3 := by omega
        simp only [condHolds, hu2, hu4, h3, decide_true]⟩)
    (fun idx hpos => by
      have hidx : idx < 3 := by omega
      obtain ⟨gB, hgB⟩ := hStep idx hidx
      exact ⟨fun _ _ ⟨_, ⟨hu2, hu4, _⟩, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega,
        idx + 1, tAt idx, gB, by omega,
        by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp only [cost3] <;> omega, hgB⟩)
    0
  obtain ⟨idx_end, hend0, gL, hgL⟩ := hWh3
  have hEnd : ∀ c', St3 idx_end c' →
      OutInv fp hp hpDyn q0 m_in hp_rev c' ∧
      SliceChain c'.data.mem (hpDyn + 5) hp_rev (c'.data.mem (hp + 128 + sPtsFwd)) v1.encPts ∧
      SliceChain c'.data.mem (hpDyn + 5) hp_rev (c'.data.mem (hp + 128 + sPolFwd)) v1.encPolys ∧
      SliceChain c'.data.mem (hpDyn + 5) hp_rev (c'.data.mem (hp + 128 + sDecFwd)) v1.decPts ∧
      c'.data.mem (hp + 128 + sPtsSum) = repSlicesLen v1.encPts ∧
      c'.data.mem (hp + 128 + sPolSum) = repSlicesLen v1.encPolys ∧
      c'.data.mem (hp + 128 + sDecSum) = repSlicesLen v1.decPts := by
    intro c' ⟨hle, _, hI, h1, h2, h3⟩
    have h3eq : idx_end = 3 := by omega
    rw [h3eq] at hI h1 h2 h3
    exact ⟨hI, (h1 (by decide)).1, (h2 (by decide)).1, (h3 (by decide)).1,
      (h1 (by decide)).2, (h2 (by decide)).2, (h3 (by decide)).2⟩
  exact seq_ex sPre (lift_ex hgL (fun _ h => h) (fun _ c' _ h => hEnd c' h))
    (ht := by simp only [cost3, tAt, fwdAt]; omega)


/-! #### Stage 1b: Pure `FlatV1.encodeRawBytes` decomposition & submessage length pass -/

@[expose] def v1AuthRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encBytesField 0x0a#8 (v.authRoot.bytes bs) ++
  encBytesField 0x12#8 (v.authMac.bytes bs)

@[expose] def v1AuthLen (v : FlatV1) : Nat :=
  bytesFldLen v.authRoot.len + bytesFldLen v.authMac.len

@[expose] def v1UcRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.ucEpoch ++
  (if v.authPresent = 1 then encSubMsg 0x12#8 (v1AuthRaw v bs) else []) ++
  encBytesField 0x1a#8 (v.b3.bytes bs) ++
  encBytesField 0x22#8 (v.b4.bytes bs) ++
  encBytesField 0x2a#8 (v.b5.bytes bs)

@[expose] def v1UcLen (v : FlatV1) : Nat :=
  u64FldLen v.ucEpoch +
  bytesFldLen v.b3.len + bytesFldLen v.b4.len + bytesFldLen v.b5.len +
  (if v.authPresent = 1 then bytesUncondLen (v1AuthLen v) else 0)

@[expose] def v1EncRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.encIdx ++
  encRepSlices 0x12#8 bs v.encPts ++
  encRepSlices 0x1a#8 bs v.encPolys

@[expose] def v1EncLen (v : FlatV1) : Nat :=
  u64FldLen v.encIdx + repSlicesLen v.encPts + repSlicesLen v.encPolys

@[expose] def v1DecRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.decPtsNeeded ++
  encU64Field 0x10#8 v.decPolys ++
  encRepSlices 0x1a#8 bs v.decPts ++
  (if v.decIsComplete = 1 then [0x20#8, 0x01#8] else [])

@[expose] def v1DecLen (v : FlatV1) : Nat :=
  u64FldLen v.decPtsNeeded + u64FldLen v.decPolys + repSlicesLen v.decPts + 2 * v.decIsComplete

@[expose] def v1ChunkedRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  (if v.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v bs) else []) ++
  (if v.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v bs) else []) ++
  (if v.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v.varTag + 2)) (v1DecRaw v bs)
   else [])

private theorem v1EncTag_eq_two_of_ne {t : Nat} (ht : t ≤ 11) (hne : v1EncTag t ≠ 0) :
    v1EncTag t = 2 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [v1EncTag] at hne ⊢

private theorem v1DecTag_lt16 (t : Nat) : v1DecTag t < 16 := by
  unfold v1DecTag; split <;> decide

theorem v1_encodeRawBytes_eq {v : FlatV1} {bs : Bytes}
    (hv : v.Valid bs.length) (hvt : v.varTag ≠ 0) :
    v.encodeRawBytes bs =
      encSubMsg (BitVec.ofNat 8 (8 * v.varTag + 2)) (v1ChunkedRaw v bs) := by
  obtain ⟨_, hvt11, _, _, huc_lt, _, _, _, _, _, _, _, _, _,
    _, henc_imp, hencIdx_lt, _, _, _, _, hdecNeed_lt, hdecPol_lt, _, _, _, _⟩ := hv
  unfold FlatV1.encodeRawBytes
  simp only [hvt, ↓reduceIte]
  have hAuth :
      encodeBytesField 1#32 (v.authRoot.bytes bs) ++ encodeBytesField 2#32 (v.authMac.bytes bs) =
        v1AuthRaw v bs := by
    unfold v1AuthRaw
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      encodeBytesField_eq_v1 1 (by decide), encodeBytesField_eq_v1 2 (by decide)]
  have hUc :
      encodeUint64Field 1#32 (BitVec.ofNat 64 v.ucEpoch) ++
        (if v.authPresent = 1 then encodeMessage id 2#32 (v1AuthRaw v bs) else []) ++
        encodeBytesField 3#32 (v.b3.bytes bs) ++
        encodeBytesField 4#32 (v.b4.bytes bs) ++
        encodeBytesField 5#32 (v.b5.bytes bs) = v1UcRaw v bs := by
    unfold v1UcRaw
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      show (3#32 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
      show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
      show (5#32 : BitVec 32) = BitVec.ofNat 32 5 from rfl,
      encodeUint64_eq_u64Fld 1 v.ucEpoch (by decide) huc_lt,
      encodeMsg_id_eq_subMsg 2 (by decide),
      encodeBytesField_eq_v1 3 (by decide),
      encodeBytesField_eq_v1 4 (by decide),
      encodeBytesField_eq_v1 5 (by decide)]
  have hEnc :
      encodeUint32Field 1#32 (BitVec.ofNat 32 v.encIdx) ++
        encodeRepeatedBytes 2#32 (v.encPts.map (·.bytes bs)) ++
        encodeRepeatedBytes 3#32 (v.encPolys.map (·.bytes bs)) = v1EncRaw v bs := by
    unfold v1EncRaw
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      show (3#32 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
      encodeUint32_eq_u64Fld 1 v.encIdx (by decide) hencIdx_lt,
      encodeRepBytes_eq_v1 2 (by decide),
      encodeRepBytes_eq_v1 3 (by decide)]
  have hDec :
      encodeUint32Field 1#32 (BitVec.ofNat 32 v.decPtsNeeded) ++
        encodeUint32Field 2#32 (BitVec.ofNat 32 v.decPolys) ++
        encodeRepeatedBytes 3#32 (v.decPts.map (·.bytes bs)) ++
        encodeBoolField 4#32 (decide (v.decIsComplete = 1)) = v1DecRaw v bs := by
    unfold v1DecRaw
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      show (3#32 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
      encodeUint32_eq_u64Fld 1 v.decPtsNeeded (by decide) hdecNeed_lt,
      encodeUint32_eq_u64Fld 2 v.decPolys (by decide) hdecPol_lt,
      encodeRepBytes_eq_v1 3 (by decide),
      encodeBool4_eq]
  rw [hAuth, hUc, hEnc, hDec, encodeMsg_id_eq_subMsg v.varTag (by omega)]
  congr 1
  unfold v1ChunkedRaw
  have h1 : (if v.ucPresent = 1 then encodeMessage id 1#32 (v1UcRaw v bs) else []) =
      (if v.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v bs) else []) := by
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, encodeMsg_id_eq_subMsg 1 (by decide)]
  have h2 : (if v.encPresent = 1 then
      encodeMessage id (BitVec.ofNat 32 (v1EncTag v.varTag)) (v1EncRaw v bs) else []) =
      (if v.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v bs) else []) := by
    by_cases hp : v.encPresent = 1
    · have hne : v1EncTag v.varTag ≠ 0 := fun h0 => by have := henc_imp h0; omega
      simp only [hp, ↓reduceIte]
      rw [v1EncTag_eq_two_of_ne hvt11 hne, encodeMsg_id_eq_subMsg 2 (by decide)]
    · simp [hp]
  have h3 : (if v.decPresent = 1 then
      encodeMessage id (BitVec.ofNat 32 (v1DecTag v.varTag)) (v1DecRaw v bs) else []) =
      (if v.decPresent = 1 then
        encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v.varTag + 2)) (v1DecRaw v bs) else []) := by
    rw [encodeMsg_id_eq_subMsg (v1DecTag v.varTag) (v1DecTag_lt16 v.varTag)]
  rw [h1, h2, h3]

private theorem u64FldLen_le11 {u : Nat} (hu : u < 2 ^ 64) : u64FldLen u ≤ 11 := by
  unfold u64FldLen
  split_ifs
  · omega
  · have := leb_len_u64 hu; omega

theorem v1_lengths_eq {v : FlatV1} {bs : Bytes} (hv : v.Valid bs.length) :
    (v1AuthRaw v bs).length = v1AuthLen v ∧
    (v1UcRaw v bs).length = v1UcLen v ∧
    (v1EncRaw v bs).length = v1EncLen v ∧
    (v1DecRaw v bs).length = v1DecLen v ∧
    v1AuthLen v ≤ 2 * bs.length + 22 ∧
    v1UcLen v ≤ 5 * bs.length + 88 ∧
    v1EncLen v ≤ 5 * bs.length + 88 ∧
    v1DecLen v ≤ 5 * bs.length + 88 := by
  obtain ⟨_, _, _, _, huc_lt, _, hrV, hmV, hb3V, hb4V, hb5V, _, _, _,
    _, _, hencIdx_lt, hvPts, hvPol, _, _, hdecNeed_lt, hdecPol_lt, hvDec, hdecC,
    hcnt_all, hsum_all⟩ := hv
  have hA : (v1AuthRaw v bs).length = v1AuthLen v := by
    unfold v1AuthRaw v1AuthLen
    rw [List.length_append, encBytesField_length, encBytesField_length,
      sliceRef_bytes_length hrV, sliceRef_bytes_length hmV]
  have hU : (v1UcRaw v bs).length = v1UcLen v := by
    unfold v1UcRaw v1UcLen
    simp only [List.length_append, encU64Field_length, encBytesField_length,
      sliceRef_bytes_length hb3V, sliceRef_bytes_length hb4V, sliceRef_bytes_length hb5V]
    by_cases hap : v.authPresent = 1
    · simp only [hap, ↓reduceIte, encSubMsg_length, hA]; omega
    · simp only [hap, ↓reduceIte, List.length_nil]; omega
  have hE : (v1EncRaw v bs).length = v1EncLen v := by
    unfold v1EncRaw v1EncLen
    rw [List.length_append, List.length_append, encU64Field_length,
      encRepSlices_length _ _ _ hvPts, encRepSlices_length _ _ _ hvPol]
  have hD : (v1DecRaw v bs).length = v1DecLen v := by
    unfold v1DecRaw v1DecLen
    rw [List.length_append, List.length_append, List.length_append,
      encU64Field_length, encU64Field_length, encRepSlices_length _ _ _ hvDec]
    rcases (show v.decIsComplete = 0 ∨ v.decIsComplete = 1 by omega) with hc | hc <;> simp [hc]
  have hAbnd : v1AuthLen v ≤ 2 * bs.length + 22 := by
    unfold v1AuthLen
    have h1 := bytesFldLen_le v.authRoot.len
    have h2 := bytesFldLen_le v.authMac.len
    unfold SliceRef.Valid at hrV hmV
    omega
  have hUbnd : v1UcLen v ≤ 5 * bs.length + 88 := by
    unfold v1UcLen
    have hu0 := u64FldLen_le11 huc_lt
    have h3 := bytesFldLen_le v.b3.len
    have h4 := bytesFldLen_le v.b4.len
    have h5 := bytesFldLen_le v.b5.len
    have hbu : bytesUncondLen (v1AuthLen v) ≤ 11 + v1AuthLen v := by
      unfold bytesUncondLen lebLen64; have := leb_len_mod64 (v1AuthLen v); omega
    unfold SliceRef.Valid at hb3V hb4V hb5V
    split_ifs <;> omega
  have hEbnd : v1EncLen v ≤ 5 * bs.length + 88 := by
    unfold v1EncLen
    have hu0 := u64FldLen_le11 (lt_trans hencIdx_lt (by decide))
    have hp1 := repSlicesLen_le v.encPts
    have hp2 := repSlicesLen_le v.encPolys
    omega
  have hDbnd : v1DecLen v ≤ 5 * bs.length + 88 := by
    unfold v1DecLen
    have hu1 := u64FldLen_le11 (lt_trans hdecNeed_lt (by decide))
    have hu2 := u64FldLen_le11 (lt_trans hdecPol_lt (by decide))
    have hp3 := repSlicesLen_le v.decPts
    omega
  exact ⟨hA, hU, hE, hD, hAbnd, hUbnd, hEbnd, hDbnd⟩

private theorem lebLen_outInv_det (o : Nat) (hb : BlockAt p o (lebLenCode o))
    (fp hp hpDyn q0 hp_cur n : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = n) g
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u3 = (leb n).length ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
      65 := by
  have hP := det_param (Pre := fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧
      c.data.mem = m_pre ∧ c.data.regs xA = n)
    (fun c => c.data.regs)
    (fun rs c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧
      c.data.regs xA = n ∧ c.data.regs = rs)
    (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
      c'.data.regs u3 = (leb n).length ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
    (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, rfl⟩)
    (fun rs => by
      obtain ⟨g, d⟩ := lebLen_det (spec := spec) (M := M) o hb n m_pre rs q0 hw hn
      refine ⟨g, d.mono'
        (fun c ⟨⟨hq, _⟩, hm, hxA, hrs⟩ => ⟨hq, hm, hxA, fun i _ _ => congrFun hrs i⟩)
        (fun c _ ⟨⟨_, hfp, hhp, hxF, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩, hm, _, hrs⟩
          ⟨hq', hm', hu3, hkeep⟩ => ?_) le_rfl⟩
      have hkr : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → (g c).data.regs i = c.data.regs i :=
        fun i hi hne => (hkeep i hi hne).trans (congrFun hrs.symm i)
      exact fun _ => ⟨⟨hq',
        (hkr regFp (by decide) (by decide)).trans hfp,
        (hkr regHp (by decide) (by decide)).trans hhp,
        (hkr xF (by decide) (by decide)).trans hxF,
        hhd, hcur,
        hm' ▸ hm ▸ hsR, hm' ▸ hm ▸ hm0, hm' ▸ hm ▸ hm2,
        fun z hz => (congrFun hm' z).trans ((congrFun hm.symm z).trans (hlo z hz)),
        fun z hz1 hz2 => (congrFun hm' z).trans ((congrFun hm.symm z).trans (hch z hz1 hz2))⟩,
        hm', hu3.trans (leb_length_eq_lebLen n).symm, hkr⟩)
  exact hP

private theorem u64FldLen_det (o : Nat) (hb : BlockAt p o (u64FldLenCode o))
    (fp hp hpDyn q0 hp_cur u : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w) (hu : u < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = u) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u3 = u64FldLen u)
      70 := by
  obtain ⟨hbC0, hbIte⟩ := blk_split (oB := o + 1) hb
  have dC0 : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = u) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = u ∧ c1.data.regs u1 = 0) 1 := by
    det_blk hbC0 [] unfolding [OutInv]
  by_cases hu0 : u = 0
  · subst hu0
    have hbT := ite_then_blk (o' := o + 15) hbIte
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 15) 1
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
          c'.data.regs u3 = u64FldLen 0) 1 := by
      det_blk hbT [u64FldLen] unfolding [OutInv]
    exact seq_ex dC0 (iteTrue (L := 15) hbIte hThen
      (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1])
      (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm⟩))
  · have hbE := ite_else_blk (o' := o + 2) hbIte
    obtain ⟨hbLeb, hbAdd⟩ := blk_split (oB := o + 12) hbE
    obtain ⟨_, dLeb⟩ := lebLen_outInv_det (spec := spec) (M := M) (o + 2) hbLeb
      fp hp hpDyn q0 hp_cur u m_in m_pre hw hu
    have dAdd : ∃ g, DetB (spec := spec) w M p (o + 12) 2
        (fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_pre ∧
          c2.data.regs u3 = (leb u).length) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
          c'.data.regs u3 = u64FldLen u) 2 := by
      have hlen10 := leb_len_u64 hu
      have heq : (leb u).length + 1 = u64FldLen u := by simp [u64FldLen, hu0]; omega
      det_blk hbAdd [heq] unfolding [OutInv]
    have hElse : ∃ g, DetB (spec := spec) w M p (o + 2) 12
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = u) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
          c'.data.regs u3 = u64FldLen u) 67 :=
      seq_ex (lift_ex dLeb (fun _ h => h) (fun _ _ _ ⟨hI, hm, hu3, _⟩ => ⟨hI, hm, hu3⟩)) dAdd
    exact seq_ex dC0 (iteFalse (L := 15) hbIte
      (fun c pc' ⟨hI, hm, hx⟩ => ⟨outInv_goto c pc' hI, hm, hx⟩) hElse
      (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hu0])
      (fun _ _ ⟨hI, hm, hxA, _⟩ => ⟨hI, hm, hxA⟩))

private theorem maskLebAdd_det (o : Nat)
    (hb : BlockAt p o ([.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 7) +++
      [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS]))
    (fp hp hpDyn q0 hp_cur L : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w)
    (hfL : Fits w (bytesUncondLen L)) :
    ∃ g, DetB (spec := spec) w M p o 20
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = L) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u3 = bytesUncondLen L) 75 := by
  have hbR : BlockAt p o ([.copy xS xA] +++ (mask64XACode +++ (lebLenCode (o + 7) +++
      [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS]))) := by simpa only [List.append_assoc] using hb
  obtain ⟨hbCp, r1⟩ := blk_split (oB := o + 1) hbR
  obtain ⟨hbMsk, r2⟩ := blk_split (oB := o + 7) r1
  obtain ⟨hbLeb, hbAdd⟩ := blk_split (oB := o + 17) r2
  have dCp : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = L) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧ c1.data.regs xA = L ∧ c1.data.regs xS = L) 1 := by
    det_blk hbCp [] unfolding [OutInv]
  have sMsk := lift_ex (mask64XA_det (spec := spec) (M := M) (o + 1) hbMsk fp hp hpDyn q0 hp_cur L m_in hw)
    (Pre' := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧ c1.data.regs xA = L ∧ c1.data.regs xS = L)
    (Post := fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_pre ∧ c2.data.regs xA = L % 2 ^ 64 ∧ c2.data.regs xS = L)
    (fun _ ⟨hI, _, hxA, _⟩ => ⟨hI, hxA⟩)
    (fun _ _ ⟨_, hm, _, hxS⟩ ⟨hI, hmem, hxA, hregs⟩ => ⟨hI, hmem.trans hm, hxA, (hregs xS (by decide) (by decide) (by decide) (by decide)).trans hxS⟩)
  obtain ⟨_, dLeb⟩ := lebLen_outInv_det (spec := spec) (M := M) (o + 7) hbLeb fp hp hpDyn q0 hp_cur (L % 2 ^ 64) m_in m_pre hw (Nat.mod_lt _ (by decide))
  have sLeb := lift_ex dLeb
    (Pre' := fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_pre ∧ c2.data.regs xA = L % 2 ^ 64 ∧ c2.data.regs xS = L)
    (Post := fun c3 => OutInv fp hp hpDyn q0 m_in hp_cur c3 ∧ c3.data.mem = m_pre ∧ c3.data.regs u3 = lebLen64 L ∧ c3.data.regs xS = L)
    (fun _ ⟨hI, hm, hxA, _⟩ => ⟨hI, hm, hxA⟩)
    (fun _ _ ⟨_, _, _, hxS⟩ ⟨hI, hm, hu3, hkr⟩ => ⟨hI, hm, hu3, (hkr xS (by decide) (by decide)).trans hxS⟩)
  have dAdd : ∃ g, DetB (spec := spec) w M p (o + 17) 3
      (fun c3 => OutInv fp hp hpDyn q0 m_in hp_cur c3 ∧ c3.data.mem = m_pre ∧ c3.data.regs u3 = lebLen64 L ∧ c3.data.regs xS = L) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧ c'.data.regs u3 = bytesUncondLen L) 3 := by
    have hbu_eq : lebLen64 L + 1 + L = bytesUncondLen L := by unfold bytesUncondLen; omega
    have hf1 : Fits w (lebLen64 L + 1) := fits_mono hfL (by omega)
    det_blk hbAdd [hbu_eq] unfolding [OutInv]
  exact seq_ex dCp (seq_ex sMsk (seq_ex sLeb dAdd))

private theorem bytesFldLen_det (o : Nat) (hb : BlockAt p o (bytesFldLenCode o))
    (fp hp hpDyn q0 hp_cur L : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w)
    (hfL : Fits w (bytesFldLen L)) :
    ∃ g, DetB (spec := spec) w M p o 24
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = L) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u3 = bytesFldLen L) 80 := by
  obtain ⟨hbC0, hbIte⟩ := blk_split (oB := o + 1) hb
  have dC0 : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs xA = L) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧ c1.data.regs xA = L ∧ c1.data.regs u1 = 0) 1 := by
    det_blk hbC0 [] unfolding [OutInv]
  by_cases hL0 : L = 0
  · subst hL0
    have hThen : ∃ g, DetB (spec := spec) w M p (o + 23) 1
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = m_pre ∧ c'.data.regs u3 = bytesFldLen 0) 1 := by
      det_blk (ite_then_blk (o' := o + 23) hbIte) [bytesFldLen] unfolding [OutInv]
    exact seq_ex dC0 (iteTrue (L := 23) hbIte hThen
      (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1]) (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm⟩))
  · have hbfl : bytesFldLen L = bytesUncondLen L := by simp [bytesFldLen, hL0]
    exact seq_ex dC0 (iteFalse (L := 23) hbIte (fun c pc' ⟨hI, hm, hx⟩ => ⟨outInv_goto c pc' hI, hm, hx⟩)
      (detMonoEx (maskLebAdd_det (spec := spec) (M := M) (o + 2)
          (by simpa only [show o + 2 + 7 = o + 9 by omega, List.append_assoc] using ite_else_blk (o' := o + 2) hbIte)
          fp hp hpDyn q0 hp_cur L m_in m_pre hw (hbfl ▸ hfL))
        (fun _ h => h) (fun _ _ _ ⟨hI, hm, hu3⟩ => ⟨hI, hm, hu3.trans hbfl.symm⟩))
      (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hL0]) (fun _ _ ⟨hI, hm, hxA, _⟩ => ⟨hI, hm, hxA⟩))

private theorem addScr_det (o slot oldVal delta : Nat)
    (hb : BlockAt p o (ldScr slot u1 +++ [.bin .add u1 u1 u3] +++ stScr slot u1))
    (fp hp hpDyn q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hs : slot < sRes) (hSlot : m_pre (hp + 128 + slot) = oldVal)
    (hfh : Fits w hp_cur) (hSum : Fits w (oldVal + delta)) :
    ∃ g, DetB (spec := spec) w M p o 7
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs u3 = delta) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem = Function.update m_pre (hp + 128 + slot) (oldVal + delta)) 7 := by
  let code := ldScr slot u1 +++ [.bin .add u1 u1 u3] +++ stScr slot u1
  refine ⟨execs code, (det_straight_len code o 7 hb (by simp [code, ldScr, stScr])).mono'
    (fun c ⟨hI, hm, hu3⟩ => by
      have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
      have hs31 : slot < 31 := hs
      det_simp [code, ldScr, stScr, hxF, hm, hSlot, hu3]
      exact ⟨fits_64 hw (by omega), fits_mono hfh (by omega), hSum, fits_64 hw (by omega), fits_mono hfh (by omega)⟩)
    (fun c _ ⟨hI, hm, hu3⟩ _ => by
      have hxF := hI.2.2.2.1; have hs31 : slot < 31 := hs
      have hmem : (execs code c).data.mem = Function.update m_pre (hp + 128 + slot) (oldVal + delta) := by
        det_simp [code, ldScr, stScr, hxF, hm, hSlot, hu3]
      exact ⟨outInv_of_scr_keep hI
        (by simp only [code, ldScr, stScr, List.append_assoc, List.cons_append, List.nil_append,
              AvoidRegs, AutoTemplatesCore.writesReg]; decide)
        (fun z hnot => by
          rw [hmem, Function.update_of_ne (by omega), hm]), hmem⟩) le_rfl⟩

theorem calcAuthAndUcLen_det (o : Nat) (hb : BlockAt p o (calcAuthAndUcLenCode o))
    (bs : Bytes) (v1 : FlatV1) (fp hp hpDyn q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hv1V : v1.Valid bs.length)
    (hsl83 : m_in (hp + 83) = v1.ucEpoch)
    (hsl84 : m_in (hp + 84) = v1.authPresent)
    (hsl86 : m_in (hp + 86) = v1.authRoot.len)
    (hsl88 : m_in (hp + 88) = v1.authMac.len)
    (hsl90 : m_in (hp + 90) = v1.b3.len)
    (hsl92 : m_in (hp + 92) = v1.b4.len)
    (hsl94 : m_in (hp + 94) = v1.b5.len)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p o 130
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hp + 128 + sAuthL) = v1AuthLen v1 ∧
        c'.data.mem (hp + 128 + sUcL) = v1UcLen v1 ∧
        ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sAuthL → z ≠ hp + 128 + sUcL →
          c'.data.mem z = m_pre z)
      750 := by
  have hf5 : Fits w (5 * bs.length + 88) := five_n_plus_88_fits hw hfBs
  obtain ⟨_, _, _, _, hAbnd, hUbnd, _, _⟩ := v1_lengths_eq hv1V
  obtain ⟨_, _, _, _, huc_lt, hap01, hrV, hmV, hb3V, hb4V, hb5V, _⟩ := hv1V
  let pre1 : List (RAMInstr numRegs) := [.const u1 0] +++ stScr sAuthL u1 +++ ldSlotHi 83 xA
  let pre2 : List (RAMInstr numRegs) := stScr sUcL u3 +++ [.const u2 0] +++ stScr sCur u2 +++ [.const u4 5]
  let postCode : List (RAMInstr numRegs) :=
    ldSlotHi 84 xA +++ [.const u1 0] +++
    iteCode (.eq xA u1)
      (ldScr sAuthL xA +++ [.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 109) +++
        [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] +++
        ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1) [] (o + 98)
  have hbR : BlockAt p o
      (pre1 ++ (u64FldLenCode (o + 7) ++ (pre2 ++ (add5BytesLenLoop (o + 31) ++ postCode)))) := by
    simpa only [calcAuthAndUcLenCode, pre1, pre2, postCode, List.append_assoc] using hb
  obtain ⟨hbP1, r1⟩ := blk_split (oB := o + 7) hbR
    (ho := by simp only [pre1, List.length_append, List.length_cons, List.length_nil, stScr_length, ldSlotHi_length])
  obtain ⟨hbU64, r2⟩ := blk_split (oB := o + 23) r1
  obtain ⟨hbP2, r3⟩ := blk_split (oB := o + 31) r2
    (ho := by simp only [pre2, List.length_append, List.length_cons, List.length_nil, stScr_length])
  obtain ⟨hbLoop, hbPost⟩ := blk_split (oB := o + 94) r3
  clear hb hbR r1 r2 r3
  let sl5 : List Nat := [v1.authRoot.len, v1.authMac.len, v1.b3.len, v1.b4.len, v1.b5.len]
  let authAcc : Nat → Nat := fun idx => ((sl5.take (min idx 2)).map bytesFldLen).sum
  let ucAcc : Nat → Nat := fun idx => u64FldLen v1.ucEpoch + (((sl5.drop 2).take (idx - 2)).map bytesFldLen).sum
  let Keep3 (m : Nat → Nat) : Prop :=
    ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sAuthL → z ≠ hp + 128 + sUcL → m z = m_pre z
  let LoopSt : Nat → RAMCfg numRegs → Prop := fun idx c =>
    idx ≤ 5 ∧ OutInv fp hp hpDyn q0 m_in hp_cur c ∧
    c.data.regs u2 = idx ∧ c.data.regs u4 = 5 ∧ c.data.mem (hp + 128 + sCur) = idx ∧
    c.data.mem (hp + 128 + sAuthL) = authAcc idx ∧ c.data.mem (hp + 128 + sUcL) = ucAcc idx ∧
    Keep3 c.data.mem
  have sPre : ∃ g, DetB (spec := spec) w M p o 31
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g (fun _ c1 => LoopSt 0 c1) 85 := by
    let m1 := Function.update m_pre (hp + 128 + sAuthL) 0
    have dP1 : DetB (spec := spec) w M p o 7
        (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) (execs pre1)
        (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m1 ∧ c1.data.regs xA = v1.ucEpoch) 7 :=
      (det_straight_len pre1 o 7 hbP1 (by simp [pre1, stScr, ldSlotHi])).mono'
        (fun c ⟨hI, _⟩ => by
          have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
          det_simp [pre1, stScr, ldSlotHi, sAuthL, hxF]; and_intros <;> fits_close)
        (fun c _ ⟨hI, hm⟩ _ => by
          have hxF := hI.2.2.2.1
          have hs83' : m_pre (hp + 128 - 45) = v1.ucEpoch := by
            rw [show hp + 128 - 45 = hp + 83 by omega, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl83
          have hmem1 : (execs pre1 c).data.mem = m1 := by det_simp [m1, pre1, stScr, ldSlotHi, sAuthL, hxF, hm]
          exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by
              rw [hmem1]; dsimp only [m1]; rw [Function.update_of_ne (by somega), hm]),
            hmem1, by det_simp [pre1, stScr, ldSlotHi, sAuthL, hxF, hm, hs83']; rw [ite_eq_right (by omega)]⟩) le_rfl
    have sU64 := u64FldLen_det (spec := spec) (M := M) (o + 7) hbU64 fp hp hpDyn q0 hp_cur v1.ucEpoch m_in m1 hw huc_lt
    have dP2 : DetB (spec := spec) w M p (o + 23) 8
        (fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m1 ∧ c2.data.regs u3 = u64FldLen v1.ucEpoch)
        (execs pre2) (fun _ c3 => LoopSt 0 c3) 8 :=
      (det_straight_len pre2 (o + 23) 8 hbP2 (by simp [pre2, stScr])).mono'
        (fun c2 ⟨hI, _, _⟩ => by
          have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
          det_simp [pre2, stScr, sUcL, sCur, hxF]; and_intros <;> fits_close)
        (fun c2 _ ⟨hI, hm, hu3⟩ _ => by
          have hxF := hI.2.2.2.1
          have hmem3 : (execs pre2 c2).data.mem =
              Function.update (Function.update m1 (hp + 128 + sUcL) (u64FldLen v1.ucEpoch)) (hp + 128 + sCur) 0 := by
            det_simp [pre2, stScr, sUcL, sCur, hxF, hm, hu3]
          exact ⟨by decide,
            outInv_of_scr_keep hI (by decide) (fun z hnot => by
              rw [hmem3]; simp (discharger := somega) only [Function.update_of_ne, hm]),
            by det_simp [pre2, stScr], by det_simp [pre2, stScr],
            by rw [hmem3, Function.update_self],
            by rw [hmem3, Function.update_of_ne (scr_ne hp _ _), Function.update_of_ne (scr_ne hp _ _)]
               dsimp only [m1, authAcc]; exact Function.update_self ..,
            by rw [hmem3, Function.update_of_ne (scr_ne hp _ _), Function.update_self]; simp [ucAcc],
            fun z h1 h2 h3 => by rw [hmem3]; dsimp only [m1]; rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]⟩) le_rfl
    exact seq_ex (t := 85) ⟨execs pre1, dP1⟩ (seq_ex sU64 ⟨execs pre2, dP2⟩)
  obtain ⟨hbr5, hbB5, hjmp5⟩ := loopParts 61 (by simpa [add5BytesLenLoop, show o + 31 + 63 = o + 31 + 61 + 2 by omega] using hbLoop)
  let b5Pre : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.bin .add u3 u2 u2, .const u4 42, .bin .sub u3 u4 u3, .bin .sub u5 xF u3, .load xA u5]
  let b5Mid : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.const u4 2] +++
    iteCode (.lt u2 u4)
      (ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1)
      (ldScr sAuthL u1 +++ [.bin .add u1 u1 u3] +++ stScr sAuthL u1) (o + 68) +++
    ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]
  have hbB5R : BlockAt p (o + 32) (b5Pre ++ (bytesFldLenCode (o + 40) ++ b5Mid)) := by
    have hEq : add5BytesLenBody (o + 32) = b5Pre ++ (bytesFldLenCode (o + 40) ++ b5Mid) := by
      simp only [add5BytesLenBody, b5Pre, b5Mid, List.append_assoc,
        show o + 32 + 8 = o + 40 by omega, show o + 32 + 36 = o + 68 by omega]
    exact hEq ▸ hbB5
  obtain ⟨hb5Pr, r5⟩ := blk_split (oB := o + 40) hbB5R
    (ho := by simp only [b5Pre, List.length_append, List.length_cons, List.length_nil, ldScr_length])
  obtain ⟨hb5Bfl, hb5Md⟩ := blk_split (oB := o + 64) r5
  obtain ⟨hb5MPre, r5m⟩ := blk_split (oB := o + 68)
    (show BlockAt p (o + 64) ((ldScr sCur u2 +++ [.const u4 2]) +++
      (iteCode (.lt u2 u4)
        (ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1)
        (ldScr sAuthL u1 +++ [.bin .add u1 u1 u3] +++ stScr sAuthL u1) (o + 68) +++
       (ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]))) by
      simpa only [b5Mid, List.append_assoc] using hb5Md)
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length])
  obtain ⟨hb5Ite, hb5Inc⟩ := blk_split (oB := o + 84) r5m
  clear hbLoop hbB5 hbB5R r5 hb5Md r5m
  have hLoop5 : ∃ g, DetB (spec := spec) w M p (o + 31) 63 (LoopSt 0) g (fun _ c2 => LoopSt 5 c2) 565 := by
    have hWh5 := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := o + 31) (lb := 61)
      (.eq u2 u4) LoopSt (fun idx => 5 - idx) (fun idx => 112 * (5 - idx) + 1) hbr5 hjmp5
      (fun _ _ _ h => h)
      (fun idx hm0 => ⟨by omega, fun _ _ ⟨hle, _, hu2, hu4, _⟩ => by
        have h5 : idx = 5 := by omega
        simp only [condHolds, hu2, hu4, h5, decide_true]⟩)
      (fun idx hpos => ?_) 0
    · obtain ⟨idx_end, hend0, gL, hgL⟩ := hWh5
      exact lift_ex_t hgL (fun _ h => h)
        (fun _ _ _ h => by have heq : idx_end = 5 := by have := h.1; omega
                           exact heq ▸ h) (by decide)
    · have hidx_lt : idx < 5 := by omega
      refine ⟨fun _ _ ⟨_, _, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega,
        idx + 1, 110, ?_⟩
      suffices hEx : ∃ gB, DetB (spec := spec) w M p (o + 32) 61 (LoopSt idx) gB (fun _ c' => LoopSt (idx + 1) c') 110 by
        obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by omega, by omega, hgB⟩
      refine detParamWit (fun c => c.data.mem) fun m_i hmi => ?_
      obtain ⟨cw, ⟨_, _, _, _, hsC_i, hsA_i, hsU_i, hk_i⟩, hm_i⟩ := hmi
      rw [hm_i] at hsC_i hsA_i hsU_i hk_i
      let Li := sl5[idx]'(by simp [sl5]; omega)
      have hLi_slot : m_in (hp + (86 + 2 * idx)) = Li := by
        dsimp only [sl5, Li]
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
          first | simpa using hsl86 | simpa using hsl88 | simpa using hsl90 | simpa using hsl92 | simpa using hsl94
      have hLi_le : Li ≤ bs.length := by
        dsimp only [sl5, Li]; unfold SliceRef.Valid at hrV hmV hb3V hb4V hb5V
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      have hfBfl : Fits w (bytesFldLen Li) := fits_mono hf5 (by have := bytesFldLen_le Li; omega)
      have d1 : ∃ g, DetB (spec := spec) w M p (o + 32) 8
          (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i) g
          (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = Li) 8 := by
        have hsC' : m_i (hp + 128 + 1) = idx := hsC_i
        have ha : hp + 128 - (42 - (idx + idx)) = hp + (86 + 2 * idx) := by omega
        exact ⟨_, (det_straight_len b5Pre (o + 32) 8 hb5Pr (by simp [b5Pre, ldScr])).mono'
          (fun c ⟨hI, hm⟩ => by
            have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
            det_simp [b5Pre, ldScr, sCur, hxF, hm, hsC']; and_intros <;> fits_close)
          (fun c _ ⟨hI, hm⟩ _ => by
            have hxF := hI.2.2.2.1
            have hsl' : m_i (hp + 128 - (42 - (idx + idx))) = Li := by
              rw [ha, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLi_slot
            exact ⟨outInv_regOnly hI (by decide), (execs_noStore _ _ (by decide)).trans hm,
              by det_simp [b5Pre, ldScr, sCur, hxF, hm, hsC', hsl']⟩) le_rfl⟩
      have s2 := bytesFldLen_det (spec := spec) (M := M) (o + 40) hb5Bfl fp hp hpDyn q0 hp_cur Li m_in m_i hw hfBfl
      have d3Pre : ∃ g, DetB (spec := spec) w M p (o + 64) 4
          (fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_i ∧ c2.data.regs u3 = bytesFldLen Li) g
          (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp_cur c3 ∧ c3.data.mem = m_i ∧
            c3.data.regs u2 = idx ∧ c3.data.regs u4 = 2 ∧ c3.data.regs u3 = bytesFldLen Li) 4 := by
        det_blk hb5MPre [ldScr, sCur, hsC_i] unfolding [OutInv]
      let m_mid := if idx < 2 then Function.update m_i (hp + 128 + sAuthL) (authAcc (idx + 1))
        else Function.update m_i (hp + 128 + sUcL) (ucAcc (idx + 1))
      have s3Ite : ∃ g, DetB (spec := spec) w M p (o + 68) 16
          (fun c3 => OutInv fp hp hpDyn q0 m_in hp_cur c3 ∧ c3.data.mem = m_i ∧
            c3.data.regs u2 = idx ∧ c3.data.regs u4 = 2 ∧ c3.data.regs u3 = bytesFldLen Li) g
          (fun _ c4 => OutInv fp hp hpDyn q0 m_in hp_cur c4 ∧ c4.data.mem = m_mid) 9 := by
        by_cases hlt2 : idx < 2
        · have hacc_step : authAcc idx + bytesFldLen Li = authAcc (idx + 1) := by
            dsimp only [authAcc, sl5, Li]; rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl <;> simp
          have hacc_le : authAcc (idx + 1) ≤ v1AuthLen v1 := by
            dsimp only [authAcc, v1AuthLen, sl5]; rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl <;> simp
          exact iteTrue hb5Ite
            (detMonoEx (addScr_det (o + 77) sAuthL (authAcc idx) (bytesFldLen Li) (ite_then_blk (o' := o + 77) hb5Ite)
                fp hp hpDyn q0 hp_cur m_in m_i hw (by decide) hsA_i hfh (fits_mono hf5 (by omega)))
              (fun _ h => h) (fun _ _ _ ⟨hI, hm⟩ => ⟨hI, by simpa only [m_mid, hlt2, ↓reduceIte, hacc_step] using hm⟩))
            (fun _ _ ⟨_, _, hu2, hu4, _⟩ => by simp [condHolds, hu2, hu4, hlt2])
            (fun _ _ ⟨hI, hm, _, _, hu3⟩ => ⟨hI, hm, hu3⟩)
        · have hacc_step : ucAcc idx + bytesFldLen Li = ucAcc (idx + 1) := by
            dsimp only [ucAcc, sl5, Li]; rcases (show idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl <;> simp [Nat.add_assoc]
          have hacc_le : ucAcc (idx + 1) ≤ v1UcLen v1 := by
            dsimp only [ucAcc, v1UcLen, sl5]; rcases (show idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl <;> simp [Nat.add_assoc]
          exact iteFalse hb5Ite (fun c pc' ⟨hI, hm⟩ => ⟨outInv_goto c pc' hI, hm⟩)
            (detMonoEx (addScr_det (o + 69) sUcL (ucAcc idx) (bytesFldLen Li) (ite_else_blk (o' := o + 69) hb5Ite)
                fp hp hpDyn q0 hp_cur m_in m_i hw (by decide) hsU_i hfh (fits_mono hf5 (by omega)))
              (fun _ h => h) (fun _ _ _ ⟨hI, hm⟩ => ⟨hI, by simpa only [m_mid, hlt2, ↓reduceIte, hacc_step] using hm⟩))
            (fun _ _ ⟨_, _, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; exact hlt2)
            (fun _ _ ⟨hI, hm, _, _, hu3⟩ => ⟨hI, hm, hu3⟩)
      let incCode : List (RAMInstr numRegs) := ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]
      have d4Inc : DetB (spec := spec) w M p (o + 84) 9
          (fun c4 => OutInv fp hp hpDyn q0 m_in hp_cur c4 ∧ c4.data.mem = m_mid)
          (execs incCode) (fun _ c' => LoopSt (idx + 1) c') 9 := by
        have hsC_mid : m_mid (hp + 128 + 1) = idx := by
          dsimp only [m_mid]; split_ifs <;> rw [Function.update_of_ne (scr_ne hp _ _)] <;> exact hsC_i
        refine (det_straight_len incCode (o + 84) 9 hb5Inc (by simp [incCode, ldScr, stScr])).mono'
          (fun c4 ⟨hI, hm⟩ => by
            have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
            det_simp [incCode, ldScr, stScr, sCur, hxF, hm, hsC_mid]; and_intros <;> fits_close)
          (fun c4 _ ⟨hI, hm⟩ _ => by
            have hxF := hI.2.2.2.1
            have hmem' : (execs incCode c4).data.mem = Function.update m_mid (hp + 128 + sCur) (idx + 1) := by
              det_simp [incCode, ldScr, stScr, sCur, hxF, hm, hsC_mid]
            refine ⟨by omega,
              outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem', Function.update_of_ne (by somega), hm]),
              by det_simp [incCode, ldScr, stScr, sCur, hxF, hm, hsC_mid], by det_simp [incCode, ldScr, stScr],
              by rw [hmem', Function.update_self],
              by rw [hmem', Function.update_of_ne (scr_ne hp _ _)]; dsimp only [m_mid]
                 by_cases h2 : idx < 2
                 · simp only [h2, ↓reduceIte, Function.update_self]
                 · simp only [h2, ↓reduceIte]; rw [Function.update_of_ne (scr_ne hp _ _), hsA_i]
                   dsimp only [authAcc]; rcases (show idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl <;> rfl,
              by rw [hmem', Function.update_of_ne (scr_ne hp _ _)]; dsimp only [m_mid]
                 by_cases h2 : idx < 2
                 · simp only [h2, ↓reduceIte]; rw [Function.update_of_ne (scr_ne hp _ _), hsU_i]
                   dsimp only [ucAcc]; rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl <;> rfl
                 · simp only [h2, ↓reduceIte, Function.update_self],
              fun z h1 h2 h3 => by
                rw [hmem', Function.update_of_ne h1]; dsimp only [m_mid]; split_ifs
                · rw [Function.update_of_ne h2]; exact hk_i z h1 h2 h3
                · rw [Function.update_of_ne h3]; exact hk_i z h1 h2 h3⟩) le_rfl
      exact seq_ex (t := 110) (detMonoEx d1 (fun _ ⟨⟨_, hI, _⟩, hm⟩ => ⟨hI, hm⟩) (fun _ _ _ h => h))
        (seq_ex s2 (seq_ex d3Pre (seq_ex s3Ite ⟨execs incCode, d4Inc⟩)))
  have hAuth5 : authAcc 5 = v1AuthLen v1 := by dsimp only [authAcc, v1AuthLen, sl5]; simp
  have hUc5 : ucAcc 5 = u64FldLen v1.ucEpoch + bytesFldLen v1.b3.len + bytesFldLen v1.b4.len + bytesFldLen v1.b5.len := by
    dsimp only [ucAcc, sl5]; simp [Nat.add_assoc]
  have sPost : ∃ g, DetB (spec := spec) w M p (o + 94) 36 (LoopSt 5) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hp + 128 + sAuthL) = v1AuthLen v1 ∧ c'.data.mem (hp + 128 + sUcL) = v1UcLen v1 ∧
        Keep3 c'.data.mem) 95 := by
    have hbPoR : BlockAt p (o + 94)
        ((ldSlotHi 84 xA +++ [.const u1 0]) +++
         iteCode (.eq xA u1)
           (ldScr sAuthL xA +++ [.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 109) +++
             [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] +++
             ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1) [] (o + 98)) := by
      simpa only [postCode, List.append_assoc] using hbPost
    obtain ⟨hbPoPr, hbPoIte⟩ := blk_split (oB := o + 98) hbPoR
      (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotHi_length])
    refine detParamWit (fun c => c.data.mem) fun m5 hm5_w => ?_
    obtain ⟨cw, ⟨_, _, _, _, _, hsA5', hsU5, hk5⟩, hm5⟩ := hm5_w
    rw [hm5] at hsA5' hsU5 hk5
    have hsA5 : m5 (hp + 128 + sAuthL) = v1AuthLen v1 := hsA5'.trans hAuth5
    have sPoPr : ∃ g, DetB (spec := spec) w M p (o + 94) 4 (fun c => LoopSt 5 c ∧ c.data.mem = m5) g
        (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m5 ∧
          c1.data.regs xA = v1.authPresent ∧ c1.data.regs u1 = 0) 4 := by
      have ha : hp + 128 - 44 = hp + 84 := by omega
      have dPoPr : DetB (spec := spec) w M p (o + 94) 4 (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c)
          (execs (ldSlotHi 84 xA +++ [.const u1 0]))
          (fun c c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = c.data.mem ∧
            c1.data.regs xA = v1.authPresent ∧ c1.data.regs u1 = 0) 4 := by
        det_blk hbPoPr [ldSlotHi, ha, hsl84] unfolding [OutInv]
      exact lift_ex dPoPr (fun _ ⟨hL, _⟩ => hL.2.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hmem, hxA, hu1⟩ => ⟨hI, hmem.trans hm, hxA, hu1⟩)
    rcases (show v1.authPresent = 0 ∨ v1.authPresent = 1 by omega) with hap0 | hap1
    · have huc_eq : ucAcc 5 = v1UcLen v1 := by simp [v1UcLen, hap0, hUc5]
      exact seq_ex (t := 95) sPoPr (iteTrueNil (L := 32) hbPoIte
        (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hap0])
        (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm ▸ hsA5, hm ▸ hsU5.trans huc_eq,
          fun z h1 h2 h3 => (congrFun hm z).trans (hk5 z h1 h2 h3)⟩)
        (hL := by simp only [List.length_append, List.length_cons, List.length_nil,
          ldScr_length, mask64XACode_length, lebLenCode_length, stScr_length]))
    · have huc_eq : ucAcc 5 + bytesUncondLen (v1AuthLen v1) = v1UcLen v1 := by simp [v1UcLen, hap1, hUc5]
      let aL := v1AuthLen v1
      have hbu_le : bytesUncondLen aL ≤ 5 * bs.length + 88 := by dsimp only [aL]; omega
      have hbER : BlockAt p (o + 99) (ldScr sAuthL xA +++
          (([.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 109) +++ [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS]) +++
           (ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1))) := by
        simpa only [List.append_assoc] using ite_else_blk (o' := o + 99) hbPoIte
      obtain ⟨hbE1, e1⟩ := blk_split (oB := o + 102) hbER
      obtain ⟨hbMLA, hbE4b⟩ := blk_split (oB := o + 122) e1 (ho := by simp [mask64XACode_length])
      have sE1 := lift_ex (ldScr_det (spec := spec) (M := M) (o + 99) sAuthL xA hbE1 fp hp hpDyn q0 hp_cur m_in
          hw (by decide) ⟨by decide, by decide, by decide, by decide⟩ hfh)
        (Pre' := fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m5)
        (Post := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m5 ∧ c1.data.regs xA = aL)
        (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hmem, hxA, _⟩ => ⟨hI, hmem.trans hm, hxA.trans (hm ▸ hsA5)⟩)
      have sMLA := maskLebAdd_det (spec := spec) (M := M) (o + 102)
        (by simpa only [show o + 102 + 7 = o + 109 by omega] using hbMLA)
        fp hp hpDyn q0 hp_cur aL m_in m5 hw (fits_mono hf5 hbu_le)
      have sE4b : ∃ g, DetB (spec := spec) w M p (o + 122) 7
          (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m5 ∧ c.data.regs u3 = bytesUncondLen aL) g
          (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
            c'.data.mem (hp + 128 + sAuthL) = v1AuthLen v1 ∧ c'.data.mem (hp + 128 + sUcL) = v1UcLen v1 ∧ Keep3 c'.data.mem) 7 :=
        detMonoEx (addScr_det (spec := spec) (M := M) (o + 122) sUcL (ucAcc 5) (bytesUncondLen aL)
            hbE4b fp hp hpDyn q0 hp_cur m_in m5 hw (by decide) hsU5 hfh (fits_mono hf5 (by dsimp only [aL]; omega)))
          (fun _ h => h) (fun _ c' _ ⟨hI, hmem'⟩ =>
            ⟨hI, by rw [hmem', Function.update_of_ne (scr_ne hp _ _)]; exact hsA5,
              by rw [hmem', Function.update_self]; exact huc_eq,
              fun z h1 h2 h3 => by rw [hmem', Function.update_of_ne h3]; exact hk5 z h1 h2 h3⟩)
      exact seq_ex (t := 95) sPoPr (iteFalse (L := 32) hbPoIte
        (fun c pc' ⟨hI, rest⟩ => ⟨outInv_goto c pc' hI, rest⟩) (seq_ex sE1 (seq_ex sMLA sE4b))
        (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hap1]) (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm⟩)
        (hle := by simp [ldScr_length, mask64XACode_length, stScr_length])
        (hL := by simp [ldScr_length, mask64XACode_length, stScr_length]))
  exact seq_ex (t := 750) sPre (seq_ex hLoop5 sPost)



theorem calcEncDecLen_det (o : Nat) (hb : BlockAt p o (calcEncDecLenCode o))
    (bs : Bytes) (v1 : FlatV1) (fp hp hpDyn q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hv1V : v1.Valid bs.length)
    (hsl96 : m_in (hp + 96) = v1.encIdx)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded)
    (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete)
    (hsPS : m_pre (hp + 128 + sPtsSum) = repSlicesLen v1.encPts)
    (hsPoS : m_pre (hp + 128 + sPolSum) = repSlicesLen v1.encPolys)
    (hsDS : m_pre (hp + 128 + sDecSum) = repSlicesLen v1.decPts)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p o 87
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hp + 128 + sEncL) = v1EncLen v1 ∧
        c'.data.mem (hp + 128 + sDecL) = v1DecLen v1 ∧
        ∀ z, z ≠ hp + 128 + sEncL → z ≠ hp + 128 + sDecL → c'.data.mem z = m_pre z)
      260 := by
  have hf5 : Fits w (5 * bs.length + 88) := five_n_plus_88_fits hw hfBs
  obtain ⟨_, _, _, _, _, _, hEbnd, hDbnd⟩ := v1_lengths_eq hv1V
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hencIdx_lt, _, _, _, _, hdecNeed_lt, hdecPol_lt, _, hdecC, _, _⟩ := hv1V
  let mid1 : List (RAMInstr numRegs) :=
    ldScr sPtsSum u1 +++ [.bin .add u3 u3 u1] +++
    ldScr sPolSum u1 +++ [.bin .add u3 u3 u1] +++ stScr sEncL u3 +++
    ldSlotHi 100 xA
  let mid2 : List (RAMInstr numRegs) := stScr sDecL u3 +++ ldSlotHi 101 xA
  let tail : List (RAMInstr numRegs) :=
    ldScr sDecL u1 +++ [.bin .add u3 u1 u3] +++
    ldScr sDecSum u1 +++ [.bin .add u3 u3 u1] +++
    ldSlotHi 103 u1 +++ [.bin .add u1 u1 u1, .bin .add u3 u3 u1] +++ stScr sDecL u3
  have hbR : BlockAt p o
      (ldSlotHi 96 xA +++ (u64FldLenCode (o + 3) +++ (mid1 +++ (u64FldLenCode (o + 33) +++
        (mid2 ++ (u64FldLenCode (o + 55) ++ tail)))))) := by
    simpa only [calcEncDecLenCode, mid1, mid2, tail, List.append_assoc] using hb
  obtain ⟨hbL96, r1⟩ := blk_split (oB := o + 3) hbR
  obtain ⟨hbU1, r2⟩ := blk_split (oB := o + 19) r1
  obtain ⟨hbM1, r3⟩ := blk_split (oB := o + 33) r2
    (ho := by simp only [mid1, List.length_append, List.length_cons, List.length_nil,
      ldScr_length, stScr_length, ldSlotHi_length])
  obtain ⟨hbU2, r4⟩ := blk_split (oB := o + 49) r3
  obtain ⟨hbM2, r5⟩ := blk_split (oB := o + 55) r4
    (ho := by simp only [mid2, List.length_append, stScr_length, ldSlotHi_length])
  obtain ⟨hbU3, hbTl⟩ := blk_split (oB := o + 71) r5
  clear hb hbR r1 r2 r3 r4 r5
  let m1 := Function.update m_pre (hp + 128 + sEncL) (v1EncLen v1)
  let m2 := Function.update m1 (hp + 128 + sDecL) (u64FldLen v1.decPtsNeeded)
  have dL96 := ldSlotHi_det (spec := spec) (M := M) o 96 xA hbL96 fp hp hpDyn q0 hp_cur m_in hw
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ hfh
  have sU1 := u64FldLen_det (spec := spec) (M := M) (o + 3) hbU1 fp hp hpDyn q0 hp_cur
    v1.encIdx m_in m_pre hw (lt_trans hencIdx_lt (by decide))
  have dM1 : ∃ g, DetB (spec := spec) w M p (o + 19) 14
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre ∧ c.data.regs u3 = u64FldLen v1.encIdx) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m1 ∧ c1.data.regs xA = v1.decPtsNeeded) 14 := by
    have henc_eq : u64FldLen v1.encIdx + repSlicesLen v1.encPts + repSlicesLen v1.encPolys = v1EncLen v1 := rfl
    exact v1LenStr hbM1
      (fun c ⟨hI, hm, hu3⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hsPS' : c.data.mem (hp + 128 + 5) = repSlicesLen v1.encPts := hm ▸ hsPS
        have hsPoS' : c.data.mem (hp + 128 + 6) = repSlicesLen v1.encPolys := hm ▸ hsPoS
        det_simp [mid1, ldScr, stScr, ldSlotHi, sPtsSum, sPolSum, sEncL, hI.2.2.2.1, hsPS', hsPoS', hu3]; and_intros <;> fits_close)
      (fun c ⟨hI, hm, hu3⟩ => by
        have hsPS' : c.data.mem (hp + 128 + 5) = repSlicesLen v1.encPts := hm ▸ hsPS
        have hsPoS' : c.data.mem (hp + 128 + 6) = repSlicesLen v1.encPolys := hm ▸ hsPoS
        have hs100' : m_pre (hp + 128 - 28) = v1.decPtsNeeded := by
          rw [show hp + 128 - 28 = hp + 100 by omega, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl100
        have hmem1 : (execs mid1 c).data.mem = m1 := by
          det_simp [m1, mid1, ldScr, stScr, ldSlotHi, sPtsSum, sPolSum, sEncL, hI.2.2.2.1, hm, hsPS', hsPoS', hu3, henc_eq]
        exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem1]; dsimp only [m1]; rw [Function.update_of_ne (by somega), hm]),
          hmem1, by det_simp [mid1, ldScr, stScr, ldSlotHi, sPtsSum, sPolSum, sEncL, hI.2.2.2.1, hm, hsPS', hsPoS', hs100']; rw [ite_eq_right (by omega)]⟩)
      (by simp [mid1, ldScr, stScr, ldSlotHi])
  have sU2 := u64FldLen_det (spec := spec) (M := M) (o + 33) hbU2 fp hp hpDyn q0 hp_cur v1.decPtsNeeded m_in m1 hw (lt_trans hdecNeed_lt (by decide))
  have dM2 : ∃ g, DetB (spec := spec) w M p (o + 49) 6
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m1 ∧ c.data.regs u3 = u64FldLen v1.decPtsNeeded) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m2 ∧ c1.data.regs xA = v1.decPolys) 6 :=
    v1LenStr hbM2
      (fun _ ⟨hI, _, _⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [mid2, stScr, ldSlotHi, sDecL, hI.2.2.2.1]; and_intros <;> fits_close)
      (fun c ⟨hI, hm, hu3⟩ => by
        have hs101' : m1 (hp + 128 - 27) = v1.decPolys := by
          rw [show hp + 128 - 27 = hp + 101 by omega, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl101
        have hmem2 : (execs mid2 c).data.mem = m2 := by det_simp [m2, mid2, stScr, ldSlotHi, sDecL, hI.2.2.2.1, hm, hu3]
        exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem2]; dsimp only [m2]; rw [Function.update_of_ne (by somega), hm]),
          hmem2, by det_simp [mid2, stScr, ldSlotHi, sDecL, hI.2.2.2.1, hm, hs101']; rw [ite_eq_right (by omega)]⟩)
      (by simp [mid2, stScr, ldSlotHi])
  have sU3 := u64FldLen_det (spec := spec) (M := M) (o + 55) hbU3 fp hp hpDyn q0 hp_cur v1.decPolys m_in m2 hw (lt_trans hdecPol_lt (by decide))
  have dTl : ∃ g, DetB (spec := spec) w M p (o + 71) 16
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m2 ∧ c.data.regs u3 = u64FldLen v1.decPolys) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hp + 128 + sEncL) = v1EncLen v1 ∧ c'.data.mem (hp + 128 + sDecL) = v1DecLen v1 ∧
        ∀ z, z ≠ hp + 128 + sEncL → z ≠ hp + 128 + sDecL → c'.data.mem z = m_pre z) 16 := by
    have hdec_eq : u64FldLen v1.decPtsNeeded + u64FldLen v1.decPolys + repSlicesLen v1.decPts + (v1.decIsComplete + v1.decIsComplete) = v1DecLen v1 := by unfold v1DecLen; omega
    have hsDL2 : m2 (hp + 128 + 11) = u64FldLen v1.decPtsNeeded := Function.update_self ..
    have hsDS2 : m2 (hp + 128 + 7) = repSlicesLen v1.decPts := by dsimp only [m2, m1]; simp (discharger := somega) only [Function.update_of_ne]; exact hsDS
    exact v1LenStr hbTl
      (fun _ ⟨hI, hm, hu3⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        have hs103' : m2 (hp + 128 - 25) = v1.decIsComplete := by
          rw [show hp + 128 - 25 = hp + 103 by omega, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl103
        det_simp [tail, ldScr, stScr, ldSlotHi, sDecL, sDecSum, hI.2.2.2.1, hm, hsDL2, hsDS2, hs103', hu3]; and_intros <;> fits_close)
      (fun c ⟨hI, hm, hu3⟩ => by
        have hs103' : m2 (hp + 128 - 25) = v1.decIsComplete := by
          rw [show hp + 128 - 25 = hp + 103 by omega, ← hm]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl103
        have hmem' : (execs tail c).data.mem = Function.update m2 (hp + 128 + sDecL) (v1DecLen v1) := by
          det_simp [tail, ldScr, stScr, ldSlotHi, sDecL, sDecSum, hI.2.2.2.1, hm, hsDL2, hsDS2, hs103', hu3, hdec_eq]
        exact ⟨outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem', Function.update_of_ne (by somega), hm]),
          by rw [hmem']; dsimp only [m2, m1]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem', Function.update_self],
          fun z h1 h2 => by rw [hmem']; dsimp only [m2, m1]; simp (discharger := somega) only [Function.update_of_ne]⟩)
      (by simp [tail, ldScr, stScr, ldSlotHi])
  have sL96 := lift_ex dL96
    (Pre' := fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre)
    (Post := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_pre ∧ c1.data.regs xA = v1.encIdx)
    (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hI, hmem, hxA, _⟩ => ⟨hI, hmem.trans hm, hxA.trans hsl96⟩)
  exact seq_ex (t := 260) sL96 (seq_ex sU1 (seq_ex dM1 (seq_ex sU2 (seq_ex dM2 (seq_ex sU3 dTl)))))

private theorem bytesUncondLen_mod64 (L : Nat) :
    (lebLen64 L + 1 + L % 2 ^ 64) % 2 ^ 64 = bytesUncondLen L % 2 ^ 64 := by
  have hlt : lebLen64 L + 1 < 2 ^ 64 := by
    have := leb_len_mod64 L; unfold lebLen64; omega
  unfold bytesUncondLen
  rw [show 1 + lebLen64 L + L = (lebLen64 L + 1) + L by omega]
  conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]

private def chkRawSum (v1 : FlatV1) (idx : Nat) : Nat :=
  (if 1 ≤ idx ∧ v1.ucPresent = 1 then bytesUncondLen (v1UcLen v1) else 0) +
  (if 2 ≤ idx ∧ v1.encPresent = 1 then bytesUncondLen (v1EncLen v1) else 0) +
  (if 3 ≤ idx ∧ v1.decPresent = 1 then bytesUncondLen (v1DecLen v1) else 0)

private def ChkLoopSt (v1 : FlatV1) (fp hp hpDyn q0 hp_cur : Nat)
    (m_in m_pre : Nat → Nat) (idx : Nat) (c : RAMCfg numRegs) : Prop :=
  idx ≤ 3 ∧ OutInv fp hp hpDyn q0 m_in hp_cur c ∧
  c.data.regs u2 = idx ∧ c.data.regs u4 = 3 ∧
  c.data.mem (hp + 128 + sCur) = idx ∧
  c.data.mem (hp + 128 + sChkL) = chkRawSum v1 idx % 2 ^ 64 ∧
  c.data.mem (hp + 128 + sTmp0) = v1.ucPresent ∧
  c.data.mem (hp + 128 + sTmp1) = v1.encPresent ∧
  c.data.mem (hp + 128 + sTmp2) = v1.decPresent ∧
  ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sChkL →
    z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 →
    c.data.mem z = m_pre z

private theorem calcChkBody_det (o : Nat) (hbBC : BlockAt p (o + 28) (calcChkBody (o + 28)))
    (v1 : FlatV1) (fp hp hpDyn q0 hp_cur idx : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hidx_lt : idx < 3)
    (hucP : v1.ucPresent ≤ 1) (hencP : v1.encPresent ≤ 1) (hdecP : v1.decPresent ≤ 1)
    (hsUL : m_pre (hp + 128 + sUcL) = v1UcLen v1)
    (hsEL : m_pre (hp + 128 + sEncL) = v1EncLen v1)
    (hsDL : m_pre (hp + 128 + sDecL) = v1DecLen v1)
    (hfh : Fits w hp_cur) :
    ∃ gB, DetB (spec := spec) w M p (o + 28) 77
      (ChkLoopSt v1 fp hp hpDyn q0 hp_cur m_in m_pre idx) gB
      (fun _ c' => ChkLoopSt v1 fp hp hpDyn q0 hp_cur m_in m_pre (idx + 1) c') 133 := by
  let pres3 : List Nat := [v1.ucPresent, v1.encPresent, v1.decPresent]
  let len3 : List Nat := [v1UcLen v1, v1EncLen v1, v1DecLen v1]
  let bCPre : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++
    [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5, .const u1 0]
  let bCElse : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++
    [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5] +++
    mask64XACode +++ [.copy xE xA] +++ lebLenCode (o + 51) +++
    [.const u4 1, .bin .add xA u3 u4, .copy xS xE] +++ addMod64Code (o + 64) +++
    [.copy xS xA] +++ ldScr sChkL xA +++ addMod64Code (o + 80) +++ stScr sChkL xA
  let bCInc : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 3]
  have hbBCR : BlockAt p (o + 28)
      (bCPre ++ (iteCode (.eq xA u1) bCElse [] (o + 36) ++ bCInc)) := by
    have hEq : calcChkBody (o + 28) =
        bCPre ++ (iteCode (.eq xA u1) bCElse [] (o + 36) ++ bCInc) := by
      simp only [calcChkBody, bCPre, bCElse, bCInc, List.append_assoc,
        show o + 28 + 23 = o + 51 by omega, show o + 28 + 36 = o + 64 by omega,
        show o + 28 + 52 = o + 80 by omega, show o + 28 + 8 = o + 36 by omega]
    exact hEq ▸ hbBC
  obtain ⟨hbCPr, rc1⟩ := blk_split (oB := o + 36) hbBCR
    (ho := by simp only [bCPre, List.length_append, List.length_cons, List.length_nil,
      ldScr_length])
  obtain ⟨hbCIte, hbCInc⟩ := blk_split (oB := o + 96) rc1
    (ho := by simp only [bCElse, List.length_append, List.length_cons, List.length_nil,
      iteCode_length, ldScr_length, mask64XACode_length,
      lebLenCode_length, addMod64Code_length, stScr_length])
  clear hbBC hbBCR rc1
  refine detParamWit (fun c => c.data.mem) fun m_i ⟨cw, ⟨_, _, _, _, hsC_i, hsChk_i, hsT0_i, hsT1_i, hsT2_i, hk_i⟩, hmw⟩ => ?_
  rw [hmw] at hsC_i hsChk_i hsT0_i hsT1_i hsT2_i hk_i
  let pi := pres3[idx]'(by simp [pres3]; omega); let Li := len3[idx]'(by simp [len3]; omega)
  have hpi01 : pi ≤ 1 := by dsimp only [pres3, pi]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> first | simpa using hucP | simpa using hencP | simpa using hdecP
  have hpi_mem : m_i (hp + 128 + (13 + idx)) = pi := by
    dsimp only [pres3, pi]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> first | simpa using hsT0_i | simpa using hsT1_i | simpa using hsT2_i
  have hLi_mem : m_i (hp + 128 + (9 + idx)) = Li := by
    rw [hk_i _ (by somega) (by somega) (by somega) (by somega) (by somega)]; dsimp only [len3, Li]
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> first | simpa using hsUL | simpa using hsEL | simpa using hsDL
  have d1 : ∃ g, DetB (spec := spec) w M p (o + 28) 8
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = pi ∧ c1.data.regs u1 = 0) 8 := by
    have hpi' : m_i (hp + 128 + (13 + idx)) = pi := hpi_mem; have hsC' : m_i (hp + 128 + 1) = idx := hsC_i
    det_blk hbCPr [bCPre, ldScr, sCur, sTmp0, hsC', hpi'] unfolding [OutInv]
  let m_mid := Function.update m_i (hp + 128 + sChkL) (chkRawSum v1 (idx + 1) % 2 ^ 64)
  have s2Ite : ∃ g, DetB (spec := spec) w M p (o + 36) 60
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = pi ∧ c1.data.regs u1 = 0) g
      (fun _ c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_mid) 116 := by
    rcases (show pi = 0 ∨ pi = 1 by omega) with hpi0 | hpi1
    · have hsum_same : chkRawSum v1 (idx + 1) = chkRawSum v1 idx := by
        unfold chkRawSum; dsimp only [pres3, pi] at hpi0
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpi0; simp [hpi0])
      have hm_mid_eq : m_mid = m_i := funext fun z => by
        dsimp only [m_mid]; by_cases hz : z = hp + 128 + sChkL
        · subst hz; rw [Function.update_self, hsum_same, hsChk_i]
        · exact Function.update_of_ne hz _ _
      exact detMonoEx (iteTrueNil (L := 60) hbCIte (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hpi0])
        (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm.trans hm_mid_eq.symm⟩)
        (hL := by simp [bCElse, ldScr_length, mask64XACode_length, addMod64Code_length, stScr_length]))
        (fun _ h => h) (fun _ _ _ h => h)
    · have hsum_step : (chkRawSum v1 idx % 2 ^ 64 + bytesUncondLen Li % 2 ^ 64) % 2 ^ 64 = chkRawSum v1 (idx + 1) % 2 ^ 64 := by
        rw [← Nat.add_mod]; congr 1; unfold chkRawSum; dsimp only [len3, Li]; dsimp only [pres3, pi] at hpi1
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpi1; simp [hpi1])
      have hbER : BlockAt p (o + 37) ((ldScr sCur u2 +++ [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5]) +++
           (mask64XACode +++ ([.copy xE xA] +++ (lebLenCode (o + 51) +++ ([.const u4 1, .bin .add xA u3 u4, .copy xS xE] +++
            (addMod64Code (o + 64) ++ (([.copy xS xA] +++ ldScr sChkL xA) +++ (addMod64Code (o + 80) +++ stScr sChkL xA)))))))) := by
        simpa only [bCElse, List.append_assoc] using ite_else_blk (o' := o + 37) hbCIte
      obtain ⟨hbE1, e1⟩ := blk_split (oB := o + 44) hbER (ho := by simp [ldScr_length])
      obtain ⟨hbE2, e2⟩ := blk_split (oB := o + 50) e1; obtain ⟨hbE3, e3⟩ := blk_split (oB := o + 51) e2
      obtain ⟨hbE4, e4⟩ := blk_split (oB := o + 61) e3; obtain ⟨hbE5, e5⟩ := blk_split (oB := o + 64) e4
      obtain ⟨hbE6, e6⟩ := blk_split (oB := o + 76) e5; obtain ⟨hbE7, e7⟩ := blk_split (oB := o + 80) e6 (ho := by simp [ldScr_length])
      obtain ⟨hbE8, hbE9⟩ := blk_split (oB := o + 92) e7
      have dE1 : ∃ g, DetB (spec := spec) w M p (o + 37) 7 (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i) g
          (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = Li) 7 := by
        have hsC' : m_i (hp + 128 + 1) = idx := hsC_i; det_blk hbE1 [ldScr, sCur, sUcL, hsC', hLi_mem] unfolding [OutInv]
      have sE2 := lift_ex (mask64XA_det (spec := spec) (M := M) (o + 44) hbE2 fp hp hpDyn q0 hp_cur Li m_in hw)
        (Pre' := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = Li)
        (Post := fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_i ∧ c2.data.regs xA = Li % 2 ^ 64)
        (fun _ ⟨hI, _, hxA⟩ => ⟨hI, hxA⟩) (fun _ _ ⟨_, hm, _⟩ ⟨hI, hmem, hxA, _⟩ => ⟨hI, hmem.trans hm, hxA⟩)
      have dE3 : ∃ g, DetB (spec := spec) w M p (o + 50) 1 (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i ∧ c.data.regs xA = Li % 2 ^ 64) g
          (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = Li % 2 ^ 64 ∧ c1.data.regs xE = Li % 2 ^ 64) 1 := by
        det_blk hbE3 [] unfolding [OutInv]
      obtain ⟨_, dE4⟩ := lebLen_outInv_det (spec := spec) (M := M) (o + 51) hbE4 fp hp hpDyn q0 hp_cur (Li % 2 ^ 64) m_in m_i hw (Nat.mod_lt _ (by decide))
      have sE4 := lift_ex dE4
        (Pre' := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = Li % 2 ^ 64 ∧ c1.data.regs xE = Li % 2 ^ 64)
        (Post := fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_i ∧ c2.data.regs u3 = lebLen64 Li ∧ c2.data.regs xE = Li % 2 ^ 64)
        (fun _ ⟨hI, hm, hxA, _⟩ => ⟨hI, hm, hxA⟩) (fun _ _ ⟨_, _, _, hxE⟩ ⟨hI, hm, hu3, hkr⟩ => ⟨hI, hm, hu3, (hkr xE (by decide) (by decide)).trans hxE⟩)
      have hll_lt : lebLen64 Li + 1 < 2 ^ 64 := by have := leb_len_mod64 Li; unfold lebLen64; omega
      have dE5 : ∃ g, DetB (spec := spec) w M p (o + 61) 3 (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i ∧ c.data.regs u3 = lebLen64 Li ∧ c.data.regs xE = Li % 2 ^ 64) g
          (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = lebLen64 Li + 1 ∧ c1.data.regs xS = Li % 2 ^ 64) 3 := by
        det_blk hbE5 [] unfolding [OutInv]
      have sE6 := addMod64_det (spec := spec) (M := M) (o + 64) hbE6 fp hp hpDyn q0 hp_cur (lebLen64 Li + 1) (Li % 2 ^ 64) m_in m_i hw hll_lt (Nat.mod_lt _ (by decide))
      have dE7 : ∃ g, DetB (spec := spec) w M p (o + 76) 4 (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_i ∧ c.data.regs xA = (lebLen64 Li + 1 + Li % 2 ^ 64) % 2 ^ 64) g
          (fun _ c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = chkRawSum v1 idx % 2 ^ 64 ∧ c1.data.regs xS = bytesUncondLen Li % 2 ^ 64) 4 := by
        have hmod_bu := bytesUncondLen_mod64 Li; det_blk hbE7 [ldScr, sChkL, hsChk_i, hmod_bu] unfolding [OutInv]
      have sE8 := addMod64_det (spec := spec) (M := M) (o + 80) hbE8 fp hp hpDyn q0 hp_cur (chkRawSum v1 idx % 2 ^ 64) (bytesUncondLen Li % 2 ^ 64) m_in m_i hw (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have sE9 := lift_ex (stScr_det (spec := spec) (M := M) (o + 92) sChkL xA hbE9 fp hp hpDyn q0 hp_cur m_in hw (by decide) (by decide) hfh)
        (Pre' := fun c1 => OutInv fp hp hpDyn q0 m_in hp_cur c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = (chkRawSum v1 idx % 2 ^ 64 + bytesUncondLen Li % 2 ^ 64) % 2 ^ 64)
        (Post := fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_mid)
        (fun _ h => h.1) (fun _ _ ⟨_, hm, hxA⟩ ⟨hI, hmem, _⟩ => ⟨hI, by rw [hmem, hm, hxA, hsum_step]⟩)
      exact detMonoEx (iteFalse (L := 60) hbCIte (fun c pc' ⟨hI, hm⟩ => ⟨outInv_goto c pc' hI, hm⟩)
        (seq_ex dE1 (seq_ex sE2 (seq_ex dE3 (seq_ex sE4 (seq_ex dE5 (seq_ex sE6 (seq_ex dE7 (seq_ex sE8 sE9))))))))
        (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hpi1]) (fun _ _ ⟨hI, hm, _, _⟩ => ⟨hI, hm⟩)
        (hle := by simp [bCElse, ldScr_length, mask64XACode_length, addMod64Code_length, stScr_length])
        (hL := by simp [bCElse, ldScr_length, mask64XACode_length, addMod64Code_length, stScr_length]))
        (fun _ h => h) (fun _ _ _ h => h)
  have d3Inc : ∃ g, DetB (spec := spec) w M p (o + 96) 9
      (fun c2 => OutInv fp hp hpDyn q0 m_in hp_cur c2 ∧ c2.data.mem = m_mid) g
      (fun _ c' => ChkLoopSt v1 fp hp hpDyn q0 hp_cur m_in m_pre (idx + 1) c') 9 := by
    have hsC_mid : m_mid (hp + 128 + 1) = idx := by dsimp only [m_mid]; rw [Function.update_of_ne (scr_ne hp _ _)]; exact hsC_i
    exact v1LenStr hbCInc
      (fun _ ⟨hI, hm⟩ => by
        have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [bCInc, ldScr, stScr, sCur, hI.2.2.2.1, hm, hsC_mid]; and_intros <;> fits_close)
      (fun c2 ⟨hI, hm⟩ => by
        have hmem' : (execs bCInc c2).data.mem = Function.update m_mid (hp + 128 + sCur) (idx + 1) := by
          det_simp [bCInc, ldScr, stScr, sCur, hI.2.2.2.1, hm, hsC_mid]
        exact ⟨by omega, outInv_of_scr_keep hI (by decide) (fun z hnot => by rw [hmem', Function.update_of_ne (by somega), hm]),
          by det_simp [bCInc, ldScr, stScr, sCur, hI.2.2.2.1, hm, hsC_mid], by det_simp [bCInc, ldScr, stScr],
          by rw [hmem', Function.update_self],
          by rw [hmem', Function.update_of_ne (scr_ne hp _ _)]; exact Function.update_self ..,
          by rw [hmem']; dsimp only [m_mid]; simp (discharger := somega) only [Function.update_of_ne]; exact hsT0_i,
          by rw [hmem']; dsimp only [m_mid]; simp (discharger := somega) only [Function.update_of_ne]; exact hsT1_i,
          by rw [hmem']; dsimp only [m_mid]; simp (discharger := somega) only [Function.update_of_ne]; exact hsT2_i,
          fun z h1 h2 h3 h4 h5 => by rw [hmem']; dsimp only [m_mid]; simp (discharger := somega) only [Function.update_of_ne]; exact hk_i z h1 h2 h3 h4 h5⟩)
      (by simp [bCInc, ldScr, stScr])
  exact seq_ex (t := 133) (detMonoEx d1 (fun _ ⟨⟨_, hI, _⟩, hm⟩ => ⟨hI, hm⟩) (fun _ _ _ h => h)) (seq_ex s2Ite d3Inc)

theorem calcChkLen_det (o : Nat) (hb : BlockAt p o (calcChkLenCode o))
    (bs : Bytes) (v1 : FlatV1) (fp hp hpDyn q0 hp_cur : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hv1V : v1.Valid bs.length)
    (hsl82 : m_in (hp + 82) = v1.ucPresent)
    (hsl95 : m_in (hp + 95) = v1.encPresent)
    (hsl99 : m_in (hp + 99) = v1.decPresent)
    (hsUL : m_pre (hp + 128 + sUcL) = v1UcLen v1)
    (hsEL : m_pre (hp + 128 + sEncL) = v1EncLen v1)
    (hsDL : m_pre (hp + 128 + sDecL) = v1DecLen v1)
    (hfh : Fits w hp_cur) :
    ∃ g, DetB (spec := spec) w M p o 106
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem (hp + 128 + sChkL) = (v1ChunkedRaw v1 bs).length % 2 ^ 64 ∧
        ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sChkL →
          z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 →
          c'.data.mem z = m_pre z)
      440 := by
  have ⟨_, _, _, hucP, _, _, _, _, _, _, _, _, _, _,
    hencP, _, _, _, _, hdecP, _⟩ := hv1V
  obtain ⟨_, hU_eq, hE_eq, hD_eq, _, _, _, _⟩ := v1_lengths_eq hv1V
  let cPre : List (RAMInstr numRegs) :=
    [.const u1 0] +++ stScr sChkL u1 +++
    ldSlotHi 82 u1 +++ stScr sTmp0 u1 +++
    ldSlotHi 95 u1 +++ stScr sTmp1 u1 +++
    ldSlotHi 99 u1 +++ stScr sTmp2 u1 +++
    [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3]
  have hbR : BlockAt p o (cPre ++ calcChkLoop (o + 27)) := by
    simpa only [calcChkLenCode, cPre, List.append_assoc] using hb
  obtain ⟨hbPre, hbLoop⟩ := blk_split (oB := o + 27) hbR
    (ho := by simp only [cPre, List.length_append, List.length_cons, List.length_nil,
      stScr_length, ldSlotHi_length])
  have hchk3_eq : chkRawSum v1 3 = (v1ChunkedRaw v1 bs).length := by
    unfold v1ChunkedRaw chkRawSum
    simp only [List.length_append]
    have h1 : (if v1.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v1 bs) else []).length =
        if 1 ≤ 3 ∧ v1.ucPresent = 1 then bytesUncondLen (v1UcLen v1) else 0 := by
      by_cases h : v1.ucPresent = 1
      · simp only [h, ↓reduceIte, Nat.reduceLeDiff, true_and, encSubMsg_length]; rw [hU_eq]
      · simp [h]
    have h2 : (if v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v1 bs) else []).length =
        if 2 ≤ 3 ∧ v1.encPresent = 1 then bytesUncondLen (v1EncLen v1) else 0 := by
      by_cases h : v1.encPresent = 1
      · simp only [h, ↓reduceIte, Nat.reduceLeDiff, true_and, encSubMsg_length]; rw [hE_eq]
      · simp [h]
    have h3 : (if v1.decPresent = 1 then
        encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)) (v1DecRaw v1 bs) else []).length =
        if 3 ≤ 3 ∧ v1.decPresent = 1 then bytesUncondLen (v1DecLen v1) else 0 := by
      by_cases h : v1.decPresent = 1
      · simp only [h, ↓reduceIte, le_rfl, true_and, encSubMsg_length]; rw [hD_eq]
      · simp [h]
    rw [h1, h2, h3]
  have dPre : DetB (spec := spec) w M p o 27
      (fun c => OutInv fp hp hpDyn q0 m_in hp_cur c ∧ c.data.mem = m_pre)
      (execs cPre) (fun _ c1 => ChkLoopSt v1 fp hp hpDyn q0 hp_cur m_in m_pre 0 c1) 27 := by
    refine (det_straight_len cPre o 27 hbPre (by simp [cPre, stScr, ldSlotHi])).mono'
      (fun c ⟨hI, _⟩ => by
        have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
        det_simp [cPre, stScr, ldSlotHi, sChkL, sTmp0, sTmp1, sTmp2, sCur, hxF]; and_intros <;> fits_close)
      (fun c _ ⟨hI, hm⟩ _ => by
        have hxF := hI.2.2.2.1; have hlo := hI.2.2.2.2.2.2.2.2.2.1
        have hs82' : m_pre (hp + 128 - 46) = v1.ucPresent := by
          rw [show hp + 128 - 46 = hp + 82 by omega, ← hm]; exact (hlo _ (by omega)).trans hsl82
        have hs95' : m_pre (hp + 128 - 33) = v1.encPresent := by
          rw [show hp + 128 - 33 = hp + 95 by omega, ← hm]; exact (hlo _ (by omega)).trans hsl95
        have hs99' : m_pre (hp + 128 - 29) = v1.decPresent := by
          rw [show hp + 128 - 29 = hp + 99 by omega, ← hm]; exact (hlo _ (by omega)).trans hsl99
        have hmem1 : (execs cPre c).data.mem =
            Function.update (Function.update (Function.update (Function.update
              (Function.update m_pre (hp + 128 + 12) 0) (hp + 128 + 13) v1.ucPresent)
              (hp + 128 + 14) v1.encPresent) (hp + 128 + 15) v1.decPresent) (hp + 128 + 1) 0 := by
          det_simp [cPre, stScr, ldSlotHi, sChkL, sTmp0, sTmp1, sTmp2, sCur, hxF, hm]
          simp (discharger := somega) only [ite_eq_right, hs82', hs95', hs99']
        exact ⟨by decide,
          outInv_of_scr_keep hI (by decide) (fun z hnot => by
            rw [hmem1]; simp (discharger := somega) only [Function.update_of_ne, hm]),
          by det_simp [cPre, stScr, ldSlotHi], by det_simp [cPre, stScr, ldSlotHi],
          by rw [hmem1]; exact Function.update_self ..,
          by rw [hmem1]; unfold chkRawSum; simp (discharger := somega) only [Function.update_of_ne, Function.update_self]; simp,
          by rw [hmem1]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem1]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
          by rw [hmem1]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self],
          fun z h1 h2 h3 h4 h5 => by rw [hmem1]; simp (discharger := somega) only [Function.update_of_ne]⟩) le_rfl
  obtain ⟨hbrC, hbBC, hjmpC⟩ := loopParts 77 (by simpa [calcChkLoop, show o + 27 + 79 = o + 27 + 77 + 2 by omega] using hbLoop)
  have hWhC := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := o + 27) (lb := 77)
    (.eq u2 u4) (ChkLoopSt v1 fp hp hpDyn q0 hp_cur m_in m_pre)
    (fun idx => 3 - idx) (fun idx => 135 * (3 - idx) + 1) hbrC hjmpC
    (fun _ _ _ h => h)
    (fun idx hm0 => ⟨by omega, fun c _ ⟨hle, _, hu2, hu4, _⟩ => by
      have : idx = 3 := by omega
      simp [condHolds, hu2, hu4, this]⟩)
    (fun idx hpos => ?_)
    0
  · obtain ⟨idx_end, hend0, gL, hgL⟩ := hWhC
    exact seq_ex (t := 440) ⟨execs cPre, dPre⟩
      (lift_ex hgL (fun _ h => h)
        (fun _ _ _ ⟨hle, hI, _, _, _, hsC, _, _, _, hk⟩ => by
          have heq : idx_end = 3 := by omega
          subst heq
          exact ⟨hI, hsC.trans (congrArg (· % 2 ^ 64) hchk3_eq), hk⟩))
      (ht := by decide)
  · have hidx_lt : idx < 3 := by omega
    obtain ⟨gB, hgB⟩ := calcChkBody_det (spec := spec) (M := M) o hbBC v1 fp hp hpDyn q0 hp_cur
      idx m_in m_pre hw hidx_lt hucP hencP hdecP hsUL hsEL hsDL hfh
    exact ⟨fun c _ ⟨_, _, hu2, hu4, _⟩ => by
        simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega,
      idx + 1, 133, gB, by omega, by omega, hgB⟩



end Det

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len
