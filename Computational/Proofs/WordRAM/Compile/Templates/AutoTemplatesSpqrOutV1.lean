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
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Stage 1 (`buildOptV1_det`) proof module for `Templates/SpqrStateSplitOut`

Shard-internal helper module isolating the Stage 1 (`V1State.encodeRaw.take 64000`) Word-RAM
proofs (`revAll3`, length pass, `V1OutSt` emitter, and `buildOptV1_det`) from `SpqrStateSplitOut`
to keep per-file compile time well within Policy A' limits.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1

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


open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1Len (leb_of_lt128 leb_eq_esr leb_pos lebLen64 bytesUncondLen repSlicesLen encRepSlices sliceRef_bytes_length sliceRef_bytes_take encBytesUncond_length sRem sCur sPtsFwd sPolFwd sDecFwd sPtsSum sPolSum sDecSum sAuthL sUcL sEncL sDecL sChkL sTmp0 sTmp1 sTmp2 sTmp3 sTmp4 sDirPtr sDirCtr sDirNxt sEntHdr sEntTl sEntCnt sEntRem sCurPos sLnkHdr sLnkTl sLnkIdx sSide sSndOpt sRes ldScr stScr ldSlotHi ldSlotLo mask64XACode revSlowInner revSlowCode revNodeBody revAndSumLoop rev3Body rev3Loop revAll3Code u64FldLenCode bytesFldLenCode add5BytesLenBody add5BytesLenLoop calcAuthAndUcLenCode calcEncDecLenCode calcChkBody calcChkLoop calcChkLenCode openV1OutCode closeBytesBlobCode emitCByteWriteArm emitCByteReg emitCLit emitCVarStep emitCVarBody emitCVarLoop emitCVar emitCU64RegTag emitCSubHdr emitCFramedPrep emitCFramedBytes emitCSliceUncond emitUc5BytesBody emitUc5BytesLoop emitV1OuterHdr emitV1UcCode repActiveProbe emitCRepBody emitCRepLoop emitCRepSlices loadDecKeyByte emitPhaseScBody emitPhaseScLoop emitPhaseRepBody emitPhaseRepLoop emitEncDecPhaseBody emitEncDecPhaseLoop emitV1EncDecCode v1NonZeroArm v1EmptyArm v1NoneArm buildOptV1Code ldScr_length stScr_length ldSlotHi_length ldSlotLo_length mask64XACode_length addMod64Code_length revAll3Code_length calcAuthAndUcLenCode_length calcEncDecLenCode_length calcChkLenCode_length openV1OutCode_length closeBytesBlobCode_length emitCByteReg_length emitCLit_length emitCVarBody_length emitCVar_length emitCU64RegTag_length emitCSubHdr_length emitCFramedBytes_length emitCSliceUncond_length emitUc5BytesBody_length emitUc5BytesLoop_length emitV1OuterHdr_length emitV1UcCode_length repActiveProbe_length emitCRepBody_length emitCRepSlices_length loadDecKeyByte_length emitPhaseScBody_length emitPhaseScLoop_length emitPhaseRepBody_length emitPhaseRepLoop_length emitEncDecPhaseBody_length emitEncDecPhaseLoop_length emitV1EncDecCode_length v1NonZeroArm_length v1EmptyArm_length v1NoneArm_length blk_split seq_ex lift_ex det_param_ex scr_ne det_straight_len sb_slice_eq bytes_repr repr_some_mk OutInv outInv_goto BitRegs bitRegs_of_eq outInv_regOnly bitRegs_avoid outInv_of_upd outInv_of_keep ldScr_det sliceChain_mono lift_ex_t lebLenCode_length fits_rev_of_emit mask64XA_det det_while_ex revAll3_det v1AuthRaw v1AuthLen v1UcRaw v1UcLen v1EncRaw v1EncLen v1DecRaw v1DecLen v1ChunkedRaw v1_encodeRawBytes_eq v1_lengths_eq calcAuthAndUcLen_det calcEncDecLen_det calcChkLen_det)

local macro:65 a:term:65 " +++ " b:term:66 : term => `(($a : List (RAMInstr numRegs)) ++ ($b : List (RAMInstr numRegs)))

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

local syntax "⟪" term,+ "⟫" : term
local macro_rules
  | `(⟪ $x ⟫) => `($x)
  | `(⟪ $x, $xs,* ⟫) => `(And.intro $x ⟪ $xs,* ⟫)

local macro_rules
  | `(tactic| det_frame) => `(tactic| first
      | exact outInv_regOnly (by assumption) (by first | rfl | decide)
      | exact bitRegs_avoid (by assumption) (by first | rfl | decide))

local macro "somega" : tactic => `(tactic|
  ((try dsimp only [sRem, sCur, sPtsFwd, sPolFwd, sDecFwd, sPtsSum, sPolSum, sDecSum,
    sAuthL, sUcL, sEncL, sDecL, sChkL, sTmp0, sTmp1, sTmp2, sTmp3, sTmp4,
    sDirPtr, sDirCtr, sDirNxt, sEntHdr, sEntTl, sEntCnt, sEntRem, sCurPos,
    sLnkHdr, sLnkTl, sLnkIdx, sSide, sSndOpt, sRes] at *); omega))

/-! #### Stage 1c (Part 1): `V1Stream` & low-level clamped `64000`-byte emitters -/

private theorem frame_byte_testBit (b : BitVec 8) (t : Nat) (ht : t < 9) :
    (2 * b.toNat + 1).testBit t = (fl [b])[t]'(by rw [fl_length]; simp; exact ht) := by
  have heq : fl [b] = true :: BitCodec.encode b := by simp [fl_cons, fl_nil]
  simp only [heq]
  rcases t with _ | t'
  · rw [frame_testBit_zero]; rfl
  · rw [frame_testBit_succ, List.getElem_cons_succ]
    have ht8 : t' < 8 := by omega
    have hgd := Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_getD b t'
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [enc8_length]; exact ht8), Option.getD_some] at hgd
    rw [hgd, BitVec.getLsbD, Nat.testBit]

private def V1Stream (w fp hp hpDyn q0 : Nat) (m_in : Nat → Nat) (hp_rev : Nat)
    (xs : Bytes) (c : RAMCfg numRegs) : Prop :=
  let k := (xs.take 64000).length
  OutInv fp hp hpDyn q0 m_in hp_rev c ∧
  BitRegs w c ∧
  c.data.mem (hpDyn + 1) = hp_rev ∧
  c.data.mem hp_rev = hp_rev + 1 ∧
  c.data.regs xD = hp_rev + 2 ∧
  c.data.regs xP = 9 * k ∧
  c.data.mem (hp + 128) = 64000 - xs.length ∧
  (∀ i (hi : i < 9 * k), sb w c.data.mem (hp_rev + 2) i =
    (fl (xs.take 64000))[i]'(by rw [fl_length]; exact hi)) ∧
  c.data.mem (hp_rev + 2 + (9 * k) / w) < 2 ^ ((9 * k) % w)

private theorem v1Stream_goto {fp hp hpDyn q0 hp_rev : Nat} {m_in : Nat → Nat} {xs : Bytes}
    (c : RAMCfg numRegs) (pc' : Nat) (h : V1Stream w fp hp hpDyn q0 m_in hp_rev xs c) :
    V1Stream w fp hp hpDyn q0 m_in hp_rev xs (goto c pc') := h

private theorem v1Stream_regOnly {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_rev : Nat}
    {m_in : Nat → Nat} {xs : Bytes} {c : RAMCfg numRegs}
    (hV : V1Stream w fp hp hpDyn q0 m_in hp_rev xs c)
    (hR : RegOnlyAvoid [regFp, regHp, xF, xW, xMask, xB, xD, xP] code = true) :
    V1Stream w fp hp hpDyn q0 m_in hp_rev xs (execs code c) := by
  have ⟨hm, hregs⟩ := execs_regOnly [regFp, regHp, xF, xW, xMask, xB, xD, xP] code c hR
  obtain ⟨hI, hB, hd1, hr0, hxD, hxP, hsRem, hbits, hinv⟩ := hV
  exact ⟨outInv_of_keep hI (by rw [execs_queries]; exact hI.1)
      ((hregs regFp (by decide)).trans hI.2.1) ((hregs regHp (by decide)).trans hI.2.2.1)
      ((hregs xF (by decide)).trans hI.2.2.2.1) le_rfl (fun z _ => congrFun hm z),
    bitRegs_of_eq hB (hregs xW (by decide)) (hregs xMask (by decide)) (hregs xB (by decide)),
    (congrFun hm _).trans hd1, (congrFun hm _).trans hr0,
    (hregs xD (by decide)).trans hxD, (hregs xP (by decide)).trans hxP,
    (congrFun hm _).trans hsRem, by simpa only [hm] using hbits, by simpa only [hm] using hinv⟩

private theorem v1Stream_of_scr_keep {code : List (RAMInstr numRegs)} {fp hp hpDyn q0 hp_rev : Nat}
    {m_in : Nat → Nat} {xs : Bytes} {c : RAMCfg numRegs}
    (hV : V1Stream w fp hp hpDyn q0 m_in hp_rev xs c)
    (hA : AvoidRegs [regFp, regHp, xF, xW, xMask, xB, xD, xP] code = true)
    (hk : ∀ z, ¬(hp + 128 + 1 ≤ z ∧ z < hp + 128 + sRes) →
      (execs code c).data.mem z = c.data.mem z) :
    V1Stream w fp hp hpDyn q0 m_in hp_rev xs (execs code c) := by
  have hregs := execs_avoidRegs [regFp, regHp, xF, xW, xMask, xB, xD, xP] code c hA
  obtain ⟨hI, hB, hd1, hr0, hxD, hxP, hsRem, hbits, hinv⟩ := hV
  have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
  exact ⟨⟨by rw [execs_queries]; exact hI.1,
      (hregs regFp (by decide)).trans hI.2.1, (hregs regHp (by decide)).trans hI.2.2.1,
      (hregs xF (by decide)).trans hI.2.2.2.1, hhd, hcur,
      (hk _ (by unfold sRes; omega)).trans hI.2.2.2.2.2.2.1,
      (hk _ (by unfold sRes; omega)).trans hI.2.2.2.2.2.2.2.1,
      (hk _ (by unfold sRes; omega)).trans hI.2.2.2.2.2.2.2.2.1,
      fun z hz => (hk z (by omega)).trans (hI.2.2.2.2.2.2.2.2.2.1 z hz),
      fun z hz1 hz2 => (hk z (by unfold sRes; omega)).trans (hI.2.2.2.2.2.2.2.2.2.2 z hz1 hz2)⟩,
    bitRegs_of_eq hB (hregs xW (by decide)) (hregs xMask (by decide)) (hregs xB (by decide)),
    (hk _ (by unfold sRes; omega)).trans hd1, (hk _ (by unfold sRes; omega)).trans hr0,
    (hregs xD (by decide)).trans hxD, (hregs xP (by decide)).trans hxP,
    (hk _ (by omega)).trans hsRem,
    fun i hi => by
      unfold sb; rw [hk _ (by generalize i / w = q; unfold sRes; omega)]; exact hbits i hi,
    by rw [hk _ (by generalize (9 * (xs.take 64000).length) / w = q; unfold sRes; omega)]; exact hinv⟩

private theorem v1Stream_of_mem_eq {fp hp hpDyn q0 hp_rev : Nat} {m_in : Nat → Nat} {xs : Bytes}
    {c c' : RAMCfg numRegs} (hV : V1Stream w fp hp hpDyn q0 m_in hp_rev xs c)
    (hI : OutInv fp hp hpDyn q0 m_in hp_rev c') (hm : c'.data.mem = c.data.mem)
    (hW : c'.data.regs xW = c.data.regs xW) (hM : c'.data.regs xMask = c.data.regs xMask)
    (hB : c'.data.regs xB = c.data.regs xB) (hD : c'.data.regs xD = c.data.regs xD)
    (hP : c'.data.regs xP = c.data.regs xP) :
    V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' := by
  obtain ⟨_, hBr, hd1, hr0, hxD, hxP, hsR, hbits, hinv⟩ := hV
  exact ⟨hI, bitRegs_of_eq hBr hW hM hB, hm ▸ hd1, hm ▸ hr0, hD.trans hxD, hP.trans hxP,
    hm ▸ hsR, by simpa only [hm] using hbits, hm ▸ hinv⟩

local macro_rules
  | `(tactic| det_frame) => `(tactic| exact v1Stream_regOnly (by assumption) (by first | rfl | decide))

private abbrev V1Keep (hp hp_rev : Nat) (m_pre m : Nat → Nat) : Prop :=
  ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → m z = m_pre z

private theorem v1Str {code : List (RAMInstr numRegs)} {o len : Nat}
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o code)
    (hs : ∀ c, Pre c → SafeAll w code c) (hp : ∀ c, Pre c → Post (execs code c))
    (hlen : code.length = len := by simp [ldScr, stScr, ldSlotHi, ldSlotLo]) :
    ∃ g, DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') len :=
  ⟨execs code, (det_straight_len code o len hb hlen).mono' hs (fun c _ hc _ => hp c hc) le_rfl⟩

private theorem v1Stream_ldScr_det (sOff o : Nat) (hb : BlockAt p o (ldScr sOff xA))
    (fp hp hpDyn q0 hp_rev val : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hsOff_le : sOff ≤ 31) (hm_val : m_pre (hp + 128 + sOff) = val)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 3
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs xA = val) 3 :=
  lift_ex (ldScr_det (spec := spec) (M := M) o sOff xA hb fp hp hpDyn q0 hp_rev m_in
      hw hsOff_le ⟨by decide, by decide, by decide, by decide⟩ (fits_rev_of_emit hfh (by omega)))
    (fun _ ⟨hV, _⟩ => hV.1)
    (fun _ _ ⟨hV, hm⟩ ⟨hI, hmem, hxA, hr⟩ =>
      ⟨v1Stream_of_mem_eq hV hI hmem (hr xW (by decide) (by decide)) (hr xMask (by decide) (by decide))
        (hr xB (by decide) (by decide)) (hr xD (by decide) (by decide)) (hr xP (by decide) (by decide)),
       hmem.trans hm, hxA.trans (hm ▸ hm_val)⟩)

private theorem v1Stream_stConst_det (v o : Nat) (hb : BlockAt p o ([.const u2 v] +++ stScr sCur u2))
    (fp hp hpDyn q0 hp_rev : Nat) (m_in : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hv : v < 2 ^ 64) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    DetB (spec := spec) w M p o 4 (V1Stream w fp hp hpDyn q0 m_in hp_rev xs)
      (execs ([.const u2 v] +++ stScr sCur u2))
      (fun c c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧
        c'.data.regs u2 = v ∧ c'.data.mem = Function.update c.data.mem (hp + 128 + sCur) v) 4 :=
  (det_straight_len ([.const u2 v] +++ stScr sCur u2) o 4 hb rfl).mono'
    (fun c hV => by
      have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      det_simp [stScr, sCur, hV.1.2.2.2.1]
      exact ⟨fits_64 hw hv, fits_64 hw (by decide), fits_rev_of_emit hfh (by omega)⟩)
    (fun c _ hV _ => by
      have hmem : (execs ([.const u2 v] +++ stScr sCur u2) c).data.mem = Function.update c.data.mem (hp + 128 + sCur) v := by
        det_simp [stScr, sCur, hV.1.2.2.2.1]
      exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem, Function.update_of_ne (by somega)]),
        by det_simp [stScr], hmem⟩) le_rfl

private theorem v1Stream_incScr_det (s lim o : Nat)
    (hb : BlockAt p o (ldScr s u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr s u2 +++ [.const u4 lim]))
    (fp hp hpDyn q0 hp_rev idx : Nat) (m_in : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hs1 : 1 ≤ s) (hs2 : s < sRes) (hidx : idx < 2 ^ 64 - 1) (hlim : lim < 2 ^ 64)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    DetB (spec := spec) w M p o 9
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem (hp + 128 + s) = idx)
      (execs (ldScr s u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr s u2 +++ [.const u4 lim]))
      (fun c c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧
        c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = lim ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + s) (idx + 1)) 9 := by
  let code : List (RAMInstr numRegs) := ldScr s u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr s u2 +++ [.const u4 lim]
  have hAvoid : AvoidRegs [regFp, regHp, xF, xW, xMask, xB, xD, xP] code = true := by
    simp only [code, ldScr, stScr, List.append_assoc, List.cons_append, List.nil_append, AvoidRegs, AutoTemplatesCore.writesReg]; decide
  exact (det_straight_len code o 9 hb (by simp [code, ldScr, stScr])).mono'
    (fun c ⟨hV, hsM⟩ => by
      have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      det_simp [code, ldScr, stScr, hV.1.2.2.2.1, hsM]
      and_intros <;> first | (apply fits_64 hw; somega) | (apply fits_rev_of_emit hfh; somega))
    (fun c _ ⟨hV, hsM⟩ _ => by
      have hmem : (execs code c).data.mem = Function.update c.data.mem (hp + 128 + s) (idx + 1) := by
        det_simp [code, ldScr, stScr, hV.1.2.2.2.1, hsM]
      exact ⟨v1Stream_of_scr_keep hV hAvoid (fun z hnot => by rw [hmem, Function.update_of_ne (by somega)]),
        by det_simp [code, ldScr, stScr, hV.1.2.2.2.1, hsM], by det_simp [code, ldScr, stScr], hmem⟩) le_rfl

private theorem v1Stream_incScrLd_det (o : Nat)
    (hb : BlockAt p o (ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4))
    (fp hp hpDyn q0 hp_rev idx lim : Nat) (m_in : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hidx : idx < 2 ^ 64 - 1)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    DetB (spec := spec) w M p o 11
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧
        c.data.mem (hp + 128 + sTmp3) = idx ∧ c.data.mem (hp + 128 + sSide) = lim)
      (execs (ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4))
      (fun c c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧
        c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = lim ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + sTmp3) (idx + 1)) 11 := by
  let code : List (RAMInstr numRegs) := ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4
  exact (det_straight_len code o 11 hb (by simp [code, ldScr, stScr])).mono'
    (fun c ⟨hV, hsT, _⟩ => by
      have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      have hsT' : c.data.mem (hp + 128 + 16) = idx := hsT
      det_simp [code, ldScr, stScr, sTmp3, sSide, hV.1.2.2.2.1, hsT']
      and_intros <;> first | (apply fits_64 hw; somega) | (apply fits_rev_of_emit hfh; somega))
    (fun c _ ⟨hV, hsT, hsS⟩ _ => by
      have hsT' : c.data.mem (hp + 128 + 16) = idx := hsT
      have hsS' : c.data.mem (hp + 128 + 29) = lim := hsS
      have hmem : (execs code c).data.mem = Function.update c.data.mem (hp + 128 + sTmp3) (idx + 1) := by
        det_simp [code, ldScr, stScr, sTmp3, sSide, hV.1.2.2.2.1, hsT']
      exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem, Function.update_of_ne (by somega)]),
        by det_simp [code, ldScr, stScr, sTmp3, sSide, hV.1.2.2.2.1, hsT'],
        by det_simp [code, ldScr, stScr, sTmp3, sSide, hV.1.2.2.2.1, hsT']; rw [ite_eq_right (by omega)]; exact hsS',
        hmem⟩) le_rfl

private theorem openV1Out_det (o : Nat) (hb : BlockAt p o (openV1OutCode w))
    (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat) (hw : 64 ≤ w)
    (hfh : Fits w (hp_rev + 2)) :
    DetB (spec := spec) w M p o 25
      (fun c => OutInv fp hp hpDyn q0 m_in hp_rev c ∧ c.data.mem = m_pre)
      (execs (openV1OutCode w))
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c' ∧
        ∀ z, z < hp_rev → z ≠ hp + 128 → z ≠ hpDyn + 1 → c'.data.mem z = m_pre z)
      25 := by
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine (det_straight_len (openV1OutCode w) o 25 hb (by simp)).mono'
    (fun c ⟨hI, _⟩ => by
      have hhp := hI.2.2.1; have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1
      have hcur := hI.2.2.2.2.2.1; have hsR' : c.data.mem (hp + 128 + 31) = hpDyn := hI.2.2.2.2.2.2.1
      det_simp [openV1OutCode, ldScr, sRes, hhp, hxF, hsR']
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide),
        fits_mono hfh (by omega), fits_mono hfh (by omega), hfh, fits_64 hw (by decide),
        hwfit, fits_mono hwfit (Nat.sub_le _ _), shift_one_lt (by omega),
        fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1,
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide)⟩)
    (fun c _ ⟨hI, hm⟩ _ => by
      have hhp := hI.2.2.1; have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1
      have hcur := hI.2.2.2.2.2.1; have hsR' : m_pre (hp + 128 + 31) = hpDyn := hm ▸ hI.2.2.2.2.2.2.1
      have hmem' : (execs (openV1OutCode w) c).data.mem =
          Function.update (Function.update (Function.update
            (Function.update m_pre (hpDyn + 1) hp_rev) hp_rev (hp_rev + 1)) (hp_rev + 2) 0)
            (hp + 128) 64000 := by
        det_simp [openV1OutCode, ldScr, sRes, hhp, hxF, hm, hsR']
      have hk' : ∀ z, z < hp_rev → z ≠ hp + 128 → z ≠ hpDyn + 1 →
          (execs (openV1OutCode w) c).data.mem z = m_pre z := by
        intro z hz h1 h2; rw [hmem']; simp (discharger := omega) only [Function.update_of_ne]
      exact ⟨⟨outInv_of_upd hI (by rfl) (fun z hz => by
          rw [hk' z (by unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega)
            (by unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega)
            (by unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega), hm]),
        ⟨by det_simp [openV1OutCode, ldScr],
         by det_simp [openV1OutCode, ldScr]; exact shift_mask_full hw1,
         by det_simp [openV1OutCode, ldScr]⟩,
        by rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
        by rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
        by det_simp [openV1OutCode, ldScr, hhp], by det_simp [openV1OutCode, ldScr],
        by rw [hmem']; exact Function.update_self ..,
        fun i hi => by simp at hi,
        by simp only [List.take_nil, List.length_nil, Nat.mul_zero, Nat.zero_div, Nat.zero_mod,
             Nat.add_zero, Nat.pow_zero]
           rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; decide⟩,
        hk'⟩) le_rfl

private theorem emitCByteReg_det (o : Nat) (hb : BlockAt p o (emitCByteReg o))
    (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes) (b : BitVec 8)
    (hw : 64 ≤ w) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 25
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xE = b.toNat) g
      (fun c c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [b]) c' ∧
        c'.data.regs xA = c.data.regs xA ∧
        c'.data.regs xS = c.data.regs xS ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      25 := by
  have hw0 : 0 < w := by omega
  refine det_param (Pre := fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧
      c.data.mem = m_pre ∧ c.data.regs xE = b.toNat)
    (fun c => (c.data.regs xA, c.data.regs xS))
    (fun ⟨vA, vS⟩ c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
      c.data.regs xE = b.toNat ∧ c.data.regs xA = vA ∧ c.data.regs xS = vS)
    (fun c c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [b]) c' ∧
      c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
      ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
    (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2, rfl, rfl⟩)
    (fun ⟨vA, vS⟩ => ?_)
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 2) hb
  let rem0 := 64000 - xs.length
  have dPre : DetB (spec := spec) w M p o 2
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xE = b.toNat ∧ c.data.regs xA = vA ∧ c.data.regs xS = vS)
      (execs [.load u1 xF, .const u4 0])
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xE = b.toNat ∧ c1.data.regs xA = vA ∧ c1.data.regs xS = vS ∧
        c1.data.regs u1 = rem0 ∧ c1.data.regs u4 = 0) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hbPre).mono'
      (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
      (fun c _ ⟨hV, hm, hxE, hxA, hxS⟩ _ =>
        ⟨v1Stream_regOnly hV (by rfl), hm, by det_simp [hxE], by det_simp [hxA], by det_simp [hxS],
         by det_simp [rem0, hV.1.2.2.2.1, hV.2.2.2.2.2.2.1], by det_simp []⟩) le_rfl
  by_cases hrem0 : rem0 = 0
  · have hge : 64000 ≤ xs.length := by dsimp only [rem0] at hrem0; omega
    have htk_eq : (xs ++ [b]).take 64000 = xs.take 64000 := by
      rw [List.take_append, show 64000 - xs.length = 0 by omega, List.take_zero, List.append_nil]
    have hrem_next : 64000 - (xs ++ [b]).length = 64000 - xs.length := by simp; omega
    have hAll : ∃ g, DetB (spec := spec) w M p o 25
        (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
          c.data.regs xE = b.toNat ∧ c.data.regs xA = vA ∧ c.data.regs xS = vS) g
        (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [b]) c' ∧
          c'.data.regs xA = vA ∧ c'.data.regs xS = vS ∧
          ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 25 :=
      seq_ex (t := 25) ⟨execs _, dPre⟩ (iteTrueNil (L := 23) hbIte
        (fun c _ ⟨_, _, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4, hrem0])
        (fun _ _ ⟨⟨hI, hB, hd1, hr0, hxD, hxP, hsR, hbits, hinv⟩, hm, _, hxA, hxS, _, _⟩ =>
          ⟨⟨hI, hB, hd1, hr0, hxD, by rw [htk_eq]; exact hxP,
            by rw [hrem_next]; exact hsR,
            fun i hi => by simp only [htk_eq] at hi ⊢; exact hbits i hi,
            by rw [htk_eq]; exact hinv⟩, hxA, hxS, fun z _ _ => congrFun hm z⟩))
    obtain ⟨gAll, dAll⟩ := hAll
    exact ⟨gAll, dAll.mono' (fun _ h => h)
      (fun _ _ ⟨_, _, _, hxA0, hxS0⟩ ⟨hV, hxA, hxS, hk⟩ _ =>
        ⟨hV, hxA.trans hxA0.symm, hxS.trans hxS0.symm, hk⟩) le_rfl⟩
  · have hlt64 : xs.length < 64000 := by dsimp only [rem0] at hrem0; omega
    have htk0 : xs.take 64000 = xs := List.take_of_length_le (by omega)
    have htk1 : (xs ++ [b]).take 64000 = xs ++ [b] := List.take_of_length_le (by simp; omega)
    have hbER : BlockAt p (o + 3)
        ([.const u4 1, .bin .sub u1 u1 u4, .store xF u1,
          .bin .add u3 xE xE, .bin .add u3 u3 u4] ++
         (wrCode +++ [.const u5 9, .bin .add xP xP u5])) := by
      simpa only [emitCByteWriteArm, List.append_assoc] using ite_else_blk (o' := o + 3) hbIte
    obtain ⟨hbWPr, rW⟩ := blk_split (oB := o + 8) hbER
    obtain ⟨hbWr, hbWPo⟩ := blk_split (oB := o + 22) rW
    let P0 := 9 * xs.length
    have hP0_eq : 9 * (xs.take 64000).length = P0 := by rw [htk0]
    let g_val := 2 * b.toNat + 1
    have hg_lt : g_val < 2 ^ 9 := frame_lt b.toNat b.isLt
    let m1 := Function.update m_pre (hp + 128) (rem0 - 1)
    by_cases hMP : m_pre (hpDyn + 1) = hp_rev ∧ m_pre hp_rev = hp_rev + 1 ∧
        (∀ i (hi : i < 9 * (xs.take 64000).length), sb w m_pre (hp_rev + 2) i =
          (fl (xs.take 64000))[i]'(by rw [fl_length]; exact hi)) ∧
        m_pre (hp_rev + 2 + P0 / w) < 2 ^ (P0 % w) ∧
        hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_rev
    swap
    · exact detVacEx fun _ ⟨⟨hI, _, hd1, hr0, _, _, _, hbits, hinv⟩, hm, _⟩ => by
        rw [hP0_eq] at hinv; subst hm
        exact hMP ⟨hd1, hr0, hbits, hinv, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
    obtain ⟨hd1_p, hr0_p, hbits_p, hinv_p, hhd_p, hcur_p⟩ := hMP
    have hinv_m1 : m1 (hp_rev + 2 + P0 / w) < 2 ^ (P0 % w) := by
      dsimp only [m1]; rw [Function.update_of_ne (by generalize P0 / w = q; omega)]; exact hinv_p
    have dWPr : DetB (spec := spec) w M p (o + 3) 5
        (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pre ∧
          c1.data.regs xE = b.toNat ∧ c1.data.regs xA = vA ∧ c1.data.regs xS = vS ∧
          c1.data.regs u1 = rem0)
        (execs [.const u4 1, .bin .sub u1 u1 u4, .store xF u1,
          .bin .add u3 xE xE, .bin .add u3 u3 u4])
        (fun _ c2 => OutInv fp hp hpDyn q0 m_in hp_rev c2 ∧ BitRegs w c2 ∧
          c2.data.mem = m1 ∧ c2.data.regs xD = hp_rev + 2 ∧ c2.data.regs xP = P0 ∧
          c2.data.regs u3 = g_val ∧ c2.data.regs xA = vA ∧ c2.data.regs xS = vS) 5 := by
      have hb_lt := b.isLt
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 3) hbWPr).mono'
        (fun c1 ⟨_, _, hxE, _, _, hu1⟩ => by
          det_simp [hxE, hu1]
          exact ⟨fits_64 hw (by decide), fits_64 hw (by dsimp only [rem0]; omega),
            fits_64 hw (by omega), fits_64 hw (by omega)⟩)
        (fun c1 _ ⟨⟨hI, hB, _, _, hxD, hxP, _, _, _⟩, hm, hxE, hxA, hxS, hu1⟩ _ => by
          rw [htk0] at hxP
          have hmem2 : (execs [.const u4 1, .bin .sub u1 u1 u4, .store xF u1,
              .bin .add u3 xE xE, .bin .add u3 u3 u4] c1).data.mem = m1 := by
            det_simp [m1, hI.2.2.2.1, hm, hu1]
          exact ⟨outInv_of_upd hI (by rfl) (fun z hz => by
              rw [hmem2, hm]; dsimp only [m1]; apply Function.update_of_ne
              unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega),
            bitRegs_avoid hB (by rfl), hmem2, by det_simp [hxD], by det_simp [P0, hxP],
            by det_simp [g_val, hxE]; omega, by det_simp [hxA], by det_simp [hxS]⟩) le_rfl
    have hfd : Fits w (hp_rev + 2 + P0 / w + 1) := fits_mono hfh (by
      have := Nat.div_le_div_right (c := w) (show P0 ≤ 576000 by dsimp only [P0]; omega); omega)
    have dWr := wrK_det (spec := spec) (M := M) (o + 8) hbWr (hp_rev + 2) P0 g_val 9
      hw (by omega) hg_lt hfd (fits_64 hw (by dsimp only [P0]; omega))
    have sWr : ∃ g, DetB (spec := spec) w M p (o + 8) 14
        (fun c2 => OutInv fp hp hpDyn q0 m_in hp_rev c2 ∧ BitRegs w c2 ∧
          c2.data.mem = m1 ∧ c2.data.regs xD = hp_rev + 2 ∧ c2.data.regs xP = P0 ∧
          c2.data.regs u3 = g_val ∧ c2.data.regs xA = vA ∧ c2.data.regs xS = vS) g
        (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp_rev c3 ∧ BitRegs w c3 ∧
          c3.data.mem = memW w m1 (hp_rev + 2) P0 g_val ∧
          c3.data.regs xD = hp_rev + 2 ∧ c3.data.regs xP = P0 ∧
          c3.data.regs xA = vA ∧ c3.data.regs xS = vS) 14 :=
      lift_ex dWr (fun _ ⟨_, ⟨hW, _⟩, hm, hxD, hxP, hu3, _, _⟩ => ⟨hW, hxD, hxP, hu3, hm ▸ hinv_m1⟩)
        (fun c2 c3 ⟨hI, hB, hm2_eq, hxD, hxP, _, hxA, hxS⟩ ⟨hq3, hm3, hK3⟩ => by
          have hm3' : c3.data.mem = memW w m1 (hp_rev + 2) P0 g_val := hm2_eq ▸ hm3
          have hk_low : ∀ z, z < hp_rev → c3.data.mem z = c2.data.mem z := fun z hz => by
            rw [hm3', hm2_eq, memW_other _ _ _ _ _ (by generalize P0 / w = q; omega)
              (by generalize P0 / w = q; omega)]
          exact ⟨outInv_of_keep hI (hq3.trans hI.1) ((hK3 regFp (by decide)).trans hI.2.1)
              ((hK3 regHp (by decide)).trans hI.2.2.1) ((hK3 xF (by decide)).trans hI.2.2.2.1) le_rfl hk_low,
            bitRegs_of_eq hB (hK3 xW (by decide)) (hK3 xMask (by decide)) (hK3 xB (by decide)),
            hm3', (hK3 xD (by decide)).trans hxD, (hK3 xP (by decide)).trans hxP,
            (hK3 xA (by decide)).trans hxA, (hK3 xS (by decide)).trans hxS⟩)
    have dWPo : DetB (spec := spec) w M p (o + 22) 2
        (fun c3 => OutInv fp hp hpDyn q0 m_in hp_rev c3 ∧ BitRegs w c3 ∧
          c3.data.mem = memW w m1 (hp_rev + 2) P0 g_val ∧
          c3.data.regs xD = hp_rev + 2 ∧ c3.data.regs xP = P0 ∧
          c3.data.regs xA = vA ∧ c3.data.regs xS = vS)
        (execs [.const u5 9, .bin .add xP xP u5])
        (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [b]) c' ∧
          c'.data.regs xA = vA ∧ c'.data.regs xS = vS ∧
          ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 2 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 22) hbWPo).mono'
        (fun c3 ⟨_, _, _, _, hxP, _, _⟩ => by
          det_simp [hxP]; exact ⟨fits_64 hw (by decide), fits_64 hw (by dsimp only [P0]; omega)⟩)
        (fun c3 _ ⟨hI, hB, hm3, hxD, hxP, hxA, hxS⟩ _ => ?_) le_rfl
      have hm' : (execs [.const u5 9, .bin .add xP xP u5] c3).data.mem = memW w m1 (hp_rev + 2) P0 g_val :=
        (execs_noStore [.const u5 9, .bin .add xP xP u5] c3 (by rfl)).trans hm3
      have hk_low : ∀ z, z < hp_rev + 2 → z ≠ hp + 128 →
          (execs [.const u5 9, .bin .add xP xP u5] c3).data.mem z = m_pre z := fun z hz hne => by
        rw [hm', memW_other _ _ _ _ _ (by generalize P0 / w = q; omega) (by generalize P0 / w = q; omega)]
        exact Function.update_of_ne hne _ _
      have hlen_app : ((xs ++ [b]).take 64000).length = xs.length + 1 := by rw [htk1]; simp
      refine ⟨⟨outInv_regOnly hI (by rfl), bitRegs_avoid hB (by rfl),
        (hk_low _ (by omega) (by omega)).trans hd1_p, (hk_low _ (by omega) (by omega)).trans hr0_p,
        by det_simp [hxD], by rw [hlen_app]; det_simp [hxP, P0]; omega,
        by rw [hm', memW_other _ _ _ _ _ (by generalize P0 / w = q; omega) (by generalize P0 / w = q; omega)]
           dsimp only [m1]; rw [Function.update_self]; dsimp only [rem0]; simp; omega,
        ?_, ?_⟩, by det_simp [hxA], by det_simp [hxS], hk_low⟩
      · intro i hi
        rw [htk1, List.length_append, List.length_singleton] at hi
        simp only [htk1, fl_append]; rw [hm']
        by_cases hilt : i < P0
        · rw [sb_memW_lt hw0 _ _ _ _ _ hilt, List.getElem_append_left (by rw [fl_length]; exact hilt)]
          have hsb_m1 : sb w m1 (hp_rev + 2) i = sb w m_pre (hp_rev + 2) i := by
            unfold sb; dsimp only [m1]; rw [Function.update_of_ne (by generalize i / w = q; omega)]
          rw [hsb_m1, hbits_p i (by rw [hP0_eq]; exact hilt)]; simp only [htk0]
        · obtain ⟨t, rfl⟩ : ∃ t, i = P0 + t := ⟨i - P0, by dsimp only [P0] at hilt ⊢; omega⟩
          have ht9 : t < 9 := by dsimp only [P0] at hi; omega
          rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv_m1,
            List.getElem_append_right (by rw [fl_length]; dsimp only [P0]; omega)]
          simp only [fl_length, show P0 + t - 9 * xs.length = t by dsimp only [P0]; omega]
          exact frame_byte_testBit b t ht9
      · rw [hlen_app, hm', show 9 * (xs.length + 1) = P0 + 9 by dsimp only [P0]; omega]
        exact memW_inv hw0 m1 (hp_rev + 2) P0 g_val 9 (by omega) hg_lt hinv_m1
    obtain ⟨gAll, dAll⟩ := seq_ex (t := 25) ⟨execs _, dPre⟩ (iteFalse (L := 23) hbIte
      (fun c pc' ⟨hV, hxA, hxS, hk⟩ => ⟨v1Stream_goto c pc' hV, hxA, hxS, hk⟩)
      (seq_ex ⟨execs _, dWPr⟩ (seq_ex sWr ⟨execs _, dWPo⟩))
      (fun c _ ⟨_, _, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4, hrem0])
      (fun _ _ ⟨hV, hm, hxE, hxA, hxS, hu1, _⟩ => ⟨hV, hm, hxE, hxA, hxS, hu1⟩))
    exact ⟨gAll, dAll.mono' (fun _ h => h)
      (fun _ _ ⟨_, _, _, hxA0, hxS0⟩ ⟨hV, hxA, hxS, hk⟩ _ =>
        ⟨hV, hxA.trans hxA0.symm, hxS.trans hxS0.symm, hk⟩) le_rfl⟩

private theorem emitCLit_det (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCLit b.toNat o))
    (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 26
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [b]) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      26 := by
  obtain ⟨hbC, hbB⟩ := blk_split (oB := o + 1) hb
  have hb_lt : b.toNat < 256 := b.isLt
  have dC : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xE = b.toNat) 1 := by
    det_blk hbC []
  obtain ⟨_, dB⟩ := emitCByteReg_det (spec := spec) (M := M) (o + 1) hbB fp hp hpDyn q0 hp_rev
    m_in m_pre xs b hw hfh
  exact seq_ex dC (lift_ex dB (fun _ h => h) (fun _ _ _ ⟨hV, _, _, hk⟩ => ⟨hV, hk⟩))

private structure CVarSt where
  xs_cur : Bytes
  rem_leb : Bytes
  cur_m : Nat
  cur_flag : Nat

private theorem emitCVar_det (o : Nat) (hb : BlockAt p o (emitCVar o))
    (fp hp hpDyn q0 hp_rev n : Nat) (m_in m_pre : Nat → Nat) (xs0 : Bytes)
    (hw : 64 ≤ w) (hn : n < 2 ^ 64)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 40
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = n) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ leb n) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      (39 * (leb n).length + 3) := by
  obtain ⟨hbPre, hbLoop⟩ := blk_split (oB := o + 2) hb
  let St : CVarSt → RAMCfg numRegs → Prop := fun a c =>
    a.xs_cur ++ a.rem_leb = xs0 ++ leb n ∧ (a.rem_leb = [] → a.cur_flag = 0) ∧
    (a.rem_leb ≠ [] → a.cur_flag ≠ 0 ∧ a.rem_leb = leb a.cur_m ∧ a.cur_m ≤ n) ∧
    V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs_cur c ∧
    c.data.regs xA = a.cur_m ∧ c.data.regs xS = a.cur_flag ∧ c.data.regs u4 = 0 ∧
    ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c.data.mem z = m_pre z
  have dPre : ∃ g, DetB (spec := spec) w M p o 2
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧ c.data.regs xA = n) g
      (fun _ c1 => St ⟨xs0, leb n, n, 1⟩ c1) 2 :=
    v1Str hbPre (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun _ ⟨hV, hm, hxA⟩ => ⟨rfl, fun h => absurd h (List.ne_nil_of_length_pos (leb_pos n)), fun _ => ⟨by simp, rfl, le_rfl⟩,
        v1Stream_regOnly hV (by rfl), by det_simp [hxA], by det_simp [], by det_simp [], fun z _ _ => congrFun hm z⟩) rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 36 (by simpa [emitCVarLoop, show o + 2 + 38 = o + 2 + 36 + 2 by omega] using hbLoop)
  obtain ⟨hbStp, rB⟩ := blk_split (oB := o + 13)
    (show BlockAt p (o + 3) (emitCVarStep +++ (emitCByteReg (o + 13) +++ [.const u4 0])) by
      simpa only [emitCVarBody, List.append_assoc, show o + 3 + 10 = o + 13 by omega] using hbBody)
  obtain ⟨hbEB, hbZ⟩ := blk_split (oB := o + 38) rB
  clear hb hbLoop hbBody rB
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := o + 2) (lb := 36)
    (.eq xS u4) St (fun a => a.rem_leb.length) (fun a => 39 * a.rem_leb.length + 1) hbr hjmp (fun _ _ _ h => h)
    (fun a hm0 => ⟨by omega, fun _ _ ⟨_, hz, _, _, _, hxS, hu4, _⟩ => by simp [condHolds, hxS, hu4, hz (List.eq_nil_of_length_eq_zero hm0)]⟩)
    (fun a hpos => ?_) ⟨xs0, leb n, n, 1⟩
  · obtain ⟨a_end, hend0, gL, hgL⟩ := hWh
    exact seq_ex (t := 39 * (leb n).length + 3) dPre
      (lift_ex hgL (fun _ h => h) (fun _ _ _ ⟨happ, _, _, hV, _, _, _, hk⟩ => by
        rw [List.eq_nil_of_length_eq_zero hend0, List.append_nil] at happ; exact ⟨happ ▸ hV, hk⟩)) (ht := by dsimp only; omega)
  · have hne : a.rem_leb ≠ [] := List.ne_nil_of_length_pos hpos
    refine ⟨fun _ _ ⟨_, _, hnz, _, _, hxS, hu4, _⟩ => by simp [condHolds, hxS, hu4, (hnz hne).1], ?_⟩
    by_cases hA_ok : a.xs_cur ++ a.rem_leb = xs0 ++ leb n ∧ a.cur_flag ≠ 0 ∧ a.rem_leb = leb a.cur_m ∧ a.cur_m ≤ n
    swap
    · refine ⟨⟨a.xs_cur, [], 0, 0⟩, 36, id, by simpa using hpos, by simp; omega,
        (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + 3) 36 36 id (fun _ _ => False)).mono'
          (fun _ ⟨h1, _, hnz, _⟩ => by obtain ⟨hf, hr, hm_le⟩ := hnz hne; exact hA_ok ⟨h1, hf, hr, hm_le⟩) (fun _ _ _ h => h.elim) le_rfl⟩
    obtain ⟨happ_a, _, hrem_eq, hm_le⟩ := hA_ok
    have hm_lt : a.cur_m < 2 ^ 64 := lt_of_le_of_lt hm_le hn
    let b_cur : BitVec 8 := if a.cur_m < 128 then BitVec.ofNat 8 a.cur_m else BitVec.ofNat 8 (a.cur_m % 128 + 128)
    let rem_next : Bytes := if a.cur_m < 128 then [] else leb (a.cur_m / 128)
    have hleb_split : a.rem_leb = b_cur :: rem_next := by
      rw [hrem_eq]; by_cases h128 : a.cur_m < 128
      · simp only [b_cur, rem_next, h128, ↓reduceIte]; exact leb_of_lt128 h128
      · simp only [b_cur, rem_next, h128, ↓reduceIte]; rw [leb_eq_esr a.cur_m, leb_ge128 (by omega), ← leb_eq_esr (a.cur_m / 128)]
    let a' : CVarSt := ⟨a.xs_cur ++ [b_cur], rem_next, a.cur_m / 128, a.cur_m / 128⟩
    refine ⟨a', 37, ?_⟩
    suffices hEx : ∃ gB, DetB (spec := spec) w M p (o + 3) 36 (St a) gB (fun _ c' => St a' c') 37 by
      obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by dsimp only [a']; rw [hleb_split]; simp, by dsimp only [a']; rw [hleb_split]; simp; omega, hgB⟩
    refine detParamWit (fun c => c.data.mem) fun m_c ⟨cw, ⟨_, _, _, _, _, _, _, hMc_ok⟩, hmw⟩ => ?_
    rw [hmw] at hMc_ok
    have hb_toNat : a.cur_m % 128 + (1 - (1 - a.cur_m / 128)) * 128 = b_cur.toNat := by
      dsimp only [b_cur]; by_cases h128 : a.cur_m < 128
      · simp only [h128, ↓reduceIte, Nat.div_eq_of_lt h128, BitVec.toNat_ofNat]; omega
      · have : 1 ≤ a.cur_m / 128 := Nat.div_pos (by omega) (by decide); simp only [h128, ↓reduceIte, BitVec.toNat_ofNat]; omega
    have dStp : ∃ g, DetB (spec := spec) w M p (o + 3) 10 (fun c => St a c ∧ c.data.mem = m_c) g
        (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs_cur c1 ∧ c1.data.mem = m_c ∧
          c1.data.regs xE = b_cur.toNat ∧ c1.data.regs xA = a.cur_m / 128 ∧ c1.data.regs xS = a.cur_m / 128) 10 :=
      v1Str hbStp (fun _ ⟨⟨_, _, _, _, hxA, _, _, _⟩, _⟩ => by
          det_simp [emitCVarStep, hxA]; have := Nat.div_le_self a.cur_m 128; and_intros <;> exact fits_64 hw (by omega))
        (fun _ ⟨⟨_, _, _, hV, hxA, _, _, _⟩, hm⟩ => ⟨v1Stream_regOnly hV (by rfl), hm,
          by det_simp [emitCVarStep, hxA, show 64 + 64 = 128 by decide, hb_toNat],
          by det_simp [emitCVarStep, hxA], by det_simp [emitCVarStep, hxA]⟩) rfl
    obtain ⟨_, dEB⟩ := emitCByteReg_det (spec := spec) (M := M) (o + 13) hbEB fp hp hpDyn q0 hp_rev m_in m_c a.xs_cur b_cur hw hfh
    have sEB := lift_ex dEB
      (Pre' := fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs_cur c1 ∧ c1.data.mem = m_c ∧
        c1.data.regs xE = b_cur.toNat ∧ c1.data.regs xA = a.cur_m / 128 ∧ c1.data.regs xS = a.cur_m / 128)
      (Post := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (a.xs_cur ++ [b_cur]) c2 ∧
        c2.data.regs xA = a.cur_m / 128 ∧ c2.data.regs xS = a.cur_m / 128 ∧ V1Keep hp hp_rev m_pre c2.data.mem)
      (fun _ ⟨hV, hm, hxE, _, _⟩ => ⟨hV, hm, hxE⟩)
      (fun _ _ ⟨_, _, _, hxA, hxS⟩ ⟨hV, hA', hS', hk⟩ => ⟨hV, hA'.trans hxA, hS'.trans hxS, fun z hz hne => (hk z hz hne).trans (hMc_ok z hz hne)⟩)
    have dZ : ∃ g, DetB (spec := spec) w M p (o + 38) 1
        (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (a.xs_cur ++ [b_cur]) c2 ∧
          c2.data.regs xA = a.cur_m / 128 ∧ c2.data.regs xS = a.cur_m / 128 ∧ V1Keep hp hp_rev m_pre c2.data.mem) g
        (fun _ c' => St a' c') 1 :=
      v1Str hbZ (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun _ ⟨hV, hxA, hxS, hk⟩ =>
          ⟨by dsimp only [a']; rw [List.append_assoc, List.singleton_append, ← hleb_split, happ_a],
           by dsimp only [a', rem_next]; split_ifs with h128
              · intro _; exact Nat.div_eq_of_lt h128
              · intro hnil; exact absurd hnil (List.ne_nil_of_length_pos (leb_pos _)),
           by dsimp only [a', rem_next]; split_ifs with h128
              · intro hne; exact absurd rfl hne
              · intro _; exact ⟨by have := Nat.div_pos (a := a.cur_m) (b := 128) (by omega) (by decide); omega, rfl, le_trans (Nat.div_le_self _ _) hm_le⟩,
           v1Stream_regOnly hV (by rfl), by det_simp [a', hxA], by det_simp [a', hxS], by det_simp [], hk⟩) rfl
    exact seq_ex (t := 37) dStp (seq_ex sEB dZ)

private theorem v1Stream_ldScrMask64_det (sOff o : Nat)
    (hb : BlockAt p o (ldScr sOff xA +++ mask64XACode))
    (fp hp hpDyn q0 hp_rev val : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hsOff_le : sOff ≤ 31) (hsOff_ne0 : sOff ≠ 0)
    (hm_val : m_pre (hp + 128 + sOff) = val) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 9
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ V1Keep hp hp_rev m_pre c.data.mem) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧ c'.data.regs xA = val % 2 ^ 64 ∧
        V1Keep hp hp_rev m_pre c'.data.mem) 9 := by
  obtain ⟨hbLd, hbMsk⟩ := blk_split (oB := o + 3) hb
  refine detParamWit (fun c => c.data.mem) fun m1 ⟨cw, ⟨hVw, hk1⟩, hmw⟩ => ?_
  rw [hmw] at hk1
  have hhd1 := hVw.1.2.2.2.2.1; have hcur1 := hVw.1.2.2.2.2.2.1
  have hm1_v : m1 (hp + 128 + sOff) = val := (hk1 _ (by omega) (by omega)).trans hm_val
  exact seq_ex (detMonoEx (v1Stream_ldScr_det sOff o hbLd fp hp hpDyn q0 hp_rev val m_in m1 xs hw hsOff_le hm1_v hfh)
      (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
    (lift_ex (mask64XA_det (spec := spec) (M := M) (o + 3) hbMsk fp hp hpDyn q0 hp_rev val m_in hw)
      (fun _ ⟨hV, _, hxA⟩ => ⟨hV.1, hxA⟩)
      (fun _ _ ⟨hV, hm, _⟩ ⟨hI, hmem, hxA, hr⟩ =>
        ⟨v1Stream_of_mem_eq hV hI hmem (hr xW (by decide) (by decide) (by decide) (by decide))
          (hr xMask (by decide) (by decide) (by decide) (by decide)) (hr xB (by decide) (by decide) (by decide) (by decide))
          (hr xD (by decide) (by decide) (by decide) (by decide)) (hr xP (by decide) (by decide) (by decide) (by decide)),
         hxA, fun z hz hne => ((congrFun hmem z).trans (congrFun hm z)).trans (hk1 z hz hne)⟩))

private theorem v1Stream_emitCVar_lift (o : Nat) (hb : BlockAt p o (emitCVar o))
    (fp hp hpDyn q0 hp_rev n : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 40
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.regs xA = n ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c.data.mem z = m_pre z) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ leb n) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      (39 * (leb n).length + 3) := by
  refine det_param_ex (fun c => c.data.mem) (fun m1 => ?_)
  obtain ⟨_, dV⟩ := emitCVar_det (spec := spec) (M := M) o hb fp hp hpDyn q0 hp_rev n m_in m1 xs hw hn hfh
  exact lift_ex dV (fun _ ⟨⟨hV, hxA, _⟩, hm1⟩ => ⟨hV, hm1, hxA⟩)
    (fun _ _ ⟨⟨_, _, hk0⟩, hm1⟩ ⟨hV, hk1⟩ =>
      ⟨hV, fun z hz hne => (hk1 z hz hne).trans ((congrFun hm1.symm z).trans (hk0 z hz hne))⟩)

private theorem emitCU64RegTag_det (o : Nat) (hb : BlockAt p o (emitCU64RegTag o))
    (fp hp hpDyn q0 hp_rev u : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes) (tb : BitVec 8)
    (hw : 64 ≤ w) (hu : u < 2 ^ 64)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 68
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = u ∧ c.data.regs xE = tb.toNat) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ encU64Field tb u) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      425 := by
  obtain ⟨hbC0, hbIte⟩ := blk_split (oB := o + 1) hb
  have dC0 : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = u ∧ c.data.regs xE = tb.toNat) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = u ∧ c1.data.regs xE = tb.toNat ∧ c1.data.regs u1 = 0) 1 := by
    det_blk hbC0 []
  by_cases hu0 : u = 0
  · subst hu0
    have henc0 : xs ++ encU64Field tb 0 = xs := by simp [encU64Field]
    exact seq_ex (t := 425) dC0 (iteTrueNil (L := 67) hbIte
      (fun c _ ⟨_, _, hxA, _, hu1⟩ => by simp [condHolds, hxA, hu1])
      (fun _ _ ⟨hV, hm, _, _, _⟩ => ⟨henc0.symm ▸ hV, fun z _ _ => congrFun hm z⟩))
  · have henc_nz : xs ++ encU64Field tb u = (xs ++ [tb]) ++ leb u := by
      simp [encU64Field, hu0, List.append_assoc]
    obtain ⟨hbB, hbV⟩ := blk_split (oB := o + 27) (ite_else_blk (o' := o + 2) hbIte)
    obtain ⟨_, dB⟩ := emitCByteReg_det (spec := spec) (M := M) (o + 2) hbB fp hp hpDyn q0 hp_rev
      m_in m_pre xs tb hw hfh
    obtain ⟨_, dV⟩ := v1Stream_emitCVar_lift (spec := spec) (M := M) (o + 27) hbV fp hp hpDyn q0 hp_rev
      u m_in m_pre (xs ++ [tb]) hw hu hfh
    have hlen10 := leb_len_u64 hu
    have sB : ∃ g, DetB (spec := spec) w M p (o + 2) 25
        (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
          c.data.regs xA = u ∧ c.data.regs xE = tb.toNat) g
        (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ [tb]) c' ∧
          c'.data.regs xA = u ∧ ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 25 :=
      lift_ex dB (fun _ ⟨hV, hm, _, hxE⟩ => ⟨hV, hm, hxE⟩)
        (fun _ _ ⟨_, _, hxA, _⟩ ⟨hV, hA', _, hk⟩ => ⟨hV, hA'.trans hxA, hk⟩)
    exact seq_ex (t := 425) dC0 (iteFalse (L := 67) hbIte
      (fun c pc' ⟨hV, hk⟩ => ⟨v1Stream_goto c pc' hV, hk⟩)
      (seq_ex sB (lift_ex_t (t' := 393) dV (fun _ h => h) (fun _ _ _ ⟨hV, hk⟩ => ⟨henc_nz ▸ hV, hk⟩) (by omega)))
      (fun c _ ⟨_, _, hxA, _, hu1⟩ => by simp [condHolds, hxA, hu1, hu0])
      (fun _ _ ⟨hV, hm, hxA, hxE, _⟩ => ⟨hV, hm, hxA, hxE⟩))

private theorem emitCSubHdr_det (tb : BitVec 8) (sLen o : Nat)
    (hb : BlockAt p o (emitCSubHdr tb.toNat sLen o))
    (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat) (xs subRaw : Bytes)
    (hw : 64 ≤ w) (hsL_le : sLen ≤ 31) (hsL_ne0 : sLen ≠ 0)
    (hm_len : m_pre (hp + 128 + sLen) = subRaw.length)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 75
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev
          (xs ++ [tb] ++ leb (subRaw.length % 2 ^ 64)) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      435 := by
  have hbR : BlockAt p o
      (emitCLit tb.toNat o ++ ((ldScr sLen xA ++ mask64XACode) ++ emitCVar (o + 35))) := by
    simpa only [emitCSubHdr, List.append_assoc] using hb
  obtain ⟨hbLit, r1⟩ := blk_split (oB := o + 26) hbR
  obtain ⟨hbLM, hbVar⟩ := blk_split (oB := o + 35) r1 (ho := by simp [ldScr_length, mask64XACode_length])
  have hll := leb_len_mod64 subRaw.length
  obtain ⟨_, dV⟩ := v1Stream_emitCVar_lift (spec := spec) (M := M) (o + 35) hbVar fp hp hpDyn q0 hp_rev
    (subRaw.length % 2 ^ 64) m_in m_pre (xs ++ [tb]) hw (Nat.mod_lt _ (by decide)) hfh
  exact seq_ex (t := 435)
    (emitCLit_det (spec := spec) (M := M) tb o hbLit fp hp hpDyn q0 hp_rev m_in m_pre xs hw hfh)
    (seq_ex (v1Stream_ldScrMask64_det (spec := spec) (M := M) sLen (o + 26) hbLM fp hp hpDyn q0 hp_rev
        subRaw.length m_in m_pre (xs ++ [tb]) hw hsL_le hsL_ne0 hm_len hfh)
      (lift_ex_t (t' := 393) dV (fun _ h => h) (fun _ _ _ h => h) (by omega)))

private theorem emitCFramedBytes_det (o : Nat) (hb : BlockAt p o (emitCFramedBytes o))
    (bs : Bytes) (s : SliceRef) (hb0 fp dst hp hpDyn x q0 hp_rev : Nat) (m0 m_in m_pre : Nat → Nat)
    (xs : Bytes) (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hsV : s.Valid bs.length)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let k := min (64000 - xs.length) s.len
    ∃ g, DetB (spec := spec) w M p o 46
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * s.pos ∧ c.data.regs xE = s.len) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ s.bytes bs) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      (38 * k + 9) := by
  intro k
  have hw0 : 0 < w := by omega
  unfold SliceRef.Valid at hsV
  obtain ⟨hbPr, hbCp⟩ := blk_split (oB := o + 8) hb
  let rem0 := 64000 - xs.length
  let k0 := (xs.take 64000).length
  have hk_le_rem : k ≤ rem0 := Nat.min_le_left _ _
  have hk_le_len : k ≤ s.len := Nat.min_le_right _ _
  have hk0_add_le : k0 + k ≤ 64000 := by dsimp only [k0, k, rem0]; rw [List.length_take]; omega
  have htk_app_eq : (xs ++ s.bytes bs).take 64000 = xs.take 64000 ++ (bs.drop s.pos).take k := by
    rw [List.take_append, sliceRef_bytes_take bs rem0, show min s.len rem0 = k from Nat.min_comm _ _]
  have htk_app_len : ((xs ++ s.bytes bs).take 64000).length = k0 + k := by
    rw [htk_app_eq, List.length_append, show (xs.take 64000).length = k0 from rfl,
      List.length_take, List.length_drop]; omega
  have hrem_after : rem0 - k = 64000 - (xs ++ s.bytes bs).length := by
    rw [List.length_append, sliceRef_bytes_length hsV]; dsimp only [rem0, k]; omega
  have hsrc_lt_hp : ∀ i, i < 9 * s.pos + 9 * k → x + 1 + i / w < hp := fun i hi => by
    have hdiv : i / w < wordsFor w (BitCodec.encode bs).length :=
      div_lt_wordsFor hw0 (by rw [enc_len bs]; omega)
    have := hBlob.2.2.1; generalize i / w = q at hdiv ⊢; omega
  by_cases hMP : (∀ z, z < hp + 128 → m_pre z = m_in z) ∧
      m_pre (hp + 128 + sRes) = hpDyn ∧ m_pre hpDyn = hpDyn + 1 ∧ m_pre (hpDyn + 2) = hpDyn + 3 ∧
      (∀ z, hp + 256 ≤ z → z < hpDyn → m_pre z = m_in z) ∧ hp + 256 ≤ hpDyn ∧ hpDyn + 5 ≤ hp_rev ∧
      m_pre (hpDyn + 1) = hp_rev ∧ m_pre hp_rev = hp_rev + 1 ∧ m_pre (hp + 128) = rem0 ∧
      (∀ i (hi : i < 9 * k0), sb w m_pre (hp_rev + 2) i =
        (fl (xs.take 64000))[i]'(by rw [fl_length]; exact hi)) ∧
      m_pre (hp_rev + 2 + (9 * k0) / w) < 2 ^ ((9 * k0) % w)
  swap
  · exact detVacEx fun _ ⟨⟨⟨_, _, _, _, hhd, hcur, hsR, hm0, hm2, hlo, hch⟩, _, hd1, hr0, _, _, hsRem,
      hbits, hinv⟩, hm, _⟩ => by
      subst hm; exact hMP ⟨hlo, hsR, hm0, hm2, hch, hhd, hcur, hd1, hr0, hsRem, hbits, hinv⟩
  obtain ⟨hlo_p, hsR_p, hm0_p, hm2_p, hch_p, hhd_p, hcur_p, hd1_p, hr0_p, hsRem_p, hbits_p, hinv_p⟩ := hMP
  let m1 := Function.update m_pre (hp + 128) (rem0 - k)
  let rs0 : Fin numRegs → Nat := fun r =>
    if r = regFp then fp else if r = regHp then hp_rev else if r = xW then w
    else if r = xMask then 2 ^ w - 1 else if r = xA then x + 1 else if r = xD then hp_rev + 2
    else if r = xE then 9 * s.pos + 9 * k else if r = xB then 511 else if r = xF then hp + 128 else 0
  have dPr : DetB (spec := spec) w M p o 8
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * s.pos ∧ c.data.regs xE = s.len)
      (execs emitCFramedPrep)
      (fun _ c1 => CopyInv w (x + 1) (hp_rev + 2) (9 * s.pos) (9 * k0) k m1 rs0 q0 k c1) 8 := by
    have hk_eq : rem0 - (rem0 - s.len) = k := by dsimp only [k]; omega
    refine (det_straight_len emitCFramedPrep o 8 hbPr rfl).mono'
      (fun c ⟨⟨hI, _⟩, hm, _, hxS, hxE⟩ => by
        have hsRem' : c.data.mem (hp + 128) = rem0 := hm ▸ hsRem_p
        det_simp [emitCFramedPrep, hI.2.2.2.1, hsRem', hxS, hxE, hk_eq]
        exact ⟨fits_64 hw (by dsimp only [rem0]; omega), fits_64 hw (by dsimp only [k, rem0]; omega),
          fits_64 hw (by dsimp only [rem0]; omega), fits_64 hw (by decide),
          fits_64 hw (by dsimp only [k, rem0]; omega), fits_mono hfBs (by omega)⟩)
      (fun c _ ⟨⟨hI, hB, _, _, hxD, hxP, _, _, _⟩, hm, hxA, hxS, hxE⟩ _ => by
        have hmem1 : (execs emitCFramedPrep c).data.mem = m1 := by
          det_simp [m1, emitCFramedPrep, hI.2.2.2.1, hm, hsRem_p, hxE, hk_eq]
        have hregs := execs_avoidRegs [regHp, regFp, xW, xMask, xD, xP, xA, xS, xB, xF] emitCFramedPrep c (by rfl)
        have hE' : (execs emitCFramedPrep c).data.regs xE = 9 * s.pos + 9 * k := by
          det_simp [emitCFramedPrep, hxS, hxE, hm, hI.2.2.2.1, hsRem_p, hk_eq]; omega
        refine ⟨le_rfl, by rw [execs_queries]; exact hI.1, (hregs xW (by decide)).trans hB.1,
          (hregs xMask (by decide)).trans hB.2.1, (hregs xA (by decide)).trans hxA,
          (hregs xD (by decide)).trans hxD, hE', (hregs xB (by decide)).trans hB.2.2,
          by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact (hregs xS (by decide)).trans hxS,
          by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact (hregs xP (by decide)).trans hxP, ?_,
          fun _ _ => by rw [hmem1], fun _ _ => by rw [hmem1], fun _ ht => by simp at ht,
          by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
             rw [hmem1]; dsimp only [m1]
             rw [Function.update_of_ne (by generalize (9 * k0) / w = q; omega)]; exact hinv_p⟩
        intro r hr hneS hneP
        fin_cases r <;> first | (exfalso; exact Nat.not_lt.mpr (by decide) hr) | exact absurd rfl hneS | exact absurd rfl hneP |
          (dsimp only [rs0]; simp only [Fin.mk.injEq, regHp, regFp, xW, xMask, xD, xA, xE, xB, xF,
            ↓reduceIte, Nat.reduceEqDiff]; first | exact hE' | exact (hregs _ (by decide)).trans (by assumption) | exact (hregs _ (by decide)).trans hI.2.1 | exact (hregs _ (by decide)).trans hI.2.2.1 | exact (hregs _ (by decide)).trans hI.2.2.2.1 | exact (hregs _ (by decide)).trans hB.1 | exact (hregs _ (by decide)).trans hB.2.1 | exact (hregs _ (by decide)).trans hB.2.2)) le_rfl
  have hfa : Fits w (x + 1 + (9 * s.pos + 9 * k) / w + 1) := by
    by_cases hzero : 9 * s.pos + 9 * k = 0
    · rw [hzero, Nat.zero_div]; have := hBlob.2.2.1
      exact fits_rev_of_emit hfh (by generalize wordsFor w (BitCodec.encode bs).length = wf at this; omega)
    · have hlt := hsrc_lt_hp (9 * s.pos + 9 * k - 1) (by omega)
      have hle_q : (9 * s.pos + 9 * k) / w ≤ (9 * s.pos + 9 * k - 1) / w + 1 := by
        by_contra hgt
        have hmul := Nat.mul_le_mul_left w (show (9 * s.pos + 9 * k - 1) / w + 2 ≤ (9 * s.pos + 9 * k) / w by omega)
        have hA := Nat.div_add_mod (9 * s.pos + 9 * k) w
        have hB := Nat.div_add_mod (9 * s.pos + 9 * k - 1) w
        have hrB := Nat.mod_lt (9 * s.pos + 9 * k - 1) hw0
        rw [Nat.mul_add, Nat.mul_two] at hmul; omega
      exact fits_rev_of_emit hfh (by generalize (9 * s.pos + 9 * k - 1) / w = q at hlt hle_q; generalize (9 * s.pos + 9 * k) / w = q2 at hle_q ⊢; omega)
  have hfd : Fits w (hp_rev + 2 + (9 * k0 + 9 * k) / w + 1) := fits_mono hfh (by
    have hdiv_le := Nat.div_le_div_right (c := w) (show 9 * k0 + 9 * k ≤ 576000 by omega)
    generalize (9 * k0 + 9 * k) / w = q1 at hdiv_le ⊢; generalize 576000 / w = q2 at hdiv_le ⊢; omega)
  obtain ⟨_, dCp⟩ := copyLoop_det (spec := spec) (M := M) (o + 8) hbCp (x + 1) (hp_rev + 2)
    (9 * s.pos) (9 * k0) k m1 rs0 q0 (by omega) (fits_mono hfBs (by omega)) hfa
    (fits_64 hw (by omega)) hfd (fun i hi => lt_of_lt_of_le (hsrc_lt_hp i hi) (by omega))
  exact seq_ex (t := 38 * k + 9) ⟨execs emitCFramedPrep, dPr⟩
    (lift_ex dCp (fun _ h => h) (fun _ c' _ ⟨_, hq, hW, hM, _, hxD, _, hB, _, hxP, hrs, hm_low, hm_pfx, hm_cpy, hm_inv⟩ => by
      simp only [Nat.sub_zero] at hxP hm_cpy hm_inv
      have hk_out : ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z := fun z hz hne =>
        (hm_low z (by generalize (9 * k0) / w = q; omega)).trans (Function.update_of_ne hne _ _)
      refine ⟨⟨⟨hq, hrs regFp (by decide) (by decide) (by decide), hrs regHp (by decide) (by decide) (by decide),
          hrs xF (by decide) (by decide) (by decide), hhd_p, hcur_p,
          (hk_out _ (by unfold sRes; omega) (by unfold sRes; omega)).trans hsR_p,
          (hk_out _ (by omega) (by omega)).trans hm0_p, (hk_out _ (by omega) (by omega)).trans hm2_p,
          fun z hz => (hk_out z (by omega) (by omega)).trans (hlo_p z hz),
          fun z hz1 hz2 => (hk_out z (by omega) (by omega)).trans (hch_p z hz1 hz2)⟩,
        ⟨hW, hM, hB⟩, (hk_out _ (by omega) (by omega)).trans hd1_p, (hk_out _ (by omega) (by omega)).trans hr0_p,
        hxD, by rw [htk_app_len]; simpa only [Nat.mul_add] using hxP,
        by rw [← hrem_after, hm_low (hp + 128) (by generalize (9 * k0) / w = q; omega)]; exact Function.update_self ..,
        ?_, by rw [htk_app_len, Nat.mul_add]; exact hm_inv⟩, hk_out⟩
      intro i hi; rw [htk_app_len] at hi; simp only [htk_app_eq, fl_append]
      by_cases hilt : i < 9 * k0
      · rw [List.getElem_append_left (by rw [fl_length]; exact hilt), hm_pfx i hilt]
        have hsb_m1 : sb w m1 (hp_rev + 2) i = sb w m_pre (hp_rev + 2) i := by
          unfold sb; dsimp only [m1]; rw [Function.update_of_ne (by generalize i / w = q; omega)]
        rw [hsb_m1]; exact hbits_p i hilt
      · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * k0 + t := ⟨i - 9 * k0, by omega⟩
        have ht : t < 9 * k := by omega
        rw [List.getElem_append_right (by rw [fl_length]; exact Nat.le_add_right _ _)]
        dsimp only [k0]; simp only [fl_length, Nat.add_sub_cancel_left]; rw [hm_cpy t ht]
        have hlt_src := hsrc_lt_hp (9 * s.pos + t) (by omega)
        have hge_hb : hb0 ≤ x + 1 + (9 * s.pos + t) / w := by
          have := hBlob.2.1; generalize (9 * s.pos + t) / w = q; omega
        have hsb0 : sb w m1 (x + 1) (9 * s.pos + t) = sb w m0 (x + 1) (9 * s.pos + t) := by
          unfold sb; dsimp only [m1]
          rw [Function.update_of_ne (by omega), hlo_p _ (by omega), hlow0 _ hlt_src (by omega)]
        let sl := (bs.drop s.pos).take k
        have hsl_len : sl.length = k := by dsimp only [sl]; rw [List.length_take, List.length_drop]; omega
        rw [hsb0, sb_slice_eq hw0 hBlob (slice := sl) (by rw [hsl_len]; omega)
          (by dsimp only [sl]; rw [hsl_len]) (by rw [hsl_len]; exact ht),
          encode_eq_fl sl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_append, fl_length, hsl_len]; simp; omega),
          Option.getD_some, List.getElem_append_left (by rw [fl_length, hsl_len]; exact ht)]))
    (ht := by omega)

private theorem emitCSliceUncond_det (o : Nat) (hb : BlockAt p o (emitCSliceUncond o))
    (bs : Bytes) (s : SliceRef) (tb : BitVec 8)
    (hb0 fp dst hp hpDyn x q0 hp_rev : Nat) (m0 m_in m_pre : Nat → Nat)
    (xs : Bytes) (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hsV : s.Valid bs.length)
    (hsT0 : m_pre (hp + 128 + sTmp0) = s.pos)
    (hsT1 : m_pre (hp + 128 + sTmp1) = s.len)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let rem_mid := 64000 - (xs.length + 1 + lebLen64 s.len)
    ∃ g, DetB (spec := spec) w M p o 133
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre ∧
        c.data.regs xE = tb.toNat) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ encBytesUncond tb (s.bytes bs)) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      (61 + 39 * lebLen64 s.len + 38 * min rem_mid s.len) := by
  intro rem_mid
  have henc_eq : xs ++ encBytesUncond tb (s.bytes bs) =
      ((xs ++ [tb]) ++ leb (s.len % 2 ^ 64)) ++ s.bytes bs := by
    unfold encBytesUncond; rw [sliceRef_bytes_length hsV, List.singleton_append]; simp
  let prepSl : List (RAMInstr numRegs) :=
    ldSlotLo 0 xA +++ ldScr sTmp0 xS +++ [.const u4 9, .bin .mul xS xS u4] +++ ldScr sTmp1 xE
  have hbR : BlockAt p o
      (emitCByteReg o +++ ((ldScr sTmp1 xA +++ mask64XACode) +++
        (emitCVar (o + 34) ++ (prepSl ++ emitCFramedBytes (o + 87))))) := by
    simpa only [emitCSliceUncond, prepSl, List.append_assoc] using hb
  obtain ⟨hbB, r1⟩ := blk_split (oB := o + 25) hbR
  obtain ⟨hbLM, r2⟩ := blk_split (oB := o + 34) r1 (ho := by simp [ldScr_length, mask64XACode_length])
  obtain ⟨hbVar, r3⟩ := blk_split (oB := o + 74) r2
  obtain ⟨hbPr, hbFr⟩ := blk_split (oB := o + 87) r3 (ho := by simp [prepSl, ldSlotLo_length, ldScr_length])
  clear hb hbR r1 r2 r3
  obtain ⟨_, dB⟩ := emitCByteReg_det (spec := spec) (M := M) o hbB fp hp hpDyn q0 hp_rev m_in m_pre xs tb hw hfh
  let xs2 := (xs ++ [tb]) ++ leb (s.len % 2 ^ 64)
  have s45 : ∃ g, DetB (spec := spec) w M p (o + 74) 59
      (fun c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c3 ∧ V1Keep hp hp_rev m_pre c3.data.mem) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ encBytesUncond tb (s.bytes bs)) c' ∧ V1Keep hp hp_rev m_pre c'.data.mem)
      (13 + (38 * min rem_mid s.len + 9)) := by
    refine detParamWit (fun c => c.data.mem) fun m3 ⟨cw, ⟨hVw, hk3⟩, hmw⟩ => ?_
    rw [hmw] at hk3; have hhd3 := hVw.1.2.2.2.2.1; have hcur3 := hVw.1.2.2.2.2.2.1
    have hm3_t0 : m3 (hp + 128 + 13) = s.pos := (hk3 _ (by omega) (by omega)).trans hsT0
    have hm3_t1 : m3 (hp + 128 + 14) = s.len := (hk3 _ (by omega) (by omega)).trans hsT1
    have dPr : ∃ g, DetB (spec := spec) w M p (o + 74) 13
        (fun c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c3 ∧ c3.data.mem = m3) g
        (fun _ c4 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c4 ∧ c4.data.mem = m3 ∧
          c4.data.regs xA = x + 1 ∧ c4.data.regs xS = 9 * s.pos ∧ c4.data.regs xE = s.len) 13 := by
      unfold SliceRef.Valid at hsV
      exact v1Str hbPr (fun _ ⟨⟨hI, _⟩, hm⟩ => by
          det_simp [prepSl, ldSlotLo, ldScr, sTmp0, sTmp1, hI.2.2.2.1, hm, hm3_t0]
          and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_mono hfBs; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun _ ⟨hV, hm⟩ => by
          have hs0' : m3 (hp + 128 - 64 - 64) = x + 1 := by
            rw [show hp + 128 - 64 - 64 = hp by omega, ← hm]; exact (hV.1.2.2.2.2.2.2.2.2.2.1 hp (by omega)).trans hs0
          exact ⟨v1Stream_regOnly hV (by rfl), hm,
            by det_simp [prepSl, ldSlotLo, ldScr, hV.1.2.2.2.1, hm, hs0'],
            by det_simp [prepSl, ldSlotLo, ldScr, sTmp0, hV.1.2.2.2.1, hm, hm3_t0]; omega,
            by det_simp [prepSl, ldSlotLo, ldScr, sTmp1, hV.1.2.2.2.1, hm, hm3_t1]⟩) (by simp [prepSl, ldSlotLo, ldScr])
    have hrem2_eq : 64000 - xs2.length = rem_mid := by dsimp only [xs2, rem_mid, lebLen64]; simp; omega
    obtain ⟨_, dFr⟩ := emitCFramedBytes_det (spec := spec) (M := M) (o + 87) hbFr bs s
      hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m3 xs2 hw hdst_hb0 hlow0 hBlob hsV hfBs hfh
    rw [hrem2_eq, ← henc_eq] at dFr
    exact seq_ex (detMonoEx dPr (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (lift_ex dFr (fun _ h => h) (fun _ _ _ ⟨hV, hk4⟩ => ⟨hV, fun z hz hne => (hk4 z hz hne).trans (hk3 z hz hne)⟩))
  exact seq_ex (t := 61 + 39 * lebLen64 s.len + 38 * min rem_mid s.len)
    (lift_ex dB (fun _ h => h) (fun _ _ _ ⟨hV, _, _, hk⟩ => ⟨hV, hk⟩))
    (seq_ex (v1Stream_ldScrMask64_det (spec := spec) (M := M) sTmp1 (o + 25) hbLM fp hp hpDyn q0 hp_rev
        s.len m_in m_pre (xs ++ [tb]) hw (by decide) (by decide) hsT1 hfh)
      (seq_ex (v1Stream_emitCVar_lift (spec := spec) (M := M) (o + 34) hbVar fp hp hpDyn q0 hp_rev
          (s.len % 2 ^ 64) m_in m_pre (xs ++ [tb]) hw (Nat.mod_lt _ (by decide)) hfh) s45))
    (ht := by dsimp only [lebLen64]; omega)


/-! #### Stage 1c (Part 2): `emitV1OuterHdr`, `emitV1Uc`, `emitCRepSlices`, `emitV1EncDec`, `buildOptV1` -/

private theorem slice_clamp_le_rem_drop (rem0 h L : Nat) :
    min (rem0 - h) L ≤ rem0 - (rem0 - (h + L)) := by
  omega

private theorem v1Stream_append_of_clamped {fp hp hpDyn q0 hp_rev : Nat} {m_in : Nat → Nat}
    {xs : Bytes} {c : RAMCfg numRegs} (ys : Bytes) (h64 : 64000 ≤ xs.length)
    (hV : V1Stream w fp hp hpDyn q0 m_in hp_rev xs c) :
    V1Stream w fp hp hpDyn q0 m_in hp_rev (xs ++ ys) c := by
  obtain ⟨hI, hB, hd1, hr0, hxD, hxP, hsR, hbits, hinv⟩ := hV
  have htk : (xs ++ ys).take 64000 = xs.take 64000 := by
    rw [List.take_append, show 64000 - xs.length = 0 by omega, List.take_zero, List.append_nil]
  have hrem : 64000 - (xs ++ ys).length = 64000 - xs.length := by rw [List.length_append]; omega
  exact ⟨hI, hB, hd1, hr0, hxD,
    by simpa only [htk] using hxP,
    by rw [hrem]; exact hsR,
    by simpa only [htk] using hbits,
    by simpa only [htk] using hinv⟩

private theorem emitV1OuterHdr_det (o : Nat) (hb : BlockAt p o (emitV1OuterHdr o))
    (bs : Bytes) (v1 : FlatV1) (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hvt11 : v1.varTag ≤ 11)
    (hsl81 : m_in (hp + 81) = v1.varTag)
    (hsChk : m_pre (hp + 128 + sChkL) = (v1ChunkedRaw v1 bs).length % 2 ^ 64)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let tb := BitVec.ofNat 8 (8 * v1.varTag + 2)
    let hdr := [tb] ++ leb ((v1ChunkedRaw v1 bs).length % 2 ^ 64)
    ∃ g, DetB (spec := spec) w M p o 75
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev hdr c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z)
      435 := by
  intro tb hdr
  let pre7 : List (RAMInstr numRegs) :=
    ldSlotHi 81 u2 +++ [.const u4 8, .bin .mul xE u2 u4, .const u4 2, .bin .add xE xE u4]
  have hbR : BlockAt p o
      (pre7 +++ (emitCByteReg (o + 7) +++ (ldScr sChkL xA +++ emitCVar (o + 35)))) := by
    simpa only [emitV1OuterHdr, pre7, List.append_assoc] using hb
  obtain ⟨hbP, r1⟩ := blk_split (oB := o + 7) hbR
    (ho := by simp only [pre7, List.length_append, List.length_cons, List.length_nil, ldSlotHi_length])
  obtain ⟨hbB, r2⟩ := blk_split (oB := o + 32) r1
  obtain ⟨hbLd, hbVar⟩ := blk_split (oB := o + 35) r2
  clear hb hbR r1 r2
  have htb_nat : v1.varTag * 8 + 2 = tb.toNat := by dsimp only [tb]; rw [BitVec.toNat_ofNat]; omega
  have hfr : Fits w hp_rev := fits_rev_of_emit hfh (by omega)
  have dP : ∃ g, DetB (spec := spec) w M p o 7
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c ∧ c.data.mem = m_pre) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xE = tb.toNat) 7 := by
    have ha : hp + 128 - 47 = hp + 81 := by omega
    refine ⟨execs pre7, (det_straight_len pre7 o 7 hbP (by simp [pre7, ldSlotHi])).mono'
      (fun c ⟨hV, _⟩ => by
        have hxF := hV.1.2.2.2.1; have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
        have hs81' : c.data.mem (hp + 128 - 47) = v1.varTag := ha ▸ (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl81
        det_simp [pre7, ldSlotHi, hxF, hs81']; and_intros <;> fits_close)
      (fun c _ ⟨hV, hm⟩ _ => by
        have hxF := hV.1.2.2.2.1
        have hs81' : c.data.mem (hp + 128 - 47) = v1.varTag := ha ▸ (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl81
        exact ⟨v1Stream_regOnly hV (by rfl), hm, by det_simp [pre7, ldSlotHi, hxF, hs81', htb_nat]⟩) le_rfl⟩
  obtain ⟨_, dB⟩ := emitCByteReg_det (spec := spec) (M := M) (o + 7) hbB fp hp hpDyn q0 hp_rev m_in m_pre [] tb hw hfh
  have sB : ∃ g, DetB (spec := spec) w M p (o + 7) 25
      (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c1 ∧ c1.data.mem = m_pre ∧ c1.data.regs xE = tb.toNat) g
      (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev [tb] c2 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c2.data.mem z = m_pre z) 25 :=
    lift_ex dB (fun _ h => h) (fun _ _ _ ⟨hV, _, _, hk⟩ => ⟨by simpa using hV, hk⟩)
  have sTail : ∃ g, DetB (spec := spec) w M p (o + 32) 43
      (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev [tb] c2 ∧ V1Keep hp hp_rev m_pre c2.data.mem) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev hdr c' ∧ V1Keep hp hp_rev m_pre c'.data.mem) 396 := by
    refine detParamWit (fun c => c.data.mem) fun m2 ⟨cw, ⟨hVw, hk2⟩, hmw⟩ => ?_
    rw [hmw] at hk2; have hhd2 := hVw.1.2.2.2.2.1; have hcur2 := hVw.1.2.2.2.2.2.1
    let chkMod := (v1ChunkedRaw v1 bs).length % 2 ^ 64
    have hm2_chk : m2 (hp + 128 + sChkL) = chkMod := (hk2 _ (by unfold sChkL; omega) (by unfold sChkL; omega)).trans hsChk
    obtain ⟨_, dV⟩ := emitCVar_det (spec := spec) (M := M) (o + 35) hbVar fp hp hpDyn q0 hp_rev chkMod m_in m2 [tb] hw (Nat.mod_lt _ (by decide)) hfh
    exact seq_ex (t := 396)
      (detMonoEx (v1Stream_ldScr_det sChkL (o + 32) hbLd fp hp hpDyn q0 hp_rev chkMod m_in m2 [tb] hw (by decide) hm2_chk hfh)
        (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (lift_ex_t (t' := 393) dV (fun _ h => h) (fun _ _ _ ⟨hV, hk3⟩ => ⟨hV, fun z hz hne => (hk3 z hz hne).trans (hk2 z hz hne)⟩)
        (by have hcm : chkMod % 2 ^ 64 = chkMod := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
            have h10 := leb_len_mod64 chkMod; rw [hcm] at h10; omega))
  exact seq_ex (t := 435) dP (seq_ex sB sTail)

private theorem emitUc5Pre_det (o : Nat)
    (hbPr : BlockAt p o
      (ldScr sCur u2 +++
       [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
        .bin .sub u5 xF u4, .load u1 u5,
        .const u4 1, .bin .add u5 u5 u4, .load xA u5] ++
       stScr sTmp0 u1 +++ stScr sTmp1 xA +++ [.const u1 0]))
    (s_i : SliceRef) (fp hp hpDyn q0 hp_rev idx : Nat)
    (m_in m_i : Nat → Nat) (xs : Bytes) (hw : 64 ≤ w)
    (hidx_lt : idx < 5)
    (hsC_i : m_i (hp + 128 + sCur) = idx)
    (hslot_pos : m_in (hp + (85 + 2 * idx)) = s_i.pos)
    (hslot_len : m_in (hp + (86 + 2 * idx)) = s_i.len)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let m_pr := Function.update (Function.update m_i (hp + 128 + sTmp0) s_i.pos)
      (hp + 128 + sTmp1) s_i.len
    DetB (spec := spec) w M p o 18
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_i)
      (execs (ldScr sCur u2 +++
        [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
         .bin .sub u5 xF u4, .load u1 u5,
         .const u4 1, .bin .add u5 u5 u4, .load xA u5] ++
        stScr sTmp0 u1 +++ stScr sTmp1 xA +++ [.const u1 0]))
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pr ∧
        c1.data.regs xA = s_i.len ∧ c1.data.regs u1 = 0) 18 := by
  intro m_pr
  let ucBPre : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++
    [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
     .bin .sub u5 xF u4, .load u1 u5, .const u4 1, .bin .add u5 u5 u4, .load xA u5] +++
    stScr sTmp0 u1 +++ stScr sTmp1 xA +++ [.const u1 0]
  have hfr : Fits w hp_rev := fits_rev_of_emit hfh (by omega)
  refine (det_straight_len ucBPre o 18 hbPr (by simp [ucBPre, ldScr, stScr])).mono'
    (fun c ⟨hV, hm⟩ => by
      have hxF := hV.1.2.2.2.1; have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      have hsC' : c.data.mem (hp + 128 + 1) = idx := hm ▸ hsC_i
      have hslp : c.data.mem (hp + 128 - (43 - (idx + idx))) = s_i.pos := by
        rw [show hp + 128 - (43 - (idx + idx)) = hp + (85 + 2 * idx) by omega]
        exact (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hslot_pos
      det_simp [ucBPre, ldScr, stScr, sCur, sTmp0, sTmp1, hxF, hsC', hslp]; and_intros <;> fits_close)
    (fun c _ ⟨hV, hm⟩ _ => by
      have hxF := hV.1.2.2.2.1; have hlo := hV.1.2.2.2.2.2.2.2.2.2.1
      have hsC' : c.data.mem (hp + 128 + 1) = idx := hm ▸ hsC_i
      have hslp : c.data.mem (hp + 128 - (43 - (idx + idx))) = s_i.pos := by
        rw [show hp + 128 - (43 - (idx + idx)) = hp + (85 + 2 * idx) by omega]; exact (hlo _ (by omega)).trans hslot_pos
      have hsll : c.data.mem (hp + 128 - (43 - (idx + idx)) + 1) = s_i.len := by
        rw [show hp + 128 - (43 - (idx + idx)) + 1 = hp + (86 + 2 * idx) by omega]; exact (hlo _ (by omega)).trans hslot_len
      have hmem1 : (execs ucBPre c).data.mem = m_pr := by
        det_simp [m_pr, ucBPre, ldScr, stScr, sCur, sTmp0, sTmp1, hxF, hm, hsC', hslp, hsll]
      exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
          rw [hmem1]; dsimp only [m_pr]; rw [Function.update_of_ne (by somega), Function.update_of_ne (by somega), hm]),
        hmem1,
        by det_simp [ucBPre, ldScr, stScr, sCur, sTmp0, sTmp1, hxF, hm, hsC', hslp, hsll],
        by det_simp [ucBPre, ldScr, stScr]⟩) le_rfl

private theorem emitUc5BytesLoop_det (oL : Nat) (hb : BlockAt p oL (emitUc5BytesLoop oL))
    (bs : Bytes) (v1 : FlatV1)
    (hb0 fp dst hp hpDyn x q0 hp_rev startIdx : Nat) (m0 m_in m_pre : Nat → Nat)
    (xs0 : Bytes) (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1) (hv1V : v1.Valid bs.length)
    (hsl85 : m_in (hp + 85) = v1.authRoot.pos) (hsl86 : m_in (hp + 86) = v1.authRoot.len)
    (hsl87 : m_in (hp + 87) = v1.authMac.pos)  (hsl88 : m_in (hp + 88) = v1.authMac.len)
    (hsl89 : m_in (hp + 89) = v1.b3.pos)       (hsl90 : m_in (hp + 90) = v1.b3.len)
    (hsl91 : m_in (hp + 91) = v1.b4.pos)       (hsl92 : m_in (hp + 92) = v1.b4.len)
    (hsl93 : m_in (hp + 93) = v1.b5.pos)       (hsl94 : m_in (hp + 94) = v1.b5.len)
    (hstart : startIdx ≤ 5) (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let sls5 : List (BitVec 8 × SliceRef) :=
      [(0x0a#8, v1.authRoot), (0x12#8, v1.authMac),
       (0x1a#8, v1.b3), (0x22#8, v1.b4), (0x2a#8, v1.b5)]
    let tailBytes : Nat → Bytes := fun idx =>
      ((sls5.drop idx).flatMap fun ⟨tb, s⟩ => encBytesField tb (s.bytes bs))
    let xs_final := xs0 ++ tailBytes startIdx
    ∃ g, DetB (spec := spec) w M p oL 173
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧
        c.data.regs u2 = startIdx ∧ c.data.regs u4 = 5 ∧ c.data.mem (hp + 128 + sCur) = startIdx ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → c.data.mem z = m_pre z) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_final c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → c'.data.mem z = m_pre z)
      (38 * ((64000 - xs0.length) - (64000 - xs_final.length)) + 2600) := by
  intro sls5 tailBytes xs_final
  obtain ⟨_, _, _, _, _, _, hrV, hmV, hb3V, hb4V, hb5V, _⟩ := hv1V
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 171 (by simpa [emitUc5BytesLoop, show oL + 173 = oL + 171 + 2 by omega] using hb)
  let ucBPre : List (RAMInstr numRegs) := ldScr sCur u2 +++
    [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3, .bin .sub u5 xF u4, .load u1 u5,
     .const u4 1, .bin .add u5 u5 u4, .load xA u5] +++ stScr sTmp0 u1 +++ stScr sTmp1 xA +++ [.const u1 0]
  let ucBTag : List (RAMInstr numRegs) := ldScr sCur u2 +++
    [.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4, .const u4 2, .bin .add xE xE u4]
  let ucBInc : List (RAMInstr numRegs) := ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]
  obtain ⟨hbPr, r1⟩ := blk_split (oB := oL + 19)
    (show BlockAt p (oL + 1) (ucBPre ++ (iteCode (.eq xA u1) (ucBTag ++ emitCSliceUncond (oL + 29)) [] (oL + 19) ++ ucBInc)) by
      simpa only [emitUc5BytesBody, ucBPre, ucBTag, ucBInc, List.append_assoc,
        show oL + 1 + 28 = oL + 29 by omega, show oL + 1 + 18 = oL + 19 by omega] using hbBody)
    (ho := by simp [ucBPre, ldScr_length, stScr_length])
  obtain ⟨hbIte, hbInc⟩ := blk_split (oB := oL + 163) r1 (ho := by simp [ucBTag, ldScr_length, emitCSliceUncond_length])
  clear hb hbBody r1
  let xsAt : Nat → Bytes := fun idx =>
    xs0 ++ (((sls5.drop startIdx).take (idx - startIdx)).flatMap fun ⟨tb, s⟩ => encBytesField tb (s.bytes bs))
  have hxsAt_start : xsAt startIdx = xs0 := by simp [xsAt]
  have hxsAt_5 : xsAt 5 = xs_final := by
    dsimp only [xsAt, xs_final, tailBytes]; rw [List.take_of_length_le (by simp [sls5] : (sls5.drop startIdx).length ≤ 5 - startIdx)]
  have hxsAt_le_final : ∀ idx, startIdx ≤ idx → idx ≤ 5 → xsAt idx ++ tailBytes idx = xs_final := by
    intro idx h1 h2; dsimp only [xsAt, xs_final, tailBytes, sls5]
    rcases (show startIdx = 0 ∨ startIdx = 1 ∨ startIdx = 2 ∨ startIdx = 3 ∨ startIdx = 4 ∨ startIdx = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | simp [List.append_assoc]
  let St : Nat → RAMCfg numRegs → Prop := fun idx c =>
    startIdx ≤ idx ∧ idx ≤ 5 ∧ V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c ∧
    c.data.regs u2 = idx ∧ c.data.regs u4 = 5 ∧ c.data.mem (hp + 128 + sCur) = idx ∧
    ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → c.data.mem z = m_pre z
  let rem_final := 64000 - xs_final.length
  let cost : Nat → Nat := fun idx => 38 * ((64000 - (xsAt idx).length) - rem_final) + 510 * (5 - idx) + 1
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := oL) (lb := 171)
    (.eq u2 u4) St (fun idx => 5 - idx) cost hbr hjmp (fun _ _ _ h => h)
    (fun idx hm0 => ⟨by dsimp only [cost]; omega, fun _ _ ⟨_, hle, _, hu2, hu4, _⟩ => by have : idx = 5 := (by omega); simp [condHolds, hu2, hu4, this]⟩)
    (fun idx hpos => ?_) startIdx
  · obtain ⟨idx_end, hend0, gL, hgL⟩ := hWh
    exact lift_ex_t hgL (fun _ ⟨hV, hu2, hu4, hsC, hk⟩ => ⟨le_rfl, hstart, hxsAt_start.symm ▸ hV, hu2, hu4, hsC, hk⟩)
      (fun _ _ _ ⟨_, hle, hV, _, _, _, hk⟩ => by have heq : idx_end = 5 := (by omega); subst heq; exact ⟨hxsAt_5 ▸ hV, hk⟩)
      (by dsimp only [cost, rem_final]; rw [hxsAt_start]; omega)
  · have hidx_lt : idx < 5 := by omega
    refine ⟨fun _ _ ⟨_, _, _, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega, ?_⟩
    by_cases hIdx_ge : startIdx ≤ idx
    swap
    · refine ⟨5, 0, id, by omega, by dsimp only [cost, rem_final]; rw [hxsAt_5]; omega,
        (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 171 0 id (fun _ _ => False)).mono'
          (fun _ h => hIdx_ge h.1) (fun _ _ _ h => h.elim) le_rfl⟩
    let pair_i := sls5[idx]'(by simp [sls5]; omega); let tb_i := pair_i.1; let s_i := pair_i.2
    have hxsAt_succ : xsAt (idx + 1) = xsAt idx ++ encBytesField tb_i (s_i.bytes bs) := by
      dsimp only [xsAt, sls5, pair_i, tb_i, s_i]
      rcases (show startIdx = 0 ∨ startIdx = 1 ∨ startIdx = 2 ∨ startIdx = 3 ∨ startIdx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        first | omega | simp [List.append_assoc]
    have hfinal_len_ge : (xsAt (idx + 1)).length ≤ xs_final.length := by
      have hh := congrArg List.length (hxsAt_le_final (idx + 1) (by omega) (by omega)); rw [List.length_append] at hh; omega
    have hs_iV : s_i.Valid bs.length := by
      dsimp only [sls5, pair_i, s_i]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        first | simpa using hrV | simpa using hmV | simpa using hb3V | simpa using hb4V | simpa using hb5V
    have hslot_pos : m_in (hp + (85 + 2 * idx)) = s_i.pos := by
      dsimp only [sls5, pair_i, s_i]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        first | simpa using hsl85 | simpa using hsl87 | simpa using hsl89 | simpa using hsl91 | simpa using hsl93
    have hslot_len : m_in (hp + (86 + 2 * idx)) = s_i.len := by
      dsimp only [sls5, pair_i, s_i]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        first | simpa using hsl86 | simpa using hsl88 | simpa using hsl90 | simpa using hsl92 | simpa using hsl94
    have htb_i_eq : (1 + idx) * 8 + 2 = tb_i.toNat := by
      dsimp only [sls5, pair_i, tb_i]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
    let tStep := 38 * ((64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length)) + 505
    have hcost_step : tStep + 2 + cost (idx + 1) ≤ cost idx := by
      dsimp only [tStep, cost, rem_final]
      have hmono : (xsAt idx).length ≤ (xsAt (idx + 1)).length := by
        calc (xsAt idx).length ≤ (xsAt idx).length + (encBytesField tb_i (s_i.bytes bs)).length := Nat.le_add_right _ _
          _ = (xsAt (idx + 1)).length := by rw [← List.length_append, ← hxsAt_succ]
      omega
    refine ⟨idx + 1, tStep, ?_⟩
    suffices hEx : ∃ gB, DetB (spec := spec) w M p (oL + 1) 171 (St idx) gB (fun _ c' => St (idx + 1) c') tStep by
      obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by omega, hcost_step, hgB⟩
    refine detParamWit (fun c => c.data.mem) fun m_i ⟨cw, ⟨_, _, hVw, _, _, hsC_i, hk_i⟩, hmw⟩ => ?_
    rw [hmw] at hsC_i hk_i; have hhd_i := hVw.1.2.2.2.2.1; have hcur_i := hVw.1.2.2.2.2.2.1
    let m_pr := Function.update (Function.update m_i (hp + 128 + sTmp0) s_i.pos) (hp + 128 + sTmp1) s_i.len
    have dPr := emitUc5Pre_det (spec := spec) (M := M) (oL + 1) hbPr s_i fp hp hpDyn q0 hp_rev idx m_in m_i (xsAt idx) hw hidx_lt hsC_i hslot_pos hslot_len hfh
    have sIte : ∃ g, DetB (spec := spec) w M p (oL + 19) 144
        (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c1 ∧ c1.data.mem = m_pr ∧ c1.data.regs xA = s_i.len ∧ c1.data.regs u1 = 0) g
        (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt (idx + 1)) c2 ∧ V1Keep hp hp_rev m_pr c2.data.mem) (tStep - 27) := by
      by_cases hL0 : s_i.len = 0
      · have hxs_eq : xsAt (idx + 1) = xsAt idx := by rw [hxsAt_succ, List.eq_nil_of_length_eq_zero ((sliceRef_bytes_length hs_iV).trans hL0)]; simp [encBytesField]
        exact detMonoEx (iteTrueNil (L := 144) hbIte (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hL0])
          (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hxs_eq.symm ▸ hV, fun z _ _ => congrFun hm z⟩)
          (hL := by simp [ucBTag, ldScr_length, emitCSliceUncond_length])) (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [tStep]; omega)
      · have hbytes_ne : (s_i.bytes bs).isEmpty = false := by
          cases hb_eq : s_i.bytes bs with
          | nil => exfalso; apply hL0; rw [← sliceRef_bytes_length hs_iV, hb_eq]; rfl
          | cons _ _ => rfl
        have hxs_eq : xsAt (idx + 1) = xsAt idx ++ encBytesUncond tb_i (s_i.bytes bs) := by rw [hxsAt_succ, encBytesField, hbytes_ne]; rfl
        obtain ⟨hbTg, hbSl⟩ := blk_split (oB := oL + 29) (ite_else_blk (o' := oL + 20) hbIte) (ho := by simp [ucBTag, ldScr_length])
        have hsC_pr : m_pr (hp + 128 + sCur) = idx := by dsimp only [m_pr]; simp (discharger := somega) only [Function.update_of_ne]; exact hsC_i
        have dTg : ∃ g, DetB (spec := spec) w M p (oL + 20) 9
            (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c1 ∧ c1.data.mem = m_pr) g
            (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c2 ∧ c2.data.mem = m_pr ∧ c2.data.regs xE = tb_i.toNat) 9 :=
          v1Str hbTg (fun _ ⟨hV, hm⟩ => by
              have hsC' : _ = idx := hm ▸ hsC_pr
              det_simp [ucBTag, ldScr, sCur, hV.1.2.2.2.1, hsC']
              and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
            (fun _ ⟨hV, hm⟩ => ⟨v1Stream_regOnly hV (by rfl), hm,
              by det_simp [ucBTag, ldScr, sCur, hV.1.2.2.2.1, hm, hsC_pr, htb_i_eq]⟩) (by simp [ucBTag, ldScr])
        have hsT0_pr : m_pr (hp + 128 + sTmp0) = s_i.pos := by dsimp only [m_pr]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self]
        obtain ⟨gSl, dSl⟩ := emitCSliceUncond_det (spec := spec) (M := M) (oL + 29) hbSl bs s_i tb_i hb0 fp dst hp hpDyn x q0 hp_rev
          m0 m_in m_pr (xsAt idx) hw hdst_hb0 hlow0 hBlob hs0 hs_iV hsT0_pr (by dsimp only [m_pr]; exact Function.update_self ..) hfBs hfh
        rw [← hxs_eq] at dSl
        have hclamp_bnd : min (64000 - ((xsAt idx).length + 1 + lebLen64 s_i.len)) s_i.len ≤ (64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length) := by
          have hlen_next : (xsAt (idx + 1)).length = (xsAt idx).length + (1 + lebLen64 s_i.len + s_i.len) := by
            rw [hxs_eq, List.length_append, encBytesUncond_length, sliceRef_bytes_length hs_iV]; unfold bytesUncondLen; omega
          rw [hlen_next, ← Nat.sub_sub]; have := slice_clamp_le_rem_drop (64000 - (xsAt idx).length) (1 + lebLen64 s_i.len) s_i.len; omega
        have hll10 := leb_len_mod64 s_i.len
        exact detMonoEx (iteFalse (L := 144) hbIte (fun c pc' ⟨hV, hk⟩ => ⟨v1Stream_goto c pc' hV, hk⟩)
          (seq_ex (t := tStep - 29) dTg ⟨gSl, dSl⟩ (ht := by dsimp only [tStep]; unfold lebLen64 at hclamp_bnd ⊢; omega))
          (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hL0]) (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
          (hle := by simp [ucBTag, ldScr_length, emitCSliceUncond_length]) (hL := by simp [ucBTag, ldScr_length, emitCSliceUncond_length]))
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [tStep]; omega)
    have sInc := lift_ex (v1Stream_incScr_det (spec := spec) (M := M) sCur 5 (oL + 163) hbInc fp hp hpDyn q0 hp_rev idx m_in (xsAt (idx + 1))
        hw (by decide) (by decide) (by omega) (by decide) hfh)
      (Pre' := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt (idx + 1)) c2 ∧ V1Keep hp hp_rev m_pr c2.data.mem)
      (Post := St (idx + 1))
      (fun _ ⟨hV, hk2⟩ => ⟨hV, by rw [hk2 _ (by somega) (by somega)]; dsimp only [m_pr]; simp (discharger := somega) only [Function.update_of_ne]; exact hsC_i⟩)
      (fun _ _ ⟨_, hk2⟩ ⟨hV, hu2, hu4, hmem'⟩ =>
        ⟨by omega, by omega, hV, hu2, hu4, by rw [hmem', Function.update_self], fun z hz h1 h2 h3 h4 => by
          rw [hmem', Function.update_of_ne h2, hk2 z hz h1]; dsimp only [m_pr]; rw [Function.update_of_ne h4, Function.update_of_ne h3]; exact hk_i z hz h1 h2 h3 h4⟩)
    exact seq_ex (t := tStep) (lift_ex dPr (fun _ ⟨⟨_, _, hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (seq_ex sIte sInc)
      (ht := by dsimp only [tStep]; generalize (64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length) = D; clear * -; omega)

private theorem v1Stream_ldSlotHi_const_det (slot : Nat) (rd : Fin numRegs) (val o : Nat)
    (hb : BlockAt p o (ldSlotHi slot xA +++ [.const rd val]))
    (fp hp hpDyn q0 hp_rev sv : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hs1 : 64 ≤ slot) (hs2 : slot < 128) (hrd : rd ≠ xA)
    (hAvoid : AvoidRegs [regFp, regHp, xF, xW, xMask, xB, xD, xP] [.const rd val] = true)
    (hval : val < 2 ^ 64) (hsl : m_in (hp + slot) = sv)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    DetB (spec := spec) w M p o 4
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre)
      (execs (ldSlotHi slot xA +++ [.const rd val]))
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs xA = sv ∧ c1.data.regs rd = val) 4 := by
  have hRegOnly : RegOnlyAvoid [regFp, regHp, xF, xW, xMask, xB, xD, xP] (ldSlotHi slot xA +++ [.const rd val]) = true := by
    simp only [RegOnlyAvoid, Bool.and_eq_true]
    exact ⟨by simp [AutoTemplatesCore.NoStore, AutoTemplatesCore.isStore, ldSlotHi],
      by simp only [AvoidRegs, AutoTemplatesCore.writesReg, ldSlotHi, List.cons_append, List.nil_append,
           Bool.and_true, Bool.and_eq_true] at hAvoid ⊢
         exact ⟨by decide, by decide, by decide, hAvoid⟩⟩
  refine (det_straight_len _ o 4 hb (by simp [ldSlotHi])).mono'
    (fun c ⟨hV, _⟩ => by
      have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      det_simp [ldSlotHi, hV.1.2.2.2.1]
      exact ⟨fits_64 hw (by omega), fits_rev_of_emit hfh (by omega), fits_64 hw hval⟩)
    (fun c _ ⟨hV, hm⟩ _ => by
      have hs' : c.data.mem (hp + 128 - (128 - slot)) = sv := by
        rw [show hp + 128 - (128 - slot) = hp + slot by omega]
        exact (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl
      exact ⟨v1Stream_regOnly hV hRegOnly, hm,
        by det_simp [ldSlotHi, hV.1.2.2.2.1, hs', Ne.symm hrd],
        by det_simp [ldSlotHi]⟩) le_rfl

private theorem emitV1Uc_det (o : Nat) (hb : BlockAt p o (emitV1UcCode o))
    (bs : Bytes) (v1 : FlatV1)
    (hb0 fp dst hp hpDyn x q0 hp_rev : Nat) (m0 m_in m_pre : Nat → Nat)
    (xs0 : Bytes) (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hv1V : v1.Valid bs.length)
    (hsl82 : m_in (hp + 82) = v1.ucPresent)
    (hsl83 : m_in (hp + 83) = v1.ucEpoch)
    (hsl84 : m_in (hp + 84) = v1.authPresent)
    (hsl85 : m_in (hp + 85) = v1.authRoot.pos) (hsl86 : m_in (hp + 86) = v1.authRoot.len)
    (hsl87 : m_in (hp + 87) = v1.authMac.pos)  (hsl88 : m_in (hp + 88) = v1.authMac.len)
    (hsl89 : m_in (hp + 89) = v1.b3.pos)       (hsl90 : m_in (hp + 90) = v1.b3.len)
    (hsl91 : m_in (hp + 91) = v1.b4.pos)       (hsl92 : m_in (hp + 92) = v1.b4.len)
    (hsl93 : m_in (hp + 93) = v1.b5.pos)       (hsl94 : m_in (hp + 94) = v1.b5.len)
    (hsAL : m_pre (hp + 128 + sAuthL) = v1AuthLen v1)
    (hsUL : m_pre (hp + 128 + sUcL) = v1UcLen v1)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let xs_out := xs0 ++ (if v1.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v1 bs) else [])
    ∃ g, DetB (spec := spec) w M p o 416
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_out c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → c'.data.mem z = m_pre z)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 4000) := by
  intro xs_out
  have ⟨_, _, _, hucP, huc_lt, hap01, _⟩ := hv1V
  obtain ⟨hA_eq, hU_eq, _, _, _, _, _, _⟩ := v1_lengths_eq hv1V
  have hbR : BlockAt p o
      ((ldSlotHi 82 xA +++ [.const u1 0]) +++
       iteCode (.eq xA u1)
         (emitCSubHdr 0x0a sUcL (o + 5) +++
          ldSlotHi 83 xA +++ [.const xE 0x08] +++ emitCU64RegTag (o + 84) +++
          ldSlotHi 84 xA +++ [.const u1 0] +++
          iteCode (.eq xA u1)
            (emitCSubHdr 0x12 sAuthL (o + 157) +++ [.const u2 0] +++ stScr sCur u2)
            ([.const u2 2] +++ stScr sCur u2)
            (o + 156) ++
          [.const u4 5] +++
          emitUc5BytesLoop (o + 242)) [] (o + 4)) := by
    simpa only [emitV1UcCode, List.append_assoc] using hb
  obtain ⟨hbPr, hbIte⟩ := blk_split (oB := o + 4) hbR (ho := by simp [ldSlotHi_length])
  have dPr := v1Stream_ldSlotHi_const_det (spec := spec) (M := M) 82 u1 0 o hbPr fp hp hpDyn q0 hp_rev
    v1.ucPresent m_in m_pre xs0 hw (by decide) (by decide) (by decide) (by rfl) (by decide) hsl82 hfh
  rcases (show v1.ucPresent = 0 ∨ v1.ucPresent = 1 by omega) with huc0 | huc1
  · have hxs_eq : xs_out = xs0 := by simp [xs_out, huc0]
    exact seq_ex (t := 70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 4000) ⟨execs _, dPr⟩
      (iteTrueNil (L := 412) hbIte (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, huc0])
        (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hxs_eq.symm ▸ hV, fun z _ _ _ _ _ => congrFun hm z⟩)
        (hL := by clear * -; simp [emitCSubHdr_length, ldSlotHi_length, emitCU64RegTag_length, stScr_length, emitUc5BytesLoop_length]))
      (ht := by omega)
  · have hbER : BlockAt p (o + 5)
        (emitCSubHdr 0x0a sUcL (o + 5) +++ ((ldSlotHi 83 xA +++ [.const xE 0x08]) +++
          (emitCU64RegTag (o + 84) +++ ((ldSlotHi 84 xA +++ [.const u1 0]) +++
            (iteCode (.eq xA u1) (emitCSubHdr 0x12 sAuthL (o + 157) +++ [.const u2 0] +++ stScr sCur u2)
              ([.const u2 2] ++ stScr sCur u2) (o + 156) ++ ([.const u4 5] ++ emitUc5BytesLoop (o + 242))))))) := by
      simpa only [List.append_assoc] using ite_else_blk (o' := o + 5) hbIte
    obtain ⟨hbSH, e1⟩ := blk_split (oB := o + 80) hbER
    obtain ⟨hbL83, e2⟩ := blk_split (oB := o + 84) e1 (ho := by simp [ldSlotHi_length])
    obtain ⟨hbU64, e3⟩ := blk_split (oB := o + 152) e2
    obtain ⟨hbL84, e4⟩ := blk_split (oB := o + 156) e3 (ho := by simp [ldSlotHi_length])
    obtain ⟨hbAIte, e5⟩ := blk_split (oB := o + 241) e4 (ho := by simp [emitCSubHdr_length, stScr_length])
    obtain ⟨hbC5, hbLp⟩ := blk_split (oB := o + 242) e5
    clear hbER e1 e2 e3 e4 e5
    let xs1 := xs0 ++ [0x0a#8] ++ leb ((v1UcRaw v1 bs).length % 2 ^ 64)
    let xs2 := xs1 ++ encU64Field 0x08#8 v1.ucEpoch
    have s1 := emitCSubHdr_det (spec := spec) (M := M) 0x0a#8 sUcL (o + 5) hbSH fp hp hpDyn q0
      hp_rev m_in m_pre xs0 (v1UcRaw v1 bs) hw (by decide) (by decide) (hsUL.trans hU_eq.symm) hfh
    have s2 : ∃ g, DetB (spec := spec) w M p (o + 80) 72
        (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs1 c ∧ V1Keep hp hp_rev m_pre c.data.mem) g
        (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c2 ∧ V1Keep hp hp_rev m_pre c2.data.mem) 430 := by
      refine detParamWit (fun c => c.data.mem) fun m1 ⟨cw, ⟨_, hM1⟩, hmw⟩ => ?_
      rw [hmw] at hM1
      have dL83 := v1Stream_ldSlotHi_const_det (spec := spec) (M := M) 83 xE 0x08 (o + 80) hbL83 fp hp hpDyn q0 hp_rev
        v1.ucEpoch m_in m1 xs1 hw (by decide) (by decide) (by decide) (by rfl) (by decide) hsl83 hfh
      obtain ⟨_, dU⟩ := emitCU64RegTag_det (spec := spec) (M := M) (o + 84) hbU64 fp hp hpDyn q0 hp_rev v1.ucEpoch m_in m1 xs1 0x08#8 hw huc_lt hfh
      exact seq_ex (t := 430) (lift_ex dL83 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
        (lift_ex dU (fun _ h => h) (fun _ _ _ ⟨hV, hk2⟩ => ⟨hV, fun z hz hne => (hk2 z hz hne).trans (hM1 z hz hne)⟩))
    let startIdx := if v1.authPresent = 1 then 0 else 2
    let xs3 := if v1.authPresent = 1 then xs2 ++ [0x12#8] ++ leb ((v1AuthRaw v1 bs).length % 2 ^ 64) else xs2
    have hxs_out_eq : xs3 ++ (([
        (0x0a#8, v1.authRoot), (0x12#8, v1.authMac),
        (0x1a#8, v1.b3), (0x22#8, v1.b4), (0x2a#8, v1.b5)].drop startIdx).flatMap
        fun ⟨tb, s⟩ => encBytesField tb (s.bytes bs)) = xs_out := by
      dsimp only [xs3, xs2, xs1, xs_out, startIdx]; simp only [huc1, ↓reduceIte]
      unfold v1UcRaw encSubMsg v1AuthRaw
      rcases (show v1.authPresent = 0 ∨ v1.authPresent = 1 by omega) with hap | hap <;> simp [hap, List.append_assoc]
    have s3 : ∃ g, DetB (spec := spec) w M p (o + 152) 90
        (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c2 ∧ V1Keep hp hp_rev m_pre c2.data.mem) g
        (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c3 ∧
          c3.data.regs u2 = startIdx ∧ c3.data.regs u4 = 5 ∧ c3.data.mem (hp + 128 + sCur) = startIdx ∧
          ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c3.data.mem z = m_pre z) 450 := by
      refine detParamWit (fun c => c.data.mem) fun m2 ⟨cw, ⟨hVw, hk2⟩, hmw⟩ => ?_
      rw [hmw] at hk2; have hhd2 := hVw.1.2.2.2.2.1; have hcur2 := hVw.1.2.2.2.2.2.1
      have dL84 := v1Stream_ldSlotHi_const_det (spec := spec) (M := M) 84 u1 0 (o + 152) hbL84 fp hp hpDyn q0 hp_rev
        v1.authPresent m_in m2 xs2 hw (by decide) (by decide) (by decide) (by rfl) (by decide) hsl84 hfh
      have sAIte : ∃ g, DetB (spec := spec) w M p (o + 156) 85
          (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c1 ∧ c1.data.mem = m2 ∧ c1.data.regs xA = v1.authPresent ∧ c1.data.regs u1 = 0) g
          (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c2 ∧ c2.data.regs u2 = startIdx ∧ c2.data.mem (hp + 128 + sCur) = startIdx ∧
            ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c2.data.mem z = m_pre z) 442 := by
        rcases (show v1.authPresent = 0 ∨ v1.authPresent = 1 by omega) with hap0 | hap1
        · have hxs3_eq : xs3 = xs2 := by simp [xs3, hap0]
          have hst_eq : startIdx = 2 := by simp [startIdx, hap0]
          have hThen := lift_ex (v1Stream_stConst_det (spec := spec) (M := M) 2 (o + 237) (ite_then_blk (o' := o + 237) hbAIte (ho := by simp [emitCSubHdr_length, stScr_length]))
              fp hp hpDyn q0 hp_rev m_in xs2 hw (by decide) hfh)
            (Pre' := fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c1 ∧ c1.data.mem = m2)
            (Post := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c2 ∧ c2.data.regs u2 = startIdx ∧ c2.data.mem (hp + 128 + sCur) = startIdx ∧
              ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c2.data.mem z = m_pre z)
            (fun _ h => h.1) (fun _ _ ⟨_, hm⟩ ⟨hV, hu2, hmem⟩ => by
              rw [hxs3_eq, hst_eq]; exact ⟨hV, hu2, by rw [hmem, Function.update_self], fun z hz h1 h2 => by rw [hmem, Function.update_of_ne h2, hm]; exact hk2 z hz h1⟩)
          exact detMonoEx (iteTrue (L := 85) hbAIte hThen (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hap0])
            (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩) (hoT := by simp [emitCSubHdr_length, stScr_length]) (hL := by simp [emitCSubHdr_length, stScr_length]))
            (fun _ h => h) (fun _ _ _ h => h) (by omega)
        · have hxs3_eq : xs3 = xs2 ++ [0x12#8] ++ leb ((v1AuthRaw v1 bs).length % 2 ^ 64) := by simp [xs3, hap1]
          have hst_eq : startIdx = 0 := by simp [startIdx, hap1]
          obtain ⟨hbASH, hbAS0⟩ := blk_split (oB := o + 232)
            (show BlockAt p (o + 157) (emitCSubHdr 0x12 sAuthL (o + 157) +++ ([.const u2 0] +++ stScr sCur u2)) by
              simpa only [List.append_assoc] using ite_else_blk (o' := o + 157) hbAIte)
          have hm2_aL : m2 (hp + 128 + sAuthL) = (v1AuthRaw v1 bs).length := ((hk2 _ (by somega) (by somega)).trans hsAL).trans hA_eq.symm
          have sASH := emitCSubHdr_det (spec := spec) (M := M) 0x12#8 sAuthL (o + 157) hbASH fp hp hpDyn q0 hp_rev m_in m2 xs2 (v1AuthRaw v1 bs) hw (by decide) (by decide) hm2_aL hfh
          have sAS0 := lift_ex (v1Stream_stConst_det (spec := spec) (M := M) 0 (o + 232) hbAS0 fp hp hpDyn q0 hp_rev m_in (xs2 ++ [0x12#8] ++ leb ((v1AuthRaw v1 bs).length % 2 ^ 64)) hw (by decide) hfh)
            (Pre' := fun cA => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs2 ++ [0x12#8] ++ leb ((v1AuthRaw v1 bs).length % 2 ^ 64)) cA ∧ V1Keep hp hp_rev m2 cA.data.mem)
            (Post := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c2 ∧ c2.data.regs u2 = startIdx ∧ c2.data.mem (hp + 128 + sCur) = startIdx ∧
              ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c2.data.mem z = m_pre z)
            (fun _ h => h.1) (fun _ _ ⟨_, hkA⟩ ⟨hV, hu2, hmem⟩ => by
              rw [hxs3_eq, hst_eq]; exact ⟨hV, hu2, by rw [hmem, Function.update_self], fun z hz h1 h2 => by rw [hmem, Function.update_of_ne h2]; exact (hkA z hz h1).trans (hk2 z hz h1)⟩)
          exact detMonoEx (iteFalse (L := 85) hbAIte (fun c pc' ⟨hV, hu2, hsC, hk⟩ => ⟨v1Stream_goto c pc' hV, hu2, hsC, hk⟩)
            (seq_ex sASH sAS0) (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hap1]) (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
            (hle := by simp [emitCSubHdr_length, stScr_length]) (hL := by simp [emitCSubHdr_length, stScr_length]))
            (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have dC5 : ∃ g, DetB (spec := spec) w M p (o + 241) 1
          (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c2 ∧ c2.data.regs u2 = startIdx ∧ c2.data.mem (hp + 128 + sCur) = startIdx ∧
            ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c2.data.mem z = m_pre z) g
          (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c3 ∧ c3.data.regs u2 = startIdx ∧ c3.data.regs u4 = 5 ∧ c3.data.mem (hp + 128 + sCur) = startIdx ∧
            ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → c3.data.mem z = m_pre z) 1 :=
        v1Str hbC5 (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
          (fun _ ⟨hV, hu2, hsC, hk⟩ => ⟨v1Stream_regOnly hV (by rfl), by det_simp [hu2], by det_simp [], hsC, hk⟩) rfl
      exact seq_ex (t := 450) (lift_ex dL84 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h)) (seq_ex sAIte dC5)
    obtain ⟨_, dLp⟩ := emitUc5BytesLoop_det (spec := spec) (M := M) (o + 242) hbLp
      bs v1 hb0 fp dst hp hpDyn x q0 hp_rev startIdx m0 m_in m_pre xs3 hw hdst_hb0
      hlow0 hBlob hs0 hv1V hsl85 hsl86 hsl87 hsl88 hsl89 hsl90 hsl91 hsl92 hsl93 hsl94
      (by dsimp only [startIdx]; split_ifs <;> decide) hfBs hfh
    rw [hxs_out_eq] at dLp
    have hxs0_le_3 : xs0.length ≤ xs3.length := by dsimp only [xs3, xs2, xs1]; split_ifs <;> simp
    have hxs3_le_out : xs3.length ≤ xs_out.length := by rw [← hxs_out_eq, List.length_append]; omega
    exact seq_ex (t := 70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 4000) ⟨execs _, dPr⟩
      (iteFalse (L := 412) hbIte (fun c pc' ⟨hV, hk⟩ => ⟨v1Stream_goto c pc' hV, hk⟩)
        (seq_ex s1 (seq_ex s2 (seq_ex s3 (lift_ex dLp
          (fun _ ⟨hV, hu2, hu4, hsC, hk⟩ => ⟨hV, hu2, hu4, hsC, fun z hz h1 h2 _ _ => hk z hz h1 h2⟩)
          (fun _ _ _ h => h)))))
        (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, huc1])
        (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
        (hle := by clear * -; simp [emitCSubHdr_length, ldSlotHi_length, emitCU64RegTag_length, stScr_length, emitUc5BytesLoop_length])
        (hL := by clear * -; simp [emitCSubHdr_length, ldSlotHi_length, emitCU64RegTag_length, stScr_length, emitUc5BytesLoop_length]))
      (ht := by omega)

private structure RepEmitSt where
  xs : Bytes
  l : List SliceRef
  ptr : Nat

private theorem repActiveProbe_det (o : Nat) (hb : BlockAt p o repActiveProbe)
    (fp hp hpDyn q0 hp_rev ptr : Nat) (m_in m_pre : Nat → Nat) (xs : Bytes)
    (hw : 64 ≤ w) (hsC : m_pre (hp + 128 + sCur) = ptr)
    (hfh : Fits w hp_rev) :
    let active := if 0 < 64000 - xs.length ∧ 0 < ptr then 1 else 0
    DetB (spec := spec) w M p o 11
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_pre)
      (execs repActiveProbe)
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs u3 = active ∧ c'.data.regs u4 = 0)
      11 := by
  intro active
  have hact_eq : (1 - (1 - (64000 - xs.length))) * (1 - (1 - ptr)) = active := by
    dsimp only [active]; by_cases h1 : 0 < 64000 - xs.length <;> by_cases h2 : 0 < ptr <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
    · rw [show 1 - (1 - (64000 - xs.length)) = 1 by omega, show 1 - (1 - ptr) = 1 by omega]
    · rw [show 1 - (1 - ptr) = 0 by omega, Nat.mul_zero]
    · rw [show 1 - (1 - (64000 - xs.length)) = 0 by omega, Nat.zero_mul]
    · rw [show 1 - (1 - (64000 - xs.length)) = 0 by omega, Nat.zero_mul]
  have hact_le : (1 - (1 - (64000 - xs.length))) * (1 - (1 - ptr)) ≤ 1 := by
    rw [hact_eq]; dsimp only [active]; split_ifs <;> decide
  refine (det_straight_len repActiveProbe o 11 hb rfl).mono'
    (fun c ⟨hV, hm⟩ => by
      have hxF := hV.1.2.2.2.1; have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
      have hsRem := hV.2.2.2.2.2.2.1
      det_simp [repActiveProbe, ldScr, sCur, hxF, hsRem, hm, hsC]; and_intros <;> fits_close)
    (fun c _ ⟨hV, hm⟩ _ => by
      have hxF := hV.1.2.2.2.1; have hsRem := hV.2.2.2.2.2.2.1
      exact ⟨v1Stream_regOnly hV (by rfl), hm,
        by det_simp [repActiveProbe, ldScr, sCur, hxF, hm, hsRem, hsC, hact_eq],
        by det_simp [repActiveProbe, ldScr]⟩) le_rfl

private theorem emitCRepSlices_det (o : Nat) (hb : BlockAt p o (emitCRepSlices o))
    (bs : Bytes) (l0 : List SliceRef) (tb : BitVec 8)
    (hb0 fp dst hp hpDyn x q0 hp_rev ptr0 : Nat) (m0 m_in m_pre : Nat → Nat)
    (xs0 : Bytes) (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hlV : ∀ s ∈ l0, s.Valid bs.length)
    (hSC0 : SliceChain m_pre (hpDyn + 5) hp_rev ptr0 l0)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let xs_final := xs0 ++ encRepSlices tb bs l0
    ∃ g, DetB (spec := spec) w M p o 184
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = ptr0 ∧ c.data.regs xE = tb.toNat) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_final c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 →
          c'.data.mem z = m_pre z)
      (70 * ((64000 - xs0.length) - (64000 - xs_final.length)) + 520) := by
  intro xs_final
  have hbR : BlockAt p o ((stScr sCur xA +++ stScr sTmp2 xE) +++ (repActiveProbe +++ emitCRepLoop (o + 17))) := by
    simpa only [emitCRepSlices, List.append_assoc] using hb
  obtain ⟨hbSt, r1⟩ := blk_split (oB := o + 6) hbR (ho := by simp [stScr_length])
  obtain ⟨hbPr0, hbLoop⟩ := blk_split (oB := o + 17) r1
  let rem_final := 64000 - xs_final.length
  let St : RepEmitSt → RAMCfg numRegs → Prop := fun a c =>
    a.xs ++ encRepSlices tb bs a.l = xs_final ∧ (∀ s ∈ a.l, s.Valid bs.length) ∧
    SliceChain m_pre (hpDyn + 5) hp_rev a.ptr a.l ∧ V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs c ∧
    c.data.mem (hp + 128 + sCur) = a.ptr ∧ c.data.mem (hp + 128 + sTmp2) = tb.toNat ∧
    c.data.regs u3 = (if 0 < 64000 - a.xs.length ∧ 0 < a.ptr then 1 else 0) ∧ c.data.regs u4 = 0 ∧
    ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
      z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 → c.data.mem z = m_pre z
  have sInit : ∃ g, DetB (spec := spec) w M p o 17
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = ptr0 ∧ c.data.regs xE = tb.toNat) g
      (fun _ c1 => St ⟨xs0, l0, ptr0⟩ c1) 17 := by
    let m1 := Function.update (Function.update m_pre (hp + 128 + sCur) ptr0) (hp + 128 + sTmp2) tb.toNat
    have dSt : DetB (spec := spec) w M p o 6
        (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
          c.data.regs xA = ptr0 ∧ c.data.regs xE = tb.toNat)
        (execs (stScr sCur xA +++ stScr sTmp2 xE))
        (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c1 ∧ c1.data.mem = m1) 6 :=
      (det_straight_len _ o 6 hbSt).mono'
        (fun c ⟨hV, _⟩ => by
          have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
          det_simp [stScr, sCur, sTmp2, hV.1.2.2.2.1]
          and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun c _ ⟨hV, hm, hxA, hxE⟩ _ => by
          have hmem1 : (execs (stScr sCur xA +++ stScr sTmp2 xE) c).data.mem = m1 := by
            det_simp [m1, stScr, sCur, sTmp2, hV.1.2.2.2.1, hm, hxA, hxE]
          exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
            rw [hmem1]; dsimp only [m1]; rw [Function.update_of_ne (by somega), Function.update_of_ne (by somega), hm]), hmem1⟩) le_rfl
    have hsC_m1 : m1 (hp + 128 + sCur) = ptr0 := by dsimp only [m1]; rw [Function.update_of_ne (scr_ne hp _ _), Function.update_self]
    exact seq_ex ⟨execs _, dSt⟩
      (lift_ex (repActiveProbe_det (spec := spec) (M := M) (o + 6) hbPr0 fp hp hpDyn q0 hp_rev
          ptr0 m_in m1 xs0 hw hsC_m1 (fits_rev_of_emit hfh (by omega)))
        (fun _ h => h) (fun _ _ _ ⟨hV, hm1, hu3, hu4⟩ =>
          ⟨rfl, hlV, hSC0, hV, hm1 ▸ hsC_m1, by rw [hm1]; dsimp only [m1]; exact Function.update_self ..,
           hu3, hu4, fun z _ _ h2 _ _ h5 => by rw [hm1]; dsimp only [m1]; rw [Function.update_of_ne h5, Function.update_of_ne h2]⟩))
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 165 (by simpa [emitCRepLoop, show o + 17 + 167 = o + 17 + 165 + 2 by omega] using hbLoop)
  let repNodePre : List (RAMInstr numRegs) :=
    ldScr sCur u2 +++ [.load u1 u2, .const u4 1, .bin .add u3 u2 u4, .load xA u3, .bin .add u3 u3 u4, .load u3 u3] +++
    stScr sCur u3 +++ stScr sTmp0 u1 +++ stScr sTmp1 xA +++ ldScr sTmp2 xE
  obtain ⟨hbNPr, rB⟩ := blk_split (oB := o + 39)
    (show BlockAt p (o + 18) (repNodePre ++ (emitCSliceUncond (o + 39) ++ repActiveProbe)) by
      simpa only [emitCRepBody, repNodePre, List.append_assoc, show o + 18 + 21 = o + 39 by omega] using hbBody)
    (ho := by simp [repNodePre, ldScr_length, stScr_length])
  obtain ⟨hbSl, hbPrB⟩ := blk_split (oB := o + 172) rB
  clear hbLoop hbBody rB
  let meas : RepEmitSt → Nat := fun a => if 0 < 64000 - a.xs.length then a.l.length else 0
  let cost : RepEmitSt → Nat := fun a =>
    70 * ((64000 - a.xs.length) - rem_final) + (if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1)
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := o + 17) (lb := 165)
    (.eq u3 u4) St meas cost hbr hjmp (fun _ _ _ h => h)
    (fun a hm0 => ⟨by dsimp only [cost]; split_ifs <;> omega, fun c _ ⟨_, _, hSC, _, _, _, hu3, hu4, _⟩ => by
      dsimp only [meas] at hm0; by_cases hrem : 0 < 64000 - a.xs.length
      · simp only [hrem, ↓reduceIte] at hm0; rw [List.eq_nil_of_length_eq_zero hm0] at hSC
        have hptr0 : a.ptr = 0 := hSC
        simp [condHolds, hu3, hu4, hptr0]
      · simp [condHolds, hu3, hu4, hrem]⟩)
    (fun a hpos => ?_) ⟨xs0, l0, ptr0⟩
  · obtain ⟨a_end, hend0, gL, hgL⟩ := hWh
    exact seq_ex (t := 70 * ((64000 - xs0.length) - rem_final) + 520) sInit
      (lift_ex hgL (fun _ h => h) (fun _ _ _ ⟨happ, _, _, hV, _, _, _, _, hk⟩ => by
        dsimp only [meas] at hend0; by_cases hrem : 0 < 64000 - a_end.xs.length
        · simp only [hrem, ↓reduceIte] at hend0
          rw [List.eq_nil_of_length_eq_zero hend0] at happ; simp only [encRepSlices, List.flatMap_nil, List.append_nil] at happ
          exact ⟨happ ▸ hV, hk⟩
        · exact ⟨happ ▸ v1Stream_append_of_clamped (encRepSlices tb bs a_end.l) (by omega) hV, hk⟩))
      (ht := by dsimp only [cost]; split_ifs <;> omega)
  · dsimp only [meas] at hpos
    by_cases hrem_pos : 0 < 64000 - a.xs.length
    swap
    · simp [hrem_pos] at hpos
    simp only [hrem_pos, ↓reduceIte] at hpos
    cases hl_eq : a.l with
    | nil => simp [hl_eq] at hpos
    | cons s rest =>
      refine ⟨fun c _ ⟨_, _, hSC, _, _, _, hu3, hu4, _⟩ => by
        rw [hl_eq] at hSC; have : 0 < a.ptr := by have := hSC.1; omega
        simp [condHolds, hu3, hu4, hrem_pos, this], ?_⟩
      by_cases hA_ok : a.xs ++ encRepSlices tb bs (s :: rest) = xs_final ∧
          (∀ s' ∈ s :: rest, s'.Valid bs.length) ∧ SliceChain m_pre (hpDyn + 5) hp_rev a.ptr (s :: rest)
      swap
      · have hca0 : (if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1) = 500 := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hrem_pos, hl_eq ▸ List.cons_ne_nil s rest⟩ h
        have hcnil : (if 0 < 64000 - a.xs.length ∧ ([] : List SliceRef) ≠ [] then 500 else 1) = 1 := by
          split_ifs with h
          · exact absurd rfl h.2
          · rfl
        refine ⟨⟨a.xs, [], 0⟩, 0, id, by dsimp only [meas]; simp [hrem_pos, hl_eq],
          by dsimp only [cost]; rw [hca0, hcnil]; omega,
          (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + 18) 165 0 id (fun _ _ => False)).mono'
            (fun _ ⟨h1, h2, h3, _⟩ => by rw [hl_eq] at h1 h2 h3; exact hA_ok ⟨h1, h2, h3⟩)
            (fun _ _ _ h => h.elim) le_rfl⟩
      obtain ⟨happ_a, hval_a, hptr_lo, hptr_hi, hm_pos, hm_len, hSC_rest⟩ := hA_ok
      have hsV : s.Valid bs.length := hval_a s (.head _)
      let next_ptr := m_pre (a.ptr + 2)
      let xs' := a.xs ++ encBytesUncond tb (s.bytes bs)
      let a' : RepEmitSt := ⟨xs', rest, next_ptr⟩
      have happ' : xs' ++ encRepSlices tb bs rest = xs_final := by
        dsimp only [xs']; simpa only [encRepSlices, List.flatMap_cons, List.append_assoc] using happ_a
      have hlen_final_ge : xs'.length ≤ xs_final.length := by have hh := congrArg List.length happ'; rw [List.length_append] at hh; omega
      have hlen_xs' : xs'.length = a.xs.length + (1 + lebLen64 s.len + s.len) := by
        dsimp only [xs']; rw [List.length_append, encBytesUncond_length, sliceRef_bytes_length hsV]; unfold bytesUncondLen; omega
      let rem_mid := 64000 - (a.xs.length + 1 + lebLen64 s.len)
      let tB := 93 + 39 * lebLen64 s.len + 38 * min rem_mid s.len
      have hcost_le : tB + 2 + cost a' ≤ cost a := by
        have hll10 := leb_len_mod64 s.len; have hll1 := leb_pos (s.len % 2 ^ 64)
        have hca : (if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1) = 500 := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hrem_pos, hl_eq ▸ List.cons_ne_nil s rest⟩ h
        dsimp only [cost, a', tB, rem_mid, rem_final]; rw [hca]; unfold lebLen64 at hlen_xs' ⊢
        by_cases hrem1 : 0 < 64000 - xs'.length
        · rw [Nat.min_eq_right (by omega : s.len ≤ _)]; split_ifs <;> omega
        · have hrf0 : 64000 - xs_final.length = 0 := by omega
          have hmin_le : min (64000 - (a.xs.length + 1 + (leb (s.len % 2 ^ 64)).length)) s.len ≤ 64000 - a.xs.length :=
            le_trans (Nat.min_le_left _ _) (by omega)
          simp only [hrem1, false_and, ↓reduceIte, hrf0]; omega
      refine ⟨a', tB, ?_⟩
      suffices hEx : ∃ gB, DetB (spec := spec) w M p (o + 18) 165 (St a) gB (fun _ c' => St a' c') tB by
        obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by dsimp only [meas, a']; rw [hl_eq]; split_ifs <;> simp, hcost_le, hgB⟩
      refine detParamWit (fun c => c.data.mem) fun m_c ⟨cw, ⟨_, _, _, hVw, hsC_c, hsT2_c, _, _, hk_c⟩, hmw⟩ => ?_
      rw [hmw] at hsC_c hsT2_c hk_c; have hhd_c := hVw.1.2.2.2.2.1; have hcur_c := hVw.1.2.2.2.2.2.1
      have hm_c_p0 : m_c a.ptr = s.pos := (hk_c a.ptr (by omega) (by omega) (by somega) (by somega) (by somega) (by somega)).trans hm_pos
      have hm_c_p1 : m_c (a.ptr + 1) = s.len := (hk_c (a.ptr + 1) (by omega) (by omega) (by somega) (by somega) (by somega) (by somega)).trans hm_len
      have hm_c_p2 : m_c (a.ptr + 2) = next_ptr := hk_c (a.ptr + 2) (by omega) (by omega) (by somega) (by somega) (by somega) (by somega)
      let m_np := Function.update (Function.update (Function.update m_c (hp + 128 + sCur) next_ptr) (hp + 128 + sTmp0) s.pos) (hp + 128 + sTmp1) s.len
      have dNPr : ∃ g, DetB (spec := spec) w M p (o + 18) 21
          (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs c ∧ c.data.mem = m_c) g
          (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev a.xs c1 ∧ c1.data.mem = m_np ∧ c1.data.regs xE = tb.toNat) 21 :=
        v1Str hbNPr (fun _ ⟨hV, hm⟩ => by
            have hsC' : _ = a.ptr := hm ▸ hsC_c
            det_simp [repNodePre, ldScr, stScr, sCur, sTmp0, sTmp1, sTmp2, hV.1.2.2.2.1, hsC']
            and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
          (fun c ⟨hV, hm⟩ => by
            have hsC' : _ = a.ptr := hm ▸ hsC_c
            have hmem1 : (execs repNodePre c).data.mem = m_np := by
              det_simp [m_np, repNodePre, ldScr, stScr, sCur, sTmp0, sTmp1, sTmp2, hV.1.2.2.2.1, hm, hsC', hm_c_p0, hm_c_p1, show a.ptr + 1 + 1 = a.ptr + 2 by omega, hm_c_p2]
            exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem1]; dsimp only [m_np]; simp (discharger := somega) only [Function.update_of_ne, hm]),
              hmem1, by det_simp [repNodePre, ldScr, stScr, sCur, sTmp0, sTmp1, sTmp2, hV.1.2.2.2.1, hm, hsC', hm_c_p0, hm_c_p1, show a.ptr + 1 + 1 = a.ptr + 2 by omega, hm_c_p2]
                        simp (discharger := omega) only [ite_eq_right]; exact hsT2_c⟩) (by simp [repNodePre, ldScr, stScr])
      have hsT0_np : m_np (hp + 128 + sTmp0) = s.pos := by dsimp only [m_np]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self]
      obtain ⟨gSl, dSl⟩ := emitCSliceUncond_det (spec := spec) (M := M) (o + 39) hbSl bs s tb
        hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m_np a.xs hw hdst_hb0 hlow0 hBlob hs0
        hsV hsT0_np (by dsimp only [m_np]; exact Function.update_self ..) hfBs hfh
      have sPrB : ∃ g, DetB (spec := spec) w M p (o + 172) 11
          (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs' c2 ∧ V1Keep hp hp_rev m_np c2.data.mem) g (fun _ c' => St a' c') 11 := by
        refine detParamWit (fun c => c.data.mem) fun m2 ⟨cw2, ⟨_, hM2⟩, hmw2⟩ => ?_
        rw [hmw2] at hM2
        have hsC2 : m2 (hp + 128 + sCur) = next_ptr := by rw [hM2 _ (by somega) (by somega)]; dsimp only [m_np]; simp (discharger := somega) only [Function.update_of_ne, Function.update_self]
        have hsT2_2 : m2 (hp + 128 + sTmp2) = tb.toNat := by rw [hM2 _ (by somega) (by somega)]; dsimp only [m_np]; simp (discharger := somega) only [Function.update_of_ne]; exact hsT2_c
        exact lift_ex (repActiveProbe_det (spec := spec) (M := M) (o + 172) hbPrB fp hp hpDyn q0 hp_rev next_ptr m_in m2 xs' hw hsC2 (fits_rev_of_emit hfh (by omega)))
          (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩)
          (fun _ _ _ ⟨hV, hm', hu3, hu4⟩ =>
            ⟨happ', fun s' hs' => hval_a s' (.tail _ hs'), hSC_rest, hV, hm' ▸ hsC2, hm' ▸ hsT2_2, hu3, hu4,
             fun z hz h1 h2 h3 h4 h5 => by rw [hm', hM2 z hz h1]; dsimp only [m_np]; simp (discharger := somega) only [Function.update_of_ne]; exact hk_c z hz h1 h2 h3 h4 h5⟩)
      exact seq_ex (t := tB) (detMonoEx dNPr (fun _ ⟨⟨_, _, _, hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
        (seq_ex ⟨gSl, dSl⟩ sPrB) (ht := by dsimp only [tB, rem_mid]; omega)

private theorem loadDecKeyByte_det (o : Nat) (hb : BlockAt p o loadDecKeyByte)
    (v1 : FlatV1) (fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat)
    (hw : 64 ≤ w) (hvt11 : v1.varTag ≤ 11) (hsl81 : m_in (hp + 81) = v1.varTag)
    (hfh : Fits w hp_rev) :
    DetB (spec := spec) w M p o 23
      (fun c => OutInv fp hp hpDyn q0 m_in hp_rev c ∧ BitRegs w c ∧ c.data.mem = m_pre ∧
        c.data.regs xA = v1.decPresent)
      (execs loadDecKeyByte)
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_rev c' ∧ BitRegs w c' ∧ c'.data.mem = m_pre ∧
        c'.data.regs xA = v1.decPresent ∧
        c'.data.regs xD = c.data.regs xD ∧
        c'.data.regs xP = c.data.regs xP ∧
        (v1DecTag v1.varTag ≠ 0 →
          c'.data.regs xE = (BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)).toNat))
      23 := by
  refine (det_straight_len loadDecKeyByte o 23 hb rfl).mono'
    (fun c ⟨hI, _, _, _⟩ => by
      have hxF := hI.2.2.2.1; have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
      have hs81' : c.data.mem (hp + 128 - 47) = v1.varTag := by
        rw [show hp + 128 - 47 = hp + 81 by omega]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl81
      rcases (show v1.varTag = 0 ∨ v1.varTag = 1 ∨ v1.varTag = 2 ∨ v1.varTag = 3 ∨
          v1.varTag = 4 ∨ v1.varTag = 5 ∨ v1.varTag = 6 ∨ v1.varTag = 7 ∨
          v1.varTag = 8 ∨ v1.varTag = 9 ∨ v1.varTag = 10 ∨ v1.varTag = 11 by omega) with
        h | h | h | h | h | h | h | h | h | h | h | h <;>
        (rw [h] at hs81'; det_simp [loadDecKeyByte, ldSlotHi, hxF, hs81']; and_intros <;> fits_close))
    (fun c _ ⟨hI, hB, hm, hxA⟩ _ => by
      have hxF := hI.2.2.2.1
      have hs81' : c.data.mem (hp + 128 - 47) = v1.varTag := by
        rw [show hp + 128 - 47 = hp + 81 by omega]; exact (hI.2.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hsl81
      refine ⟨outInv_regOnly hI (by rfl), bitRegs_avoid hB (by rfl), hm,
        by det_simp [loadDecKeyByte, ldSlotHi, hxA], by det_simp [loadDecKeyByte, ldSlotHi],
        by det_simp [loadDecKeyByte, ldSlotHi], fun hne => ?_⟩
      det_simp [loadDecKeyByte, ldSlotHi, hxF, hs81']
      rcases (show v1.varTag = 0 ∨ v1.varTag = 1 ∨ v1.varTag = 2 ∨ v1.varTag = 3 ∨
          v1.varTag = 4 ∨ v1.varTag = 5 ∨ v1.varTag = 6 ∨ v1.varTag = 7 ∨
          v1.varTag = 8 ∨ v1.varTag = 9 ∨ v1.varTag = 10 ∨ v1.varTag = 11 by omega) with
        h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h, v1DecTag] at hne ⊢) le_rfl

/-! #### Stage 1c (Part 3): `emitV1EncDec`, `buildOptV1`, and `spqrSplitOut_some_det` -/

private theorem emitPhaseScLoop_det (oL : Nat) (hb : BlockAt p oL (emitPhaseScLoop oL))
    (v1 : FlatV1) (phase fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat)
    (xs0 : Bytes) (hw : 64 ≤ w) (hph : phase < 2)
    (hencIdx_lt : v1.encIdx < 2 ^ 32)
    (hdecNeed_lt : v1.decPtsNeeded < 2 ^ 32)
    (hdecPol_lt : v1.decPolys < 2 ^ 32)
    (hsl96 : m_in (hp + 96) = v1.encIdx)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded)
    (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsT3 : m_pre (hp + 128 + sTmp3) = 0)
    (hsSO : m_pre (hp + 128 + sSndOpt) = if phase = 0 then 32 else 28)
    (hsSd : m_pre (hp + 128 + sSide) = if phase = 0 then 1 else 2)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let scBytes := if phase = 0 then encU64Field 0x08#8 v1.encIdx
      else encU64Field 0x08#8 v1.decPtsNeeded ++ encU64Field 0x10#8 v1.decPolys
    ∃ g, DetB (spec := spec) w M p oL 93
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs u2 = 0 ∧ c.data.regs u4 = (if phase = 0 then 1 else 2)) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ scBytes) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sTmp3 →
          c'.data.mem z = m_pre z)
      920 := by
  intro scBytes
  let cnt := if phase = 0 then 1 else 2
  let baseOff := if phase = 0 then 32 else 28
  let flds : List (BitVec 8 × Nat) :=
    if phase = 0 then [(0x08#8, v1.encIdx)]
    else [(0x08#8, v1.decPtsNeeded), (0x10#8, v1.decPolys)]
  have hflds_len : flds.length = cnt := by dsimp only [flds, cnt]; split_ifs <;> rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 91 (by simpa [emitPhaseScLoop, show oL + 93 = oL + 91 + 2 by omega] using hb)
  let scPre : List (RAMInstr numRegs) := ldScr sTmp3 u2 +++ ldScr sSndOpt u3 +++
    [.bin .sub u3 u3 u2, .bin .sub u5 xF u3, .load xA u5, .const u4 8, .bin .mul xE u2 u4, .bin .add xE xE u4]
  let scInc : List (RAMInstr numRegs) := ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4
  obtain ⟨hbPr, r1⟩ := blk_split (oB := oL + 13)
    (show BlockAt p (oL + 1) (scPre +++ (emitCU64RegTag (oL + 13) +++ scInc)) by
      simpa only [emitPhaseScBody, scPre, scInc, List.append_assoc, show oL + 1 + 12 = oL + 13 by omega] using hbBody)
    (ho := by simp [scPre, ldScr_length])
  obtain ⟨hbU, hbInc⟩ := blk_split (oB := oL + 81) r1
  clear hb hbBody r1
  let xsAt : Nat → Bytes := fun idx => xs0 ++ ((flds.take idx).flatMap fun ⟨tb, u⟩ => encU64Field tb u)
  have hxs0 : xsAt 0 = xs0 := by simp [xsAt]
  have hxs_cnt : xsAt cnt = xs0 ++ scBytes := by dsimp only [xsAt, flds, cnt, scBytes]; rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl <;> simp
  let St : Nat → RAMCfg numRegs → Prop := fun idx c =>
    idx ≤ cnt ∧ V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c ∧ c.data.regs u2 = idx ∧ c.data.regs u4 = cnt ∧
    c.data.mem (hp + 128 + sTmp3) = idx ∧ ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sTmp3 → c.data.mem z = m_pre z
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := oL) (lb := 91)
    (.eq u2 u4) St (fun idx => cnt - idx) (fun idx => 455 * (cnt - idx) + 1) hbr hjmp (fun _ _ _ h => h)
    (fun idx hm0 => ⟨by omega, fun _ _ ⟨hle, _, hu2, hu4, _⟩ => by have : idx = cnt := (by omega); simp [condHolds, hu2, hu4, this]⟩)
    (fun idx hpos => ?_) 0
  · obtain ⟨idx_end, hend0, gL, hgL⟩ := hWh
    exact lift_ex (hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [cnt]; split_ifs <;> omega))
      (fun _ ⟨hV, hm, hu2, hu4⟩ => ⟨by dsimp only [cnt]; split_ifs <;> omega, hxs0.symm ▸ hV, hu2, hu4, hm ▸ hsT3, fun z _ _ _ => congrFun hm z⟩)
      (fun _ _ _ ⟨hle, hV, _, _, _, hk⟩ => by have heq : idx_end = cnt := (by omega); subst heq; exact ⟨hxs_cnt ▸ hV, hk⟩)
  · have hidx_lt : idx < cnt := by omega
    refine ⟨fun _ _ ⟨_, _, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega, ?_⟩
    let p_i := flds[idx]'(by rw [hflds_len]; exact hidx_lt); let tb_i := p_i.1; let u_i := p_i.2
    have hxs_succ : xsAt (idx + 1) = xsAt idx ++ encU64Field tb_i u_i := by
      dsimp only [xsAt, flds, p_i, tb_i, u_i, cnt] at hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
      · obtain rfl : idx = 0 := (by simp at hidx_lt; omega); simp
      · rcases (show idx = 0 ∨ idx = 1 by simp at hidx_lt; omega) with rfl | rfl <;> simp [List.append_assoc]
    have hu_lt : u_i < 2 ^ 64 := by
      dsimp only [flds, p_i, u_i, cnt] at hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
      · obtain rfl : idx = 0 := (by simp at hidx_lt; omega); exact lt_trans hencIdx_lt (by decide)
      · rcases (show idx = 0 ∨ idx = 1 by simp at hidx_lt; omega) with rfl | rfl
        · exact lt_trans hdecNeed_lt (by decide)
        · exact lt_trans hdecPol_lt (by decide)
    have hslot_u : m_in (hp + (128 - (baseOff - idx))) = u_i := by
      dsimp only [flds, p_i, u_i, baseOff, cnt] at hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
      · obtain rfl : idx = 0 := (by simp at hidx_lt; omega); exact hsl96
      · rcases (show idx = 0 ∨ idx = 1 by simp at hidx_lt; omega) with rfl | rfl
        · exact hsl100
        · exact hsl101
    have htb_nat : idx * 8 + 8 = tb_i.toNat := by
      dsimp only [flds, p_i, tb_i, cnt] at hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
      · obtain rfl : idx = 0 := (by simp at hidx_lt; omega); rfl
      · rcases (show idx = 0 ∨ idx = 1 by simp at hidx_lt; omega) with rfl | rfl <;> rfl
    refine ⟨idx + 1, 450, ?_⟩
    suffices hEx : ∃ gB, DetB (spec := spec) w M p (oL + 1) 91 (St idx) gB (fun _ c' => St (idx + 1) c') 450 by
      obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by omega, by omega, hgB⟩
    refine detParamWit (fun c => c.data.mem) fun m_i ⟨cw, ⟨_, hVw, _, _, hsT_i, hk_i⟩, hmw⟩ => ?_
    rw [hmw] at hsT_i hk_i; have hhd_i := hVw.1.2.2.2.2.1; have hcur_i := hVw.1.2.2.2.2.2.1
    have hsSO_i : m_i (hp + 128 + sSndOpt) = baseOff := (hk_i _ (by somega) (by somega) (scr_ne hp _ _)).trans hsSO
    have hbo : idx < baseOff ∧ baseOff ≤ 32 := by
      dsimp only [baseOff, cnt] at hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hidx_lt ⊢ <;> omega
    have dPr : ∃ g, DetB (spec := spec) w M p (oL + 1) 12 (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c ∧ c.data.mem = m_i) g
        (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = u_i ∧ c1.data.regs xE = tb_i.toNat) 12 :=
      v1Str hbPr (fun _ ⟨hV, hm⟩ => by
          have h1 : _ = idx := hm ▸ hsT_i; have h2 : _ = baseOff := hm ▸ hsSO_i
          det_simp [scPre, ldScr, sTmp3, sSndOpt, hV.1.2.2.2.1, h1, h2]
          and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun c ⟨hV, hm⟩ => by
          have hsl_c : c.data.mem (hp + 128 - (baseOff - idx)) = u_i := by
            rw [show hp + 128 - (baseOff - idx) = hp + (128 - (baseOff - idx)) by omega]; exact (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by somega)).trans hslot_u
          exact ⟨v1Stream_regOnly hV (by rfl), hm,
            by det_simp [scPre, ldScr, sTmp3, sSndOpt, hV.1.2.2.2.1, hm, hsT_i, hsSO_i, hsl_c],
            by det_simp [scPre, ldScr, sTmp3, sSndOpt, hV.1.2.2.2.1, hm, hsT_i, htb_nat]⟩) (by simp [scPre, ldScr])
    obtain ⟨gU, dU⟩ := emitCU64RegTag_det (spec := spec) (M := M) (oL + 13) hbU fp hp hpDyn q0 hp_rev u_i m_in m_i (xsAt idx) tb_i hw hu_lt hfh
    rw [← hxs_succ] at dU
    have hc_le : cnt ≤ 2 := by dsimp only [cnt]; split_ifs <;> decide
    have sInc := lift_ex (v1Stream_incScrLd_det (spec := spec) (M := M) (oL + 81) hbInc fp hp hpDyn q0 hp_rev idx cnt m_in (xsAt (idx + 1)) hw (by omega) hfh)
      (Pre' := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt (idx + 1)) c2 ∧ V1Keep hp hp_rev m_i c2.data.mem)
      (Post := St (idx + 1))
      (fun _ ⟨hV, hk2⟩ => ⟨hV, (hk2 _ (by somega) (by somega)).trans hsT_i,
        (hk2 _ (by somega) (by somega)).trans ((hk_i _ (by somega) (by somega) (scr_ne hp 29 16)).trans hsSd)⟩)
      (fun _ _ ⟨_, hk2⟩ ⟨hV, hu2, hu4, hmem'⟩ => ⟨by omega, hV, hu2, hu4, by rw [hmem', Function.update_self],
        fun z hz h1 h2 => by rw [hmem', Function.update_of_ne h2, hk2 z hz h1]; exact hk_i z hz h1 h2⟩)
    exact seq_ex (t := 450) (detMonoEx dPr (fun _ ⟨⟨_, hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h)) (seq_ex ⟨gU, dU⟩ sInc)

private theorem emitPhaseRepLoop_det (oL : Nat) (hb : BlockAt p oL (emitPhaseRepLoop oL))
    (bs : Bytes) (v1 : FlatV1) (phase hb0 fp dst hp hpDyn x q0 hp_rev : Nat)
    (m0 m_in m_pre : Nat → Nat) (xs0 : Bytes)
    (hw : 64 ≤ w) (hph : phase < 2) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hvPts : ∀ s ∈ v1.encPts, s.Valid bs.length)
    (hvPol : ∀ s ∈ v1.encPolys, s.Valid bs.length)
    (hvDec : ∀ s ∈ v1.decPts, s.Valid bs.length)
    (hSC0 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPtsFwd)) v1.encPts)
    (hSC1 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPolFwd)) v1.encPolys)
    (hSC2 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sDecFwd)) v1.decPts)
    (hsT3 : m_pre (hp + 128 + sTmp3) = if phase = 0 then 0 else 2)
    (hsSd : m_pre (hp + 128 + sSide) = if phase = 0 then 2 else 3)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let repBytes := if phase = 0 then
      encRepSlices 0x12#8 bs v1.encPts ++ encRepSlices 0x1a#8 bs v1.encPolys
      else encRepSlices 0x1a#8 bs v1.decPts
    let xs_out := xs0 ++ repBytes
    ∃ g, DetB (spec := spec) w M p oL 211
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs u2 = (if phase = 0 then 0 else 2) ∧
        c.data.regs u4 = (if phase = 0 then 2 else 3)) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_out c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → c'.data.mem z = m_pre z)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 1120) := by
  intro repBytes xs_out
  let loIdx := if phase = 0 then 0 else 2
  let hiIdx := if phase = 0 then 2 else 3
  let r3 : List (BitVec 8 × List SliceRef) :=
    [(0x12#8, v1.encPts), (0x1a#8, v1.encPolys), (0x1a#8, v1.decPts)]
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 209 (by simpa [emitPhaseRepLoop, show oL + 211 = oL + 209 + 2 by omega] using hb)
  let rpPre : List (RAMInstr numRegs) := ldScr sTmp3 u2 +++
    [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5, .const u4 1,
     .bin .sub u3 u4 u2, .bin .sub u3 u4 u3, .const u4 8, .bin .mul u3 u3 u4, .const xE 18, .bin .add xE xE u3]
  let rpInc : List (RAMInstr numRegs) := ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4
  obtain ⟨hbPr, r1⟩ := blk_split (oB := oL + 15)
    (show BlockAt p (oL + 1) (rpPre ++ (emitCRepSlices (oL + 15) ++ rpInc)) by
      simpa only [emitPhaseRepBody, rpPre, rpInc, List.append_assoc, show oL + 1 + 14 = oL + 15 by omega] using hbBody)
    (ho := by simp [rpPre, ldScr_length])
  obtain ⟨hbRS, hbInc⟩ := blk_split (oB := oL + 199) r1
  clear hb hbBody r1
  let xsAt : Nat → Bytes := fun idx =>
    xs0 ++ (((r3.drop loIdx).take (idx - loIdx)).flatMap fun ⟨tb, l⟩ => encRepSlices tb bs l)
  have hxs_lo : xsAt loIdx = xs0 := by simp [xsAt]
  have hxs_hi : xsAt hiIdx = xs_out := by
    dsimp only [xsAt, xs_out, repBytes, r3, loIdx, hiIdx]
    rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl <;>
      simp
  have hxs_out_tail : ∀ idx, loIdx ≤ idx → idx ≤ hiIdx →
      xsAt idx ++ (((r3.drop idx).take (hiIdx - idx)).flatMap fun ⟨tb, l⟩ => encRepSlices tb bs l) =
        xs_out := by
    intro idx h1 h2
    dsimp only [xsAt, xs_out, repBytes, r3, loIdx, hiIdx] at h1 h2 ⊢
    rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
    · rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by simp at h1 h2; omega) with rfl | rfl | rfl <;>
        simp [List.append_assoc]
    · rcases (show idx = 2 ∨ idx = 3 by simp at h1 h2; omega) with rfl | rfl <;>
        simp
  let St : Nat → RAMCfg numRegs → Prop := fun idx c =>
    loIdx ≤ idx ∧ idx ≤ hiIdx ∧
    V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c ∧
    c.data.regs u2 = idx ∧ c.data.regs u4 = hiIdx ∧
    c.data.mem (hp + 128 + sTmp3) = idx ∧
    ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
      ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → c.data.mem z = m_pre z
  let rem_final := 64000 - xs_out.length
  let cost : Nat → Nat := fun idx =>
    70 * ((64000 - (xsAt idx).length) - rem_final) + 550 * (hiIdx - idx) + 1
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := oL) (lb := 209)
    (.eq u2 u4) St (fun idx => hiIdx - idx) cost hbr hjmp
    (fun _ _ _ h => h)
    (fun idx hm0 => ⟨by dsimp only [cost]; omega, fun c _ ⟨_, hle, _, hu2, hu4, _⟩ => by
      have : idx = hiIdx := by omega
      simp [condHolds, hu2, hu4, this]⟩)
    (fun idx hpos => ?_)
    loIdx
  · obtain ⟨idx_end, hend0, gL, hgL⟩ := hWh
    exact lift_ex
      (hgL.mono' (fun _ h => h) (fun _ _ _ h => h)
        (by dsimp only [cost, rem_final, hiIdx, loIdx]; rw [hxs_lo]; split_ifs <;> omega))
      (fun _ ⟨hV, hm, hu2, hu4⟩ =>
        ⟨le_rfl, by dsimp only [loIdx, hiIdx]; split_ifs <;> omega,
         hxs_lo.symm ▸ hV, hu2, hu4, hm ▸ hsT3,
         fun z _ _ _ _ => congrFun hm z⟩)
      (fun _ _ _ ⟨_, hle, hV, _, _, _, hk⟩ => by
        have heq : idx_end = hiIdx := by omega
        subst heq; exact ⟨hxs_hi ▸ hV, hk⟩)
  · have hidx_lt : idx < hiIdx := by omega
    have hhi_le3 : hiIdx ≤ 3 := by dsimp only [hiIdx]; split_ifs <;> decide
    refine ⟨fun c _ ⟨_, _, _, hu2, hu4, _⟩ => by
      simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega, ?_⟩
    by_cases hIdx_ge : loIdx ≤ idx
    swap
    · refine ⟨hiIdx, 0, id, by omega, by dsimp only [cost, rem_final]; rw [hxs_hi]; omega,
        (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 209 0 id
          (fun _ _ => False)).mono' (fun _ h => hIdx_ge h.1) (fun _ _ _ h => h.elim) le_rfl⟩
    let p_i := r3[idx]'(by simp [r3]; omega)
    let tb_i := p_i.1
    let l_i := p_i.2
    have hxs_succ : xsAt (idx + 1) = xsAt idx ++ encRepSlices tb_i bs l_i := by
      dsimp only [xsAt, r3, p_i, tb_i, l_i, loIdx, hiIdx] at hIdx_ge hidx_lt ⊢
      rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
      · rcases (show idx = 0 ∨ idx = 1 by simp at hidx_lt; omega) with rfl | rfl <;>
          simp [List.append_assoc]
      · obtain rfl : idx = 2 := by simp at hIdx_ge hidx_lt; omega
        simp
    have hlen_next_le : (xsAt (idx + 1)).length ≤ xs_out.length := by
      have hh := congrArg List.length (hxs_out_tail (idx + 1) (by somega) (by somega))
      rw [List.length_append] at hh; omega
    have hlV_i : ∀ s ∈ l_i, s.Valid bs.length := by
      dsimp only [r3, p_i, l_i]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl
      · exact hvPts
      · exact hvPol
      · exact hvDec
    have htb_nat : 18 + (1 - (1 - idx)) * 8 = tb_i.toNat := by
      dsimp only [r3, p_i, tb_i]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> rfl
    let tStep := 70 * ((64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length)) + 545
    have hcost_step : tStep + 2 + cost (idx + 1) ≤ cost idx := by
      dsimp only [tStep, cost, rem_final]
      have hmono : (xsAt idx).length ≤ (xsAt (idx + 1)).length := by
        calc (xsAt idx).length
            ≤ (xsAt idx).length + (encRepSlices tb_i bs l_i).length := Nat.le_add_right _ _
          _ = (xsAt (idx + 1)).length := by rw [← List.length_append, ← hxs_succ]
      omega
    refine ⟨idx + 1, tStep, ?_⟩
    suffices hEx : ∃ gB, DetB (spec := spec) w M p (oL + 1) 209 (St idx) gB
        (fun _ c' => St (idx + 1) c') tStep by
      obtain ⟨gB, hgB⟩ := hEx
      exact ⟨gB, by omega, hcost_step, hgB⟩
    refine detParamWit (fun c => c.data.mem) fun m_i ⟨cw, ⟨_, _, hVw, _, _, hsT_i, hk_i⟩, hmw⟩ => ?_
    rw [hmw] at hsT_i hk_i; have hhd_i := hVw.1.2.2.2.2.1; have hcur_i := hVw.1.2.2.2.2.2.1
    let ptr_i := m_pre (hp + 128 + (2 + idx))
    have hm_ptr_i : m_i (hp + 128 + (2 + idx)) = ptr_i := hk_i _ (by somega) (by somega) (by somega) (by somega)
    have hSC_i : SliceChain m_i (hpDyn + 5) hp_rev ptr_i l_i := by
      have hag_sc : AgreeOn (hpDyn + 5) hp_rev m_pre m_i := fun z hz1 hz2 => hk_i z (by somega) (by somega) (by somega) (by somega)
      dsimp only [ptr_i, r3, p_i, l_i]
      rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl
      · exact sliceChain_mono hSC0 le_rfl le_rfl hag_sc
      · exact sliceChain_mono hSC1 le_rfl le_rfl hag_sc
      · exact sliceChain_mono hSC2 le_rfl le_rfl hag_sc
    have dPr : ∃ g, DetB (spec := spec) w M p (oL + 1) 14 (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c ∧ c.data.mem = m_i) g
        (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt idx) c1 ∧ c1.data.mem = m_i ∧ c1.data.regs xA = ptr_i ∧ c1.data.regs xE = tb_i.toNat) 14 :=
      v1Str hbPr (fun _ ⟨hV, hm⟩ => by
          have h1 : _ = idx := hm ▸ hsT_i
          det_simp [rpPre, ldScr, sTmp3, sPtsFwd, hV.1.2.2.2.1, h1]
          and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun _ ⟨hV, hm⟩ => ⟨v1Stream_regOnly hV (by rfl), hm,
          by det_simp [rpPre, ldScr, sTmp3, sPtsFwd, hV.1.2.2.2.1, hm, hsT_i]; simpa only [Nat.add_assoc] using hm_ptr_i,
          by det_simp [rpPre, ldScr, sTmp3, sPtsFwd, hV.1.2.2.2.1, hm, hsT_i]; rw [← htb_nat]⟩) (by simp [rpPre, ldScr])
    obtain ⟨gRS, dRS⟩ := emitCRepSlices_det (spec := spec) (M := M) (oL + 15) hbRS bs l_i tb_i
      hb0 fp dst hp hpDyn x q0 hp_rev ptr_i m0 m_in m_i (xsAt idx) hw hdst_hb0 hlow0 hBlob hs0 hlV_i hSC_i hfBs hfh
    rw [← hxs_succ] at dRS
    have sInc := lift_ex (v1Stream_incScrLd_det (spec := spec) (M := M) (oL + 199) hbInc fp hp hpDyn q0 hp_rev idx hiIdx m_in (xsAt (idx + 1)) hw (by omega) hfh)
      (Pre' := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsAt (idx + 1)) c2 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 → c2.data.mem z = m_i z)
      (Post := St (idx + 1))
      (fun _ ⟨hV, hk2⟩ => ⟨hV,
        (hk2 _ (by somega) (by somega) (by somega) (by somega) (by somega) (by somega)).trans hsT_i,
        (hk2 _ (by somega) (by somega) (by somega) (by somega) (by somega) (by somega)).trans ((hk_i _ (by somega) (by somega) (by somega) (by somega)).trans hsSd)⟩)
      (fun _ _ ⟨_, hk2⟩ ⟨hV, hu2, hu4, hmem'⟩ => ⟨by omega, by omega, hV, hu2, hu4, by rw [hmem', Function.update_self],
        fun z hz h1 h2 hnot => by rw [hmem', Function.update_of_ne (by somega)]
                                  exact (hk2 z hz h1 h2 (by somega) (by somega) (by somega)).trans (hk_i z hz h1 h2 hnot)⟩)
    exact seq_ex (t := tStep) (detMonoEx dPr (fun _ ⟨⟨_, _, hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (seq_ex ⟨gRS, dRS⟩ sInc)
      (ht := by dsimp only [tStep]; generalize (64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length) = D; clear * -; omega)

private def emitPhaseDecBool (oD : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp4 u1 +++ [.const u4 0] +++
  iteCode (.eq u1 u4)
    (ldSlotHi 103 xA +++ [.const u1 0] +++ iteCode (.eq xA u1) (emitCLit 0x20 (oD + 10) +++ emitCLit 0x01 (oD + 36)) [] (oD + 9))
    [] (oD + 4)

@[simp] private theorem emitPhaseDecBool_length (oD : Nat) : (emitPhaseDecBool oD).length = 64 := by
  simp [emitPhaseDecBool]

private theorem emitPhaseDecBool_det (oD : Nat) (hb : BlockAt p oD (emitPhaseDecBool oD))
    (v1 : FlatV1) (phase fp hp hpDyn q0 hp_rev : Nat) (m_in m_pre : Nat → Nat)
    (xs0 : Bytes) (hw : 64 ≤ w) (hph : phase < 2) (hdecC : v1.decIsComplete ≤ 1)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete) (hsT4 : m_pre (hp + 128 + sTmp4) = phase)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let boolBytes : Bytes := if phase = 1 ∧ v1.decIsComplete = 1 then [0x20#8, 0x01#8] else []
    ∃ g, DetB (spec := spec) w M p oD 64
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ boolBytes) c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 65 := by
  intro boolBytes
  have hbR : BlockAt p oD
      ((ldScr sTmp4 u1 +++ [.const u4 0]) +++
       iteCode (.eq u1 u4)
         (ldSlotHi 103 xA +++ [.const u1 0] +++
           iteCode (.eq xA u1) (emitCLit 0x20 (oD + 10) ++ emitCLit 0x01 (oD + 36)) [] (oD + 9))
         [] (oD + 4)) := by
    simpa only [emitPhaseDecBool, List.append_assoc] using hb
  obtain ⟨hbPr, hbIte⟩ := blk_split (oB := oD + 4) hbR (ho := by simp [ldScr_length])
  clear hb hbR
  have dPr : DetB (spec := spec) w M p oD 4
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre)
      (execs (ldScr sTmp4 u1 +++ [.const u4 0]))
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c1 ∧ c1.data.mem = m_pre ∧
        c1.data.regs u1 = phase ∧ c1.data.regs u4 = 0) 4 :=
    (det_straight_len _ oD 4 hbPr).mono'
      (fun c ⟨hV, hm⟩ => by
        have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1
        det_simp [ldScr, sTmp4, hV.1.2.2.2.1, hm, hsT4]
        exact ⟨fits_64 hw (by decide), fits_rev_of_emit hfh (by somega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hV, hm⟩ _ => ⟨v1Stream_regOnly hV (by rfl), hm,
        by det_simp [ldScr, sTmp4, hV.1.2.2.2.1, hm, hsT4], by det_simp [ldScr]⟩) le_rfl
  rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
  · have hb_nil : xs0 ++ boolBytes = xs0 := by simp [boolBytes]
    exact seq_ex (t := 65) ⟨execs _, dPr⟩ (iteTrueNil (L := 60) hbIte
      (fun c _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4])
      (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hb_nil.symm ▸ hV, fun z _ _ => congrFun hm z⟩)
      (hL := by simp [ldSlotHi_length, emitCLit_length]))
  · have hbER : BlockAt p (oD + 5)
        ((ldSlotHi 103 xA +++ [.const u1 0]) +++
         iteCode (.eq xA u1) (emitCLit 0x20 (oD + 10) ++ emitCLit 0x01 (oD + 36)) [] (oD + 9)) := by
      simpa only [List.append_assoc] using ite_else_blk (o' := oD + 5) hbIte
    obtain ⟨hbL103, hbIte2⟩ := blk_split (oB := oD + 9) hbER (ho := by simp [ldSlotHi_length])
    have dL103 := v1Stream_ldSlotHi_const_det (spec := spec) (M := M) 103 u1 0 (oD + 5) hbL103
      fp hp hpDyn q0 hp_rev v1.decIsComplete m_in m_pre xs0 hw (by decide) (by decide) (by decide) (by rfl) (by decide) hsl103 hfh
    have sIte2 : ∃ g, DetB (spec := spec) w M p (oD + 9) 54
        (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c2 ∧ c2.data.mem = m_pre ∧
          c2.data.regs xA = v1.decIsComplete ∧ c2.data.regs u1 = 0) g
        (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ boolBytes) c' ∧
          ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 55 := by
      rcases (show v1.decIsComplete = 0 ∨ v1.decIsComplete = 1 by omega) with hdc0 | hdc1
      · have hb_nil : xs0 ++ boolBytes = xs0 := by simp [boolBytes, hdc0]
        exact detMonoEx (iteTrueNil (L := 54) hbIte2 (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hdc0])
          (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hb_nil.symm ▸ hV, fun z _ _ => congrFun hm z⟩)
          (hL := by simp [emitCLit_length]))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      · have hb_2 : xs0 ++ boolBytes = (xs0 ++ [0x20#8]) ++ [0x01#8] := by simp [boolBytes, hdc1, List.append_assoc]
        obtain ⟨hbL20, hbL01⟩ := blk_split (oB := oD + 36) (ite_else_blk (o' := oD + 10) hbIte2)
        have s01 : ∃ g, DetB (spec := spec) w M p (oD + 36) 26
            (fun c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ [0x20#8]) c3 ∧
              ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c3.data.mem z = m_pre z) g
            (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev (xs0 ++ boolBytes) c' ∧
              ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c'.data.mem z = m_pre z) 26 := by
          refine det_param_ex (fun c => c.data.mem) (fun m3 => ?_)
          obtain ⟨_, d1⟩ := emitCLit_det (spec := spec) (M := M) 0x01#8 (oD + 36) hbL01
            fp hp hpDyn q0 hp_rev m_in m3 (xs0 ++ [0x20#8]) hw hfh
          exact lift_ex d1 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩)
            (fun _ _ ⟨⟨_, hk0⟩, hm⟩ ⟨hV, hk1⟩ => ⟨hb_2.symm ▸ hV,
              fun z hz hne => (hk1 z hz hne).trans ((congrFun hm.symm z).trans (hk0 z hz hne))⟩)
        exact detMonoEx (iteFalse (L := 54) hbIte2 (fun c pc' ⟨hV, hk⟩ => ⟨v1Stream_goto c pc' hV, hk⟩)
          (seq_ex (emitCLit_det (spec := spec) (M := M) 0x20#8 (oD + 10) hbL20 fp hp hpDyn q0 hp_rev m_in m_pre xs0 hw hfh) s01)
          (fun c _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hdc1])
          (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
          (hle := by simp [emitCLit_length]) (hL := by simp [emitCLit_length]))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact seq_ex (t := 65) ⟨execs _, dPr⟩ (iteFalse (L := 60) hbIte
      (fun c pc' ⟨hV, hk⟩ => ⟨v1Stream_goto c pc' hV, hk⟩) (seq_ex ⟨execs _, dL103⟩ sIte2)
      (fun c _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4]) (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
      (hle := by simp [ldSlotHi_length, emitCLit_length]) (hL := by simp [ldSlotHi_length, emitCLit_length]))

private def emitEncDecActive (oA : Nat) : List (RAMInstr numRegs) :=
  emitCByteReg oA +++ ldScr sTmp0 xA +++ mask64XACode +++ emitCVar (oA + 34) +++
  [.const u2 0] +++ stScr sTmp3 u2 +++ ldScr sSide u4 +++ emitPhaseScLoop (oA + 81) +++
  ldScr sLnkIdx u2 +++ stScr sTmp3 u2 +++ ldScr sLnkTl u4 +++ stScr sSide u4 +++
  emitPhaseRepLoop (oA + 186) +++ emitPhaseDecBool (oA + 397)

@[simp] private theorem emitEncDecActive_length (oA : Nat) : (emitEncDecActive oA).length = 461 := by
  simp [emitEncDecActive]

private theorem emitEncDecActive_det (oA : Nat) (hb : BlockAt p oA (emitEncDecActive oA))
    (bs : Bytes) (v1 : FlatV1) (phase : Nat) (tb_p : BitVec 8)
    (hb0 fp dst hp hpDyn x q0 hp_rev : Nat) (m0 m_in m_pre : Nat → Nat) (xs0 : Bytes)
    (hw : 64 ≤ w) (hph : phase < 2) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hs0 : m_in hp = x + 1)
    (hv1V : v1.Valid bs.length) (hsl96 : m_in (hp + 96) = v1.encIdx)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded) (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete)
    (hSC0 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPtsFwd)) v1.encPts)
    (hSC1 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPolFwd)) v1.encPolys)
    (hSC2 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sDecFwd)) v1.decPts)
    (hsT4 : m_pre (hp + 128 + sTmp4) = phase)
    (hsT0 : m_pre (hp + 128 + sTmp0) = if phase = 0 then v1EncLen v1 else v1DecLen v1)
    (hsSO : m_pre (hp + 128 + sSndOpt) = if phase = 0 then 32 else 28)
    (hsSd : m_pre (hp + 128 + sSide) = if phase = 0 then 1 else 2)
    (hsLI : m_pre (hp + 128 + sLnkIdx) = if phase = 0 then 0 else 2)
    (hsLT : m_pre (hp + 128 + sLnkTl) = if phase = 0 then 2 else 3)
    (hfBs : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let subRaw := if phase = 0 then v1EncRaw v1 bs else v1DecRaw v1 bs
    let xs_out := xs0 ++ encSubMsg tb_p subRaw
    ∃ g, DetB (spec := spec) w M p oA 461
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧
        c.data.regs xE = tb_p.toNat) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_out c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
          ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → z ≠ hp + 128 + sSide → c'.data.mem z = m_pre z)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 2600) := by
  intro subRaw xs_out
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hencIdx_lt, hvPts, hvPol, _, _, hdecNeed_lt, hdecPol_lt, hvDec, hdecC, _, _⟩ := hv1V
  obtain ⟨_, _, hE_eq, hD_eq, _, _, _, _⟩ := v1_lengths_eq hv1V
  have hsub_len : (if phase = 0 then v1EncLen v1 else v1DecLen v1) = subRaw.length := by
    dsimp only [subRaw]; rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl
    · exact hE_eq.symm
    · exact hD_eq.symm
  let scPrep : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sTmp3 u2 +++ ldScr sSide u4
  let rpPrep : List (RAMInstr numRegs) := ldScr sLnkIdx u2 +++ stScr sTmp3 u2 +++ ldScr sLnkTl u4 +++ stScr sSide u4
  have hbR : BlockAt p oA
      (emitCByteReg oA +++ ((ldScr sTmp0 xA +++ mask64XACode) +++ (emitCVar (oA + 34) +++
        (scPrep ++ (emitPhaseScLoop (oA + 81) ++ (rpPrep ++
          (emitPhaseRepLoop (oA + 186) ++ emitPhaseDecBool (oA + 397)))))))) := by
    simpa only [emitEncDecActive, scPrep, rpPrep, List.append_assoc] using hb
  obtain ⟨hbB, r1⟩ := blk_split (oB := oA + 25) hbR
  obtain ⟨hbLM, r2⟩ := blk_split (oB := oA + 34) r1 (ho := by simp [ldScr_length, mask64XACode_length])
  obtain ⟨hbVar, r3⟩ := blk_split (oB := oA + 74) r2
  obtain ⟨hbScP, r4⟩ := blk_split (oB := oA + 81) r3 (ho := by simp [scPrep, stScr_length, ldScr_length])
  obtain ⟨hbScL, r5⟩ := blk_split (oB := oA + 174) r4
  obtain ⟨hbRpP, r6⟩ := blk_split (oB := oA + 186) r5 (ho := by simp [rpPrep, ldScr_length, stScr_length])
  obtain ⟨hbRpL, hbDB⟩ := blk_split (oB := oA + 397) r6
  clear hb hbR r1 r2 r3 r4 r5 r6
  let xs1 := xs0 ++ [tb_p] ++ leb (subRaw.length % 2 ^ 64)
  let scBytes := if phase = 0 then encU64Field 0x08#8 v1.encIdx
    else encU64Field 0x08#8 v1.decPtsNeeded ++ encU64Field 0x10#8 v1.decPolys
  let xs2 := xs1 ++ scBytes
  let repBytes := if phase = 0 then encRepSlices 0x12#8 bs v1.encPts ++ encRepSlices 0x1a#8 bs v1.encPolys
    else encRepSlices 0x1a#8 bs v1.decPts
  let xs3 := xs2 ++ repBytes
  let boolBytes : Bytes := if phase = 1 ∧ v1.decIsComplete = 1 then [0x20#8, 0x01#8] else []
  have hxs_out_eq : xs3 ++ boolBytes = xs_out := by
    dsimp only [xs3, xs2, xs1, scBytes, repBytes, boolBytes, xs_out, subRaw]
    unfold encSubMsg v1EncRaw v1DecRaw
    rcases (show phase = 0 ∨ phase = 1 by omega) with rfl | rfl <;> simp [List.append_assoc]
  obtain ⟨_, dB⟩ := emitCByteReg_det (spec := spec) (M := M) oA hbB fp hp hpDyn q0 hp_rev m_in m_pre xs0 tb_p hw hfh
  obtain ⟨_, dV⟩ := v1Stream_emitCVar_lift (spec := spec) (M := M) (oA + 34) hbVar fp hp hpDyn q0 hp_rev
    (subRaw.length % 2 ^ 64) m_in m_pre (xs0 ++ [tb_p]) hw (Nat.mod_lt _ (by decide)) hfh
  have hll10 := leb_len_mod64 subRaw.length
  have sHdr : ∃ g, DetB (spec := spec) w M p oA 74
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre ∧ c.data.regs xE = tb_p.toNat) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs1 c1 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → c1.data.mem z = m_pre z) 430 :=
    seq_ex (t := 430) (lift_ex dB (fun _ h => h) (fun _ _ _ ⟨hV, _, _, hk⟩ => ⟨hV, hk⟩))
      (seq_ex (v1Stream_ldScrMask64_det (spec := spec) (M := M) sTmp0 (oA + 25) hbLM fp hp hpDyn q0 hp_rev
          subRaw.length m_in m_pre (xs0 ++ [tb_p]) hw (by decide) (by decide) (hsT0.trans hsub_len) hfh)
        (lift_ex_t (t' := 393) dV (fun _ h => h) (fun _ _ _ h => h) (by omega)))
  have sSc : ∃ g, DetB (spec := spec) w M p (oA + 74) 100
      (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs1 c1 ∧ V1Keep hp hp_rev m_pre c1.data.mem) g
      (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c2 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sTmp3 → c2.data.mem z = m_pre z) 930 := by
    refine detParamWit (fun c => c.data.mem) fun m1 ⟨cw, ⟨hVw, hk1⟩, hmw⟩ => ?_
    rw [hmw] at hk1; have hhd1 := hVw.1.2.2.2.2.1; have hcur1 := hVw.1.2.2.2.2.2.1
    let m1' := Function.update m1 (hp + 128 + sTmp3) 0
    have hsSd1 : m1 (hp + 128 + 29) = if phase = 0 then 1 else 2 := (hk1 _ (by somega) (by somega)).trans hsSd
    have dScP : ∃ g, DetB (spec := spec) w M p (oA + 74) 7
        (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs1 c1 ∧ c1.data.mem = m1) g
        (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs1 c2 ∧ c2.data.mem = m1' ∧ c2.data.regs u2 = 0 ∧ c2.data.regs u4 = (if phase = 0 then 1 else 2)) 7 :=
      v1Str hbScP (fun _ ⟨hV, _⟩ => by det_simp [scPrep, stScr, ldScr, sTmp3, sSide, hV.1.2.2.2.1]; and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun c1 ⟨hV, hm⟩ => by
          have hmem2 : (execs scPrep c1).data.mem = m1' := by det_simp [m1', scPrep, stScr, ldScr, sTmp3, sSide, hV.1.2.2.2.1, hm]
          exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem2]; dsimp only [m1']; rw [Function.update_of_ne (by somega), hm]),
            hmem2, by det_simp [scPrep, stScr, ldScr], by det_simp [scPrep, stScr, ldScr, sTmp3, sSide, hV.1.2.2.2.1, hm]; rw [ite_eq_right (by omega)]; exact hsSd1⟩)
        (by simp [scPrep, stScr, ldScr])
    obtain ⟨_, dScL⟩ := emitPhaseScLoop_det (spec := spec) (M := M) (oA + 81) hbScL v1 phase fp hp hpDyn q0 hp_rev m_in m1' xs1
      hw hph hencIdx_lt hdecNeed_lt hdecPol_lt hsl96 hsl100 hsl101 (Function.update_self ..)
      (by dsimp only [m1']; rw [Function.update_of_ne (scr_ne hp _ _)]; exact (hk1 _ (by somega) (by somega)).trans hsSO)
      (by dsimp only [m1']; rw [Function.update_of_ne (scr_ne hp _ _)]; exact hsSd1) hfh
    exact seq_ex (t := 930) (detMonoEx dScP (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (lift_ex dScL (fun _ h => h) (fun _ _ _ ⟨hV, hk3⟩ => ⟨hV, fun z hz h1 h2 => (hk3 z hz h1 h2).trans ((Function.update_of_ne h2 _ _).trans (hk1 z hz h1))⟩))
  have sRp : ∃ g, DetB (spec := spec) w M p (oA + 174) 223
      (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c2 ∧ ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sTmp3 → c2.data.mem z = m_pre z) g
      (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c3 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → z ≠ hp + 128 + sSide → c3.data.mem z = m_pre z)
      (70 * ((64000 - xs2.length) - (64000 - xs3.length)) + 1135) := by
    refine detParamWit (fun c => c.data.mem) fun m2 ⟨cw, ⟨hVw, hk2⟩, hmw⟩ => ?_
    rw [hmw] at hk2; have hhd2 := hVw.1.2.2.2.2.1; have hcur2 := hVw.1.2.2.2.2.2.1
    let lo_p := if phase = 0 then 0 else 2; let hi_p := if phase = 0 then 2 else 3
    let m2' := Function.update (Function.update m2 (hp + 128 + sTmp3) lo_p) (hp + 128 + sSide) hi_p
    have hsLI2 : m2 (hp + 128 + 28) = lo_p := (hk2 _ (by somega) (by somega) (scr_ne hp 28 16)).trans hsLI
    have hsLT2 : m2 (hp + 128 + 27) = hi_p := (hk2 _ (by somega) (by somega) (scr_ne hp 27 16)).trans hsLT
    have dRpP : ∃ g, DetB (spec := spec) w M p (oA + 174) 12 (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c2 ∧ c2.data.mem = m2) g
        (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs2 c3 ∧ c3.data.mem = m2' ∧ c3.data.regs u2 = lo_p ∧ c3.data.regs u4 = hi_p) 12 :=
      v1Str hbRpP (fun _ ⟨hV, _⟩ => by det_simp [rpPrep, ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hV.1.2.2.2.1]; and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
        (fun c2 ⟨hV, hm⟩ => by
          have hmem3 : (execs rpPrep c2).data.mem = m2' := by
            det_simp [m2', rpPrep, ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hV.1.2.2.2.1, hm, hsLI2]; rw [ite_eq_right (by omega), hsLT2]
          exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem3]; dsimp only [m2']; simp (discharger := somega) only [Function.update_of_ne, hm]),
            hmem3, by det_simp [rpPrep, ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hV.1.2.2.2.1, hm, hsLI2],
            by det_simp [rpPrep, ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hV.1.2.2.2.1, hm, hsLI2]; rw [ite_eq_right (by omega)]; exact hsLT2⟩)
        (by simp [rpPrep, ldScr, stScr])
    have hag_m2' : AgreeOn (hpDyn + 5) hp_rev m_pre m2' := fun z hz1 hz2 => by dsimp only [m2']; simp (discharger := somega) only [Function.update_of_ne]; exact hk2 z (by somega) (by somega) (by somega)
    have hpf : ∀ off, off ≤ 4 → off ≠ 0 → m2' (hp + 128 + off) = m_pre (hp + 128 + off) := fun off h1 h2 => by
      dsimp only [m2']; simp (discharger := somega) only [Function.update_of_ne]; exact hk2 _ (by somega) (by somega) (by somega)
    obtain ⟨_, dRpL⟩ := emitPhaseRepLoop_det (spec := spec) (M := M) (oA + 186) hbRpL bs v1 phase hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m2' xs2
      hw hph hdst_hb0 hlow0 hBlob hs0 hvPts hvPol hvDec
      ((hpf sPtsFwd (by decide) (by decide)).symm ▸ sliceChain_mono hSC0 le_rfl le_rfl hag_m2')
      ((hpf sPolFwd (by decide) (by decide)).symm ▸ sliceChain_mono hSC1 le_rfl le_rfl hag_m2')
      ((hpf sDecFwd (by decide) (by decide)).symm ▸ sliceChain_mono hSC2 le_rfl le_rfl hag_m2')
      (by dsimp only [m2']; rw [Function.update_of_ne (scr_ne hp _ _), Function.update_self]) (Function.update_self ..) hfBs hfh
    exact seq_ex (t := 70 * ((64000 - xs2.length) - (64000 - xs3.length)) + 1135)
      (detMonoEx dRpP (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (lift_ex dRpL (fun _ h => h) (fun _ _ _ ⟨hV, hk4⟩ => ⟨hV, fun z hz h1 h2 hnot hsd => by
        have h16 : z ≠ hp + 128 + sTmp3 := by somega
        rw [hk4 z hz h1 h2 hnot]; dsimp only [m2']; rw [Function.update_of_ne hsd, Function.update_of_ne h16]; exact hk2 z hz h1 h16⟩))
      (ht := by generalize (64000 - xs2.length) - (64000 - xs3.length) = D; clear * -; omega)
  have sDB : ∃ g, DetB (spec := spec) w M p (oA + 397) 64
      (fun c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs3 c3 ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → z ≠ hp + 128 + sSide → c3.data.mem z = m_pre z) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_out c' ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 16) → z ≠ hp + 128 + sSide → c'.data.mem z = m_pre z) 65 := by
    refine detParamWit (fun c => c.data.mem) fun m3 ⟨cw, ⟨hVw, hk3⟩, hmw⟩ => ?_
    rw [hmw] at hk3; have hhd3 := hVw.1.2.2.2.2.1; have hcur3 := hVw.1.2.2.2.2.2.1
    obtain ⟨_, dDB⟩ := emitPhaseDecBool_det (spec := spec) (M := M) (oA + 397) hbDB v1 phase fp hp hpDyn q0 hp_rev m_in m3 xs3
      hw hph hdecC hsl103 ((hk3 _ (by somega) (by somega) (by somega) (by somega) (by somega)).trans hsT4) hfh
    rw [hxs_out_eq] at dDB
    exact lift_ex dDB (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩)
      (fun _ _ _ ⟨hV, hk4⟩ => ⟨hV, fun z hz h1 h2 hnot hsd => (hk4 z hz h1).trans (hk3 z hz h1 h2 hnot hsd)⟩)
  have hlen02 : xs0.length ≤ xs2.length := by dsimp only [xs2, xs1]; simp only [List.length_append]; omega
  have hlen3o : xs3.length ≤ xs_out.length := by
    calc xs3.length ≤ xs3.length + boolBytes.length := Nat.le_add_right _ _
      _ = xs_out.length := by rw [← List.length_append, hxs_out_eq]
  exact seq_ex (t := 70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 2600) sHdr
    (seq_ex sSc (seq_ex sRp sDB)) (ht := by omega)

private def encDecPrepMem (m_p : Nat → Nat) (hp ph : Nat) (v1 : FlatV1) : Nat → Nat :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update m_p (hp + 128 + sTmp0)
            (if ph = 0 then v1EncLen v1 else v1DecLen v1))
          (hp + 128 + sSndOpt) (if ph = 0 then 32 else 28))
        (hp + 128 + sSide) (if ph = 0 then 1 else 2))
      (hp + 128 + sLnkIdx) (if ph = 0 then 0 else 2))
    (hp + 128 + sLnkTl) (if ph = 0 then 2 else 3)

private theorem emitEncDecPrep_det (oB : Nat)
    (hbP0 : BlockAt p oB (ldScr sTmp4 u1 +++ [.const u4 0]))
    (hbPrepIte : BlockAt p (oB + 4)
      (iteCode (.eq u1 u4)
        (ldSlotHi 99 xA +++ loadDecKeyByte +++ ldScr sDecL u3 +++ stScr sTmp0 u3 +++
          [.const u2 28] +++ stScr sSndOpt u2 +++
          [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++
          [.const u2 3] +++ stScr sLnkTl u2)
        (ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3 +++
          [.const u2 32] +++ stScr sSndOpt u2 +++
          [.const u2 1] +++ stScr sSide u2 +++
          [.const u2 0] +++ stScr sLnkIdx u2 +++
          [.const u2 2] +++ stScr sLnkTl u2)
        (oB + 4)))
    (hbC0 : BlockAt p (oB + 79) [.const u1 0])
    (v1 : FlatV1) (fp hp hpDyn q0 hp_rev ph : Nat)
    (m_in m_pre m_p : Nat → Nat) (xs : Bytes) (hw : 64 ≤ w)
    (hph_lt : ph < 2) (hvt11 : v1.varTag ≤ 11)
    (hdec_imp : v1DecTag v1.varTag = 0 → v1.decPresent = 0)
    (hsl81 : m_in (hp + 81) = v1.varTag)
    (hsl95 : m_in (hp + 95) = v1.encPresent)
    (hsl99 : m_in (hp + 99) = v1.decPresent)
    (hsEL : m_pre (hp + 128 + sEncL) = v1EncLen v1)
    (hsDL : m_pre (hp + 128 + sDecL) = v1DecLen v1)
    (hhd_p : hp + 256 ≤ hpDyn) (hcur_p : hpDyn + 5 ≤ hp_rev)
    (hsT4_p : m_p (hp + 128 + sTmp4) = ph)
    (hk_p : ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur →
      ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → m_p z = m_pre z)
    (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let pres_p := if ph = 0 then v1.encPresent else v1.decPresent
    let tb_p : BitVec 8 :=
      if ph = 0 then 0x12#8 else BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)
    let m_pr := encDecPrepMem m_p hp ph v1
    ∃ g, DetB (spec := spec) w M p oB 80
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_p) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pr ∧
        c1.data.regs xA = pres_p ∧ c1.data.regs u1 = 0 ∧
        (pres_p = 1 → c1.data.regs xE = tb_p.toNat)) 60 := by
  intro pres_p tb_p m_pr
  let decPrep : List (RAMInstr numRegs) :=
    ldSlotHi 99 xA +++ loadDecKeyByte +++ ldScr sDecL u3 +++ stScr sTmp0 u3 +++
    [.const u2 28] +++ stScr sSndOpt u2 +++
    [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++
    [.const u2 3] +++ stScr sLnkTl u2
  let encPrep : List (RAMInstr numRegs) :=
    ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3 +++
    [.const u2 32] +++ stScr sSndOpt u2 +++
    [.const u2 1] +++ stScr sSide u2 +++
    [.const u2 0] +++ stScr sLnkIdx u2 +++
    [.const u2 2] +++ stScr sLnkTl u2
  have dP0 : DetB (spec := spec) w M p oB 4
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c ∧ c.data.mem = m_p)
      (execs (ldScr sTmp4 u1 +++ [.const u4 0]))
      (fun _ c0 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c0 ∧ c0.data.mem = m_p ∧
        c0.data.regs u1 = ph ∧ c0.data.regs u4 = 0) 4 :=
    (det_straight_len _ oB 4 hbP0).mono'
      (fun c ⟨hV, hm⟩ => by
        det_simp [ldScr, sTmp4, hV.1.2.2.2.1, hm, hsT4_p]
        exact ⟨fits_64 hw (by decide), fits_rev_of_emit hfh (by somega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hV, hm⟩ _ => ⟨v1Stream_regOnly hV (by rfl), hm,
        by det_simp [ldScr, sTmp4, hV.1.2.2.2.1, hm, hsT4_p], by det_simp [ldScr]⟩) le_rfl
  have sIteP : ∃ g, DetB (spec := spec) w M p (oB + 4) 75
      (fun c0 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c0 ∧ c0.data.mem = m_p ∧
        c0.data.regs u1 = ph ∧ c0.data.regs u4 = 0) g
      (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pr ∧
        c1.data.regs xA = pres_p ∧ (pres_p = 1 → c1.data.regs xE = tb_p.toNat)) 50 := by
    rcases (show ph = 0 ∨ ph = 1 by omega) with hph0 | hph1
    · subst hph0
      have hsEL_p : m_p (hp + 128 + 10) = v1EncLen v1 := (hk_p _ (by somega) (by somega) (by somega) (by somega)).trans hsEL
      have hbT := ite_then_blk (o' := oB + 53) hbPrepIte (ho := by simp [ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length])
      have hThen : ∃ g, DetB (spec := spec) w M p (oB + 53) 26
          (fun c0 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c0 ∧ c0.data.mem = m_p) g
          (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pr ∧
            c1.data.regs xA = pres_p ∧ (pres_p = 1 → c1.data.regs xE = tb_p.toNat)) 26 := by
        let epA : List (RAMInstr numRegs) := ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3
        let epB : List (RAMInstr numRegs) := [.const u2 32] +++ stScr sSndOpt u2 +++ [.const u2 1] +++ stScr sSide u2
        let epC : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sLnkIdx u2 +++ [.const u2 2] +++ stScr sLnkTl u2
        have hbTR : BlockAt p (oB + 53) (epA ++ (epB ++ epC)) := by
          simpa only [encPrep, epA, epB, epC, List.append_assoc] using hbT
        obtain ⟨hbA, rE1⟩ := blk_split (oB := oB + 63) hbTR (ho := by simp [epA, ldSlotHi_length, ldScr_length, stScr_length])
        obtain ⟨hbB, hbC⟩ := blk_split (oB := oB + 71) rE1 (ho := by simp [epB, stScr_length])
        let m1 := Function.update m_p (hp + 128 + sTmp0) (v1EncLen v1)
        let m2 := Function.update (Function.update m1 (hp + 128 + sSndOpt) 32) (hp + 128 + sSide) 1
        have dA : DetB (spec := spec) w M p (oB + 53) 10
            (fun c0 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c0 ∧ c0.data.mem = m_p) (execs epA)
            (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m1 ∧
              c1.data.regs xA = v1.encPresent ∧ c1.data.regs xE = 18) 10 :=
          (det_straight_len epA (oB + 53) 10 hbA (by simp [epA, ldSlotHi, ldScr, stScr])).mono'
            (fun c0 ⟨hV, _⟩ => by
              det_simp [epA, ldSlotHi, ldScr, stScr, sEncL, sTmp0, hV.1.2.2.2.1]
              and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
            (fun c0 _ ⟨hV, hm⟩ _ => by
              have hs95' : m_p (hp + 128 - 33) = v1.encPresent := by
                rw [show hp + 128 - 33 = hp + 95 by omega, ← hm]; exact (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by somega)).trans hsl95
              have hmem1 : (execs epA c0).data.mem = m1 := by
                det_simp [epA, m1, ldSlotHi, ldScr, stScr, sEncL, sTmp0, hV.1.2.2.2.1, hm, hsEL_p]
              exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
                  rw [hmem1, hm]; dsimp only [m1]; rw [Function.update_of_ne (by somega)]),
                hmem1, by det_simp [epA, ldSlotHi, ldScr, stScr, hV.1.2.2.2.1, hm, hs95'],
                by det_simp [epA, ldSlotHi, ldScr, stScr]⟩) le_rfl
        have dB : DetB (spec := spec) w M p (oB + 63) 8
            (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m1 ∧
              c1.data.regs xA = v1.encPresent ∧ c1.data.regs xE = 18) (execs epB)
            (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c2 ∧ c2.data.mem = m2 ∧
              c2.data.regs xA = v1.encPresent ∧ c2.data.regs xE = 18) 8 :=
          (det_straight_len epB (oB + 63) 8 hbB (by simp [epB, stScr])).mono'
            (fun c1 ⟨hV, _⟩ => by
              det_simp [epB, stScr, sSndOpt, sSide, hV.1.2.2.2.1]
              and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
            (fun c1 _ ⟨hV, hm, hxA, hxE⟩ _ => by
              have hmem2 : (execs epB c1).data.mem = m2 := by
                det_simp [epB, m2, stScr, sSndOpt, sSide, hV.1.2.2.2.1, hm]
              have hregs := execs_avoidRegs [xA, xE] epB c1 (by rfl)
              exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
                  rw [hmem2, hm]; dsimp only [m2]; simp (discharger := somega) only [Function.update_of_ne]),
                hmem2, (hregs xA (by decide)).trans hxA, (hregs xE (by decide)).trans hxE⟩) le_rfl
        have dC : DetB (spec := spec) w M p (oB + 71) 8
            (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c2 ∧ c2.data.mem = m2 ∧
              c2.data.regs xA = v1.encPresent ∧ c2.data.regs xE = 18) (execs epC)
            (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c3 ∧ c3.data.mem = m_pr ∧
              c3.data.regs xA = pres_p ∧ (pres_p = 1 → c3.data.regs xE = tb_p.toNat)) 8 :=
          (det_straight_len epC (oB + 71) 8 hbC (by simp [epC, stScr])).mono'
            (fun c2 ⟨hV, _⟩ => by
              det_simp [epC, stScr, sLnkIdx, sLnkTl, hV.1.2.2.2.1]
              and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
            (fun c2 _ ⟨hV, hm, hxA, hxE⟩ _ => by
              have hmem3 : (execs epC c2).data.mem = m_pr := by
                dsimp only [m_pr]; unfold encDecPrepMem; simp only [↓reduceIte]
                det_simp [epC, m2, m1, stScr, sLnkIdx, sLnkTl, hV.1.2.2.2.1, hm]
              have hregs := execs_avoidRegs [xA, xE] epC c2 (by rfl)
              exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
                  rw [hmem3, hm]; dsimp only [m_pr, m2, m1]; unfold encDecPrepMem; simp only [↓reduceIte]
                  simp (discharger := somega) only [Function.update_of_ne]),
                hmem3, by dsimp only [pres_p]; simp only [↓reduceIte]; exact (hregs xA (by decide)).trans hxA,
                fun _ => by dsimp only [tb_p]; simp only [↓reduceIte]; exact (hregs xE (by decide)).trans hxE⟩) le_rfl
        exact seq_ex ⟨_, dA⟩ (seq_ex ⟨_, dB⟩ ⟨_, dC⟩)
      exact detMonoEx (iteTrue (L := 75) hbPrepIte hThen
        (fun c _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4]) (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
        (hoT := by simp [ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length])
        (hlt := by simp [ldSlotHi_length, ldScr_length, stScr_length])
        (hL := by simp [ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length]))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · subst hph1
      have hsDL_p : m_p (hp + 128 + 11) = v1DecLen v1 := (hk_p _ (by somega) (by somega) (by somega) (by somega)).trans hsDL
      let decTail1 : List (RAMInstr numRegs) := ldScr sDecL u3 +++ stScr sTmp0 u3 +++ [.const u2 28] +++ stScr sSndOpt u2
      let decTail2 : List (RAMInstr numRegs) := [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++ [.const u2 3] +++ stScr sLnkTl u2
      have hbER : BlockAt p (oB + 5) (ldSlotHi 99 xA +++ (loadDecKeyByte +++ (decTail1 +++ decTail2))) := by
        simpa only [decPrep, decTail1, decTail2, List.append_assoc] using ite_else_blk (o' := oB + 5) hbPrepIte
      obtain ⟨hbL99, dr1⟩ := blk_split (oB := oB + 8) hbER
      obtain ⟨hbLDK, dr2⟩ := blk_split (oB := oB + 31) dr1
      obtain ⟨hbDT1, hbDT2⟩ := blk_split (oB := oB + 41) dr2 (ho := by simp [decTail1, ldScr_length, stScr_length])
      have dL99 : DetB (spec := spec) w M p (oB + 5) 3
          (fun c0 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c0 ∧ c0.data.mem = m_p) (execs (ldSlotHi 99 xA))
          (fun _ c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_p ∧ c1.data.regs xA = v1.decPresent) 3 :=
        (det_straight_len _ (oB + 5) 3 hbL99).mono'
          (fun c0 ⟨hV, _⟩ => by det_simp [ldSlotHi, hV.1.2.2.2.1]; exact ⟨fits_64 hw (by decide), fits_rev_of_emit hfh (by somega)⟩)
          (fun c0 _ ⟨hV, hm⟩ _ => by
            have hs99' : c0.data.mem (hp + 128 - 29) = v1.decPresent := by
              rw [show hp + 128 - 29 = hp + 99 by omega]; exact (hV.1.2.2.2.2.2.2.2.2.2.1 _ (by somega)).trans hsl99
            exact ⟨v1Stream_regOnly hV (by rfl), hm, by det_simp [ldSlotHi, hV.1.2.2.2.1, hs99']⟩) le_rfl
      have sLDK : ∃ g, DetB (spec := spec) w M p (oB + 8) 23
          (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_p ∧ c1.data.regs xA = v1.decPresent) g
          (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c2 ∧ c2.data.mem = m_p ∧
            c2.data.regs xA = v1.decPresent ∧ (v1.decPresent = 1 → c2.data.regs xE = tb_p.toNat)) 23 :=
        lift_ex (loadDecKeyByte_det (spec := spec) (M := M) (oB + 8) hbLDK v1 fp hp hpDyn q0
            hp_rev m_in m_p hw hvt11 hsl81 (fits_rev_of_emit hfh (by somega)))
          (fun _ ⟨⟨hI, hB, _⟩, hm, hxA⟩ => ⟨hI, hB, hm, hxA⟩)
          (fun _ c2 ⟨⟨_, _, hd1, hr0, hxD, hxP, hsRem, hbits, hinv⟩, hm1, _⟩ ⟨hI, hB, hm, hxA, hxD', hxP', hxE⟩ => by
            have hm21 : c2.data.mem = _ := hm.trans hm1.symm
            exact ⟨⟨hI, hB, hm21 ▸ hd1, hm21 ▸ hr0, hxD'.trans hxD, hxP'.trans hxP,
              hm21 ▸ hsRem, by simpa only [hm21] using hbits, hm21 ▸ hinv⟩, hm, hxA,
              fun hdp1 => by dsimp only [tb_p]; simp only [show ¬(1 = 0) by decide, ↓reduceIte]; exact hxE (fun h0 => by have := hdec_imp h0; omega)⟩)
      let m_d1 := Function.update (Function.update m_p (hp + 128 + sTmp0) (v1DecLen v1)) (hp + 128 + sSndOpt) 28
      have dDT1 : DetB (spec := spec) w M p (oB + 31) 10
          (fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c2 ∧ c2.data.mem = m_p ∧
            c2.data.regs xA = v1.decPresent ∧ (v1.decPresent = 1 → c2.data.regs xE = tb_p.toNat)) (execs decTail1)
          (fun _ c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c3 ∧ c3.data.mem = m_d1 ∧
            c3.data.regs xA = v1.decPresent ∧ (v1.decPresent = 1 → c3.data.regs xE = tb_p.toNat)) 10 :=
        (det_straight_len decTail1 (oB + 31) 10 hbDT1 (by simp [decTail1, ldScr, stScr])).mono'
          (fun c2 ⟨hV, _⟩ => by
            det_simp [decTail1, ldScr, stScr, sDecL, sTmp0, sSndOpt, hV.1.2.2.2.1]
            and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
          (fun c2 _ ⟨hV, hm, hxA, hxE⟩ _ => by
            have hmem3 : (execs decTail1 c2).data.mem = m_d1 := by
              det_simp [decTail1, m_d1, ldScr, stScr, sDecL, sTmp0, sSndOpt, hV.1.2.2.2.1, hm, hsDL_p]
            have hregs := execs_avoidRegs [xA, xE] decTail1 c2 (by rfl)
            exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
                rw [hmem3, hm]; dsimp only [m_d1]; simp (discharger := somega) only [Function.update_of_ne]),
              hmem3, (hregs xA (by decide)).trans hxA, fun h1 => (hregs xE (by decide)).trans (hxE h1)⟩) le_rfl
      have dDT2 : DetB (spec := spec) w M p (oB + 41) 11
          (fun c3 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c3 ∧ c3.data.mem = m_d1 ∧
            c3.data.regs xA = v1.decPresent ∧ (v1.decPresent = 1 → c3.data.regs xE = tb_p.toNat)) (execs decTail2)
          (fun _ c4 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c4 ∧ c4.data.mem = m_pr ∧
            c4.data.regs xA = pres_p ∧ (pres_p = 1 → c4.data.regs xE = tb_p.toNat)) 11 :=
        (det_straight_len decTail2 (oB + 41) 11 hbDT2 (by simp [decTail2, stScr])).mono'
          (fun c3 ⟨hV, _⟩ => by
            det_simp [decTail2, stScr, sSide, sLnkIdx, sLnkTl, hV.1.2.2.2.1]
            and_intros <;> first | (apply fits_64 hw; omega) | (apply fits_rev_of_emit hfh; omega))
          (fun c3 _ ⟨hV, hm, hxA, hxE⟩ _ => by
            have hmem4 : (execs decTail2 c3).data.mem = m_pr := by
              dsimp only [m_pr]; unfold encDecPrepMem; simp only [show ¬(1 = 0) by decide, ↓reduceIte]
              det_simp [decTail2, m_d1, stScr, sSide, sLnkIdx, sLnkTl, hV.1.2.2.2.1, hm]
            have hregs := execs_avoidRegs [xA, xE] decTail2 c3 (by rfl)
            exact ⟨v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by
                rw [hmem4, hm]; dsimp only [m_pr, m_d1]; unfold encDecPrepMem
                simp only [show ¬(1 = 0) by decide, ↓reduceIte]
                simp (discharger := somega) only [Function.update_of_ne]),
              hmem4,
              by dsimp only [pres_p]; simp only [show ¬(1 = 0) by decide, ↓reduceIte]; exact (hregs xA (by decide)).trans hxA,
              fun hpr1 => by
                dsimp only [pres_p] at hpr1; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr1
                exact (hregs xE (by decide)).trans (hxE hpr1)⟩) le_rfl
      exact detMonoEx (iteFalse (L := 75) hbPrepIte (fun c pc' ⟨hV, hm, h1, h2⟩ => ⟨v1Stream_goto c pc' hV, hm, h1, h2⟩)
        (seq_ex ⟨execs _, dL99⟩ (seq_ex sLDK (seq_ex ⟨execs _, dDT1⟩ ⟨execs _, dDT2⟩)))
        (fun c _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4]) (fun _ _ ⟨hV, hm, _, _⟩ => ⟨hV, hm⟩)
        (hle := by simp [ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length])
        (hL := by simp [ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length]))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have dC0 : DetB (spec := spec) w M p (oB + 79) 1
      (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c1 ∧ c1.data.mem = m_pr ∧
        c1.data.regs xA = pres_p ∧ (pres_p = 1 → c1.data.regs xE = tb_p.toNat)) (execs [.const u1 0])
      (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs c2 ∧ c2.data.mem = m_pr ∧
        c2.data.regs xA = pres_p ∧ c2.data.regs u1 = 0 ∧ (pres_p = 1 → c2.data.regs xE = tb_p.toNat)) 1 :=
    (det_straight_len [.const u1 0] (oB + 79) 1 hbC0 rfl).mono'
      (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
      (fun _ _ ⟨hV, hm, hxA, hxE⟩ _ => ⟨v1Stream_regOnly hV (by rfl), hm, by det_simp [hxA], by det_simp [],
        fun h1 => by det_simp [hxE h1]⟩) le_rfl
  exact seq_ex (t := 60) ⟨execs _, dP0⟩ (seq_ex sIteP ⟨execs _, dC0⟩)

private theorem emitV1EncDec_det (o : Nat) (hb : BlockAt p o (emitV1EncDecCode o))
    (bs : Bytes) (v1 : FlatV1) (hb0 fp dst hp hpDyn x q0 hp_rev : Nat)
    (m0 m_in m_pre : Nat → Nat) (xs0 : Bytes)
    (hw : 64 ≤ w) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1) (hv1V : v1.Valid bs.length)
    (hsl81 : m_in (hp + 81) = v1.varTag) (hsl95 : m_in (hp + 95) = v1.encPresent)
    (hsl96 : m_in (hp + 96) = v1.encIdx) (hsl99 : m_in (hp + 99) = v1.decPresent)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded) (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete)
    (hSC0 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPtsFwd)) v1.encPts)
    (hSC1 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sPolFwd)) v1.encPolys)
    (hSC2 : SliceChain m_pre (hpDyn + 5) hp_rev (m_pre (hp + 128 + sDecFwd)) v1.decPts)
    (hsEL : m_pre (hp + 128 + sEncL) = v1EncLen v1) (hsDL : m_pre (hp + 128 + sDecL) = v1DecLen v1)
    (hfBs : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp_rev + 2 + 576000 / w + 1)) :
    let xs_out := xs0 ++
      (if v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v1 bs) else []) ++
      (if v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)) (v1DecRaw v1 bs) else [])
    ∃ g, DetB (spec := spec) w M p o 559
      (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre) g
      (fun _ c' => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_out c')
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 5520) := by
  intro xs_out
  have ⟨_, hvt11, _, _, _, _, _, _, _, _, _, _, _, _, henc01, _, _, _, _, hdec01, hdec_imp, _⟩ := hv1V
  let init5 : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sTmp4 u2 +++ [.const u4 2]
  obtain ⟨hbInit, hbLoop⟩ := blk_split (oB := o + 5)
    (show BlockAt p o (init5 ++ emitEncDecPhaseLoop (o + 5)) by simpa only [emitV1EncDecCode, init5, List.append_assoc] using hb)
    (ho := by simp [init5, stScr_length])
  let oL := o + 5; let oB := oL + 1
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 552 (by simpa [emitEncDecPhaseLoop, oL, show oL + 554 = oL + 552 + 2 by omega] using hbLoop)
  let decPrep : List (RAMInstr numRegs) := ldSlotHi 99 xA +++ loadDecKeyByte +++ ldScr sDecL u3 +++ stScr sTmp0 u3 +++
    [.const u2 28] +++ stScr sSndOpt u2 +++ [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++ [.const u2 3] +++ stScr sLnkTl u2
  let encPrep : List (RAMInstr numRegs) := ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3 +++
    [.const u2 32] +++ stScr sSndOpt u2 +++ [.const u2 1] +++ stScr sSide u2 +++ [.const u2 0] +++ stScr sLnkIdx u2 +++ [.const u2 2] +++ stScr sLnkTl u2
  let phInc : List (RAMInstr numRegs) := ldScr sTmp4 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp4 u2 +++ [.const u4 2]
  have hbBR : BlockAt p oB ((ldScr sTmp4 u1 +++ [.const u4 0]) +++
      (iteCode (.eq u1 u4) decPrep encPrep (oB + 4) ++ ([.const u1 0] +++ (iteCode (.eq xA u1) (emitEncDecActive (oB + 81)) [] (oB + 80) ++ phInc)))) := by
    have hEq : emitEncDecPhaseBody oB = (ldScr sTmp4 u1 +++ [.const u4 0]) +++
        (iteCode (.eq u1 u4) decPrep encPrep (oB + 4) ++ ([.const u1 0] +++ (iteCode (.eq xA u1) (emitEncDecActive (oB + 81)) [] (oB + 80) ++ phInc))) := by
      simp only [emitEncDecPhaseBody, decPrep, encPrep, emitEncDecActive, emitPhaseDecBool, phInc, List.append_assoc,
        show oB + 81 + 34 = oB + 115 by omega, show oB + 81 + 81 = oB + 162 by omega, show oB + 81 + 186 = oB + 267 by omega,
        show oB + 81 + 397 = oB + 478 by omega, show oB + 478 + 4 = oB + 482 by omega, show oB + 478 + 9 = oB + 487 by omega,
        show oB + 478 + 10 = oB + 488 by omega, show oB + 478 + 36 = oB + 514 by omega]
    exact hEq ▸ hbBody
  obtain ⟨hbP0, r1⟩ := blk_split (oB := oB + 4) hbBR (ho := by simp [ldScr_length])
  obtain ⟨hbPrepIte, r2⟩ := blk_split (oB := oB + 79) r1 (ho := by simp [decPrep, encPrep, ldSlotHi_length, loadDecKeyByte_length, ldScr_length, stScr_length])
  obtain ⟨hbC0, r3⟩ := blk_split (oB := oB + 80) r2
  obtain ⟨hbActIte, hbInc⟩ := blk_split (oB := oB + 543) r3
  clear hb hbLoop hbBody hbBR r1 r2 r3
  let encChunk := if v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v1 bs) else []
  let decChunk := if v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)) (v1DecRaw v1 bs) else []
  let xsPh : Nat → Bytes := fun ph => if ph = 0 then xs0 else if ph = 1 then xs0 ++ encChunk else xs_out
  let St : Nat → RAMCfg numRegs → Prop := fun ph c =>
    ph ≤ 2 ∧ V1Stream w fp hp hpDyn q0 m_in hp_rev (xsPh ph) c ∧ c.data.regs u2 = ph ∧ c.data.regs u4 = 2 ∧
    c.data.mem (hp + 128 + sTmp4) = ph ∧ ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → c.data.mem z = m_pre z
  have dInit : ∃ g, DetB (spec := spec) w M p o 5 (fun c => V1Stream w fp hp hpDyn q0 m_in hp_rev xs0 c ∧ c.data.mem = m_pre) g (fun _ c1 => St 0 c1) 5 :=
    v1Str hbInit (fun _ ⟨hV, _⟩ => by
        have hhd := hV.1.2.2.2.2.1; have hcur := hV.1.2.2.2.2.2.1; det_simp [init5, stScr, sTmp4, hV.1.2.2.2.1]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_rev_of_emit hfh (by somega), fits_64 hw (by decide)⟩)
      (fun c ⟨hV, hm⟩ => by
        have hmem1 : (execs init5 c).data.mem = Function.update m_pre (hp + 128 + sTmp4) 0 := by det_simp [init5, stScr, sTmp4, hV.1.2.2.2.1, hm]
        dsimp only [St, xsPh]; simp only [↓reduceIte]
        exact ⟨by decide, v1Stream_of_scr_keep hV (by rfl) (fun z hnot => by rw [hmem1, Function.update_of_ne (by somega), hm]),
          by det_simp [init5, stScr], by det_simp [init5, stScr], by rw [hmem1, Function.update_self],
          fun z _ _ _ hnot => by rw [hmem1, Function.update_of_ne (by somega)]⟩) (by simp [init5, stScr])
  let rem_final := 64000 - xs_out.length
  let cost : Nat → Nat := fun ph => 70 * ((64000 - (xsPh ph).length) - rem_final) + 2750 * (2 - ph) + 1
  have hWh := det_while_ex (spec := spec) (w := w) (M := M) (p := p) (oL := oL) (lb := 552)
    (.eq u2 u4) St (fun ph => 2 - ph) cost hbr hjmp (fun _ _ _ h => h)
    (fun ph hm0 => ⟨by dsimp only [cost]; omega, fun _ _ ⟨hle, _, hu2, hu4, _⟩ => by have : ph = 2 := (by omega); simp [condHolds, hu2, hu4, this]⟩)
    (fun ph hpos => ?_) 0
  · obtain ⟨ph_end, hend0, gL, hgL⟩ := hWh
    exact seq_ex (t := 70 * ((64000 - xs0.length) - rem_final) + 5520) dInit
      (lift_ex hgL (fun _ h => h) (fun _ _ _ ⟨hle, hV, _⟩ => by have heq : ph_end = 2 := (by omega); subst heq; simpa [xsPh] using hV))
      (ht := by dsimp only [cost, xsPh]; simp only [↓reduceIte]; omega)
  · have hph_lt : ph < 2 := by omega
    refine ⟨fun _ _ ⟨_, _, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; omega, ?_⟩
    let tStep := 70 * ((64000 - (xsPh ph).length) - (64000 - (xsPh (ph + 1)).length)) + 2700
    have hph_mono : (xsPh ph).length ≤ (xsPh (ph + 1)).length ∧ (xsPh (ph + 1)).length ≤ xs_out.length := by
      dsimp only [xsPh, xs_out, encChunk, decChunk]
      rcases (show ph = 0 ∨ ph = 1 by omega) with rfl | rfl <;>
        simp only [show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, List.length_append] <;> omega
    refine ⟨ph + 1, tStep, ?_⟩
    suffices hEx : ∃ gB, DetB (spec := spec) w M p oB 552 (St ph) gB (fun _ c' => St (ph + 1) c') tStep by
      obtain ⟨gB, hgB⟩ := hEx; exact ⟨gB, by omega, by dsimp only [tStep, cost, rem_final]; omega, hgB⟩
    refine detParamWit (fun c => c.data.mem) fun m_p ⟨cw, ⟨_, hVw, _, _, hsT4_p, hk_p⟩, hmw⟩ => ?_
    rw [hmw] at hsT4_p hk_p; have hhd_p := hVw.1.2.2.2.2.1; have hcur_p := hVw.1.2.2.2.2.2.1
    let pres_p := if ph = 0 then v1.encPresent else v1.decPresent
    let tb_p : BitVec 8 := if ph = 0 then 0x12#8 else BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)
    let m_pr := encDecPrepMem m_p hp ph v1
    have sPrep := emitEncDecPrep_det (spec := spec) (M := M) oB hbP0 hbPrepIte hbC0 v1 fp hp hpDyn q0 hp_rev ph m_in m_pre m_p (xsPh ph)
      hw hph_lt hvt11 hdec_imp hsl81 hsl95 hsl99 hsEL hsDL hhd_p hcur_p hsT4_p hk_p hfh
    have hpres01 : pres_p ≤ 1 := by dsimp only [pres_p]; split_ifs <;> omega
    let tAct := 70 * ((64000 - (xsPh ph).length) - (64000 - (xsPh (ph + 1)).length)) + 2602
    have sAct : ∃ g, DetB (spec := spec) w M p (oB + 80) 463
        (fun c1 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsPh ph) c1 ∧ c1.data.mem = m_pr ∧ c1.data.regs xA = pres_p ∧ c1.data.regs u1 = 0 ∧ (pres_p = 1 → c1.data.regs xE = tb_p.toNat)) g
        (fun _ c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsPh (ph + 1)) c2 ∧ c2.data.mem (hp + 128 + sTmp4) = ph ∧
          ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → c2.data.mem z = m_pre z) tAct := by
      have hk_pr_out : ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → m_pr z = m_pre z :=
        fun z hz h1 h2 hnot => by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne]; exact hk_p z hz h1 h2 hnot
      have hsT4_pr : m_pr (hp + 128 + sTmp4) = ph := by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne]; exact hsT4_p
      rcases (show pres_p = 0 ∨ pres_p = 1 by omega) with hpr0 | hpr1
      · have hxs_same : xsPh (ph + 1) = xsPh ph := by
          dsimp only [xsPh, xs_out, encChunk, decChunk, pres_p] at hpr0 ⊢
          rcases (show ph = 0 ∨ ph = 1 by omega) with rfl | rfl <;> (simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr0; simp [hpr0])
        exact detMonoEx (iteTrueNil (L := 463) hbActIte (fun _ _ ⟨_, _, hxA, hu1, _⟩ => by simp [condHolds, hxA, hu1, hpr0])
          (fun _ _ ⟨hV, hm, _, _, _⟩ => ⟨hxs_same.symm ▸ hV, hm ▸ hsT4_pr, fun z hz h1 h2 hnot => (congrFun hm z).trans (hk_pr_out z hz h1 h2 hnot)⟩)
          (hL := by simp [emitEncDecActive_length]))
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [tAct]; omega)
      · have hxs_step : xsPh ph ++ encSubMsg tb_p (if ph = 0 then v1EncRaw v1 bs else v1DecRaw v1 bs) = xsPh (ph + 1) := by
          dsimp only [xsPh, xs_out, encChunk, decChunk, pres_p, tb_p] at hpr1 ⊢
          rcases (show ph = 0 ∨ ph = 1 by omega) with rfl | rfl <;> (simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr1; simp [hpr1, List.append_assoc])
        have hag_pr : AgreeOn (hpDyn + 5) hp_rev m_pre m_pr := fun z hz1 hz2 => hk_pr_out z (by somega) (by somega) (by somega) (by somega)
        obtain ⟨_, dEA⟩ := emitEncDecActive_det (spec := spec) (M := M) (oB + 81) (ite_else_blk (o' := oB + 81) hbActIte)
          bs v1 ph tb_p hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m_pr (xsPh ph) hw hph_lt hdst_hb0 hlow0 hBlob hs0 hv1V hsl96 hsl100 hsl101 hsl103
          ((hk_pr_out (hp + 128 + sPtsFwd) (by somega) (by somega) (by somega) (by somega)).symm ▸ sliceChain_mono hSC0 le_rfl le_rfl hag_pr)
          ((hk_pr_out (hp + 128 + sPolFwd) (by somega) (by somega) (by somega) (by somega)).symm ▸ sliceChain_mono hSC1 le_rfl le_rfl hag_pr)
          ((hk_pr_out (hp + 128 + sDecFwd) (by somega) (by somega) (by somega) (by somega)).symm ▸ sliceChain_mono hSC2 le_rfl le_rfl hag_pr)
          hsT4_pr (by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne, Function.update_self])
          (by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne, Function.update_self])
          (by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne, Function.update_self])
          (by dsimp only [m_pr]; unfold encDecPrepMem; simp (discharger := somega) only [Function.update_of_ne, Function.update_self])
          (Function.update_self ..) hfBs hfh
        rw [hxs_step] at dEA
        exact detMonoEx (iteFalse (L := 463) hbActIte (fun c pc' ⟨hV, h1, h2⟩ => ⟨v1Stream_goto c pc' hV, h1, h2⟩)
          (lift_ex dEA (fun _ h => h) (fun _ _ _ ⟨hV, hkA⟩ =>
            ⟨hV, (hkA _ (by somega) (by somega) (by somega) (by somega) (by somega)).trans hsT4_pr,
             fun z hz h1 h2 hnot => (hkA z hz h1 h2 (by somega) (by somega)).trans (hk_pr_out z hz h1 h2 hnot)⟩))
          (fun _ _ ⟨_, _, hxA, hu1, _⟩ => by simp [condHolds, hxA, hu1, hpr1]) (fun _ _ ⟨hV, hm, _, _, hxE⟩ => ⟨hV, hm, hxE hpr1⟩)
          (hle := by simp [emitEncDecActive_length]) (hL := by simp [emitEncDecActive_length]))
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [tAct]; omega)
    have sInc := lift_ex (v1Stream_incScr_det (spec := spec) (M := M) sTmp4 2 (oB + 543) hbInc fp hp hpDyn q0 hp_rev ph m_in (xsPh (ph + 1)) hw (by decide) (by decide) (by omega) (by decide) hfh)
      (Pre' := fun c2 => V1Stream w fp hp hpDyn q0 m_in hp_rev (xsPh (ph + 1)) c2 ∧ c2.data.mem (hp + 128 + sTmp4) = ph ∧
        ∀ z, z < hp_rev + 2 → z ≠ hp + 128 → z ≠ hp + 128 + sCur → ¬(hp + 128 + 13 ≤ z ∧ z ≤ hp + 128 + 30) → c2.data.mem z = m_pre z)
      (Post := St (ph + 1))
      (fun _ ⟨hV, hsT4, _⟩ => ⟨hV, hsT4⟩)
      (fun _ _ ⟨_, _, hk2⟩ ⟨hV, hu2, hu4, hmem'⟩ => ⟨by omega, hV, hu2, hu4, by rw [hmem', Function.update_self],
        fun z hz h1 h2 hnot => by rw [hmem', Function.update_of_ne (by somega)]; exact hk2 z hz h1 h2 hnot⟩)
    exact seq_ex (t := tStep) (lift_ex sPrep.choose_spec (fun _ ⟨⟨_, hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ h => h))
      (seq_ex sAct sInc) (ht := by dsimp only [tStep, tAct]; generalize (64000 - (xsPh ph).length) - (64000 - (xsPh (ph + 1)).length) = D; clear * -; omega)

private theorem closeV1Blob_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o closeBytesBlobCode)
    (fp hp hpDyn q0 hp_rev : Nat) (m_in : Nat → Nat) (raw : Bytes)
    (hw : 64 ≤ w)
    (hfh : Fits w (hp_rev + (9 * (raw.take 64000).length) / w + 3)) :
    let k := (raw.take 64000).length
    let hp1 := hp_rev + (9 * k) / w + 3
    DetB (spec := spec) w M p o 7
      (V1Stream w fp hp hpDyn q0 m_in hp_rev raw)
      (execs closeBytesBlobCode)
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (some (raw.take 64000)) (c'.data.mem (hpDyn + 1)))
      7 := by
  intro k hp1
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hk_le : k ≤ 64000 := by dsimp only [k]; exact List.length_take_le _ _
  have hdiv0 : 0 ≤ (9 * k) / w := Nat.zero_le _
  have hdiv_le : (9 * k) / w ≤ 9000 := by
    have : 9 * k ≤ 576000 := by omega
    have := Nat.div_le_div this hw (by decide : 64 ≠ 0); omega
  change Fits w (hp_rev + (9 * k) / w + 3) at hfh
  refine (det_straight_len closeBytesBlobCode o 7 hb rfl).mono'
    (fun c ⟨⟨_, _, _, _, hhd, hcur, _⟩, ⟨hW, _, _⟩, _, _, hD, hP, _, _, _⟩ => by
      change c.data.regs xP = 9 * k at hP
      det_simp [closeBytesBlobCode, hW, hD, hP]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by somega), fits_64 hw (by somega),
        fits_64 hw (by somega), fits_mono hfh (by somega), fits_mono hfh (by somega)⟩)
    (fun c _ ⟨hI, ⟨hW, _, _⟩, hd1, hr0, hD, hP, _, hbits, hinv⟩ _ => ?_) le_rfl
  have hhd := hI.2.2.2.2.1; have hcur := hI.2.2.2.2.2.1
  set c' := execs closeBytesBlobCode c
  have hmem' : c'.data.mem = Function.update c.data.mem (hp_rev + 1) (9 * k + 1) := by
    det_simp [c', closeBytesBlobCode, hD, hP]; rw [show hp_rev + 2 - 1 = hp_rev + 1 by omega]
  have hk_ne : ∀ z, z ≠ hp_rev + 1 → c'.data.mem z = c.data.mem z := fun z hne => by rw [hmem', Function.update_of_ne hne]
  refine ⟨outInv_of_keep hI (by simp [c', closeBytesBlobCode, hI.1])
      (by det_simp [c', closeBytesBlobCode, hI.2.1])
      (by det_simp [c', hp1, closeBytesBlobCode, hD, hP, hW]; generalize (9 * k) / w = q; omega)
      (by det_simp [c', closeBytesBlobCode, hI.2.2.2.1]) (by dsimp only [hp1]; omega)
      (fun z hz => hk_ne z (by omega)), ?_⟩
  have hd1' : c'.data.mem (hpDyn + 1) = hp_rev := (hk_ne _ (by omega)).trans hd1
  have hr0' : c'.data.mem hp_rev = hp_rev + 1 := (hk_ne _ (by omega)).trans hr0
  rw [hd1']
  let slice := raw.take 64000
  have hsl_len : slice.length = k := rfl
  have hLb : (BitCodec.encode slice).length = 9 * k + 1 := by rw [enc_len, hsl_len]
  have hwf : wordsFor w (BitCodec.encode slice).length = (9 * k) / w + 1 := by
    rw [hLb, wordsFor_eq hw0 (by omega)]; simp
  have hBlobOut : BlobAt w c'.data.mem (hpDyn + 5) hp1 (hp_rev + 1) (BitCodec.encode slice) := by
    refine ⟨by rw [hmem', Function.update_self, hLb], by omega,
      by rw [hwf]; dsimp only [hp1]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]
    intro i hi
    rw [hLb] at hi
    have hgd : (BitCodec.encode slice)[i]'(by rw [hLb]; exact hi) =
        (BitCodec.encode slice).getD i false := by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLb]; exact hi)]
    have hsb_eq : sb w c'.data.mem (hp_rev + 1 + 1) i = sb w c.data.mem (hp_rev + 2) i := by
      unfold sb
      rw [show hp_rev + 1 + 1 = hp_rev + 2 by omega,
        hk_ne _ (by generalize i / w = q; omega)]
    rw [hsb_eq, hgd]
    by_cases hi9 : i < 9 * k
    · rw [hbits i hi9, encode_eq_fl slice, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_append, fl_length]; omega),
        Option.getD_some, List.getElem_append_left (by rw [fl_length]; exact hi9)]
    · obtain rfl : i = 9 * k := by omega
      rw [show 9 * k = 9 * slice.length by rfl, enc_gD_last slice]
      unfold sb
      exact testBit_false_of_lt_pow hinv le_rfl
  have hRB : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
      (B 32) slice (hp_rev + 1) :=
    bytes_repr slice (by omega) (by rw [hsl_len]; exact fits_64 hw (by omega)) hBlobOut
  exact repr_some_mk hRB hr0' (by omega) hcur (by dsimp only [hp1]; omega)

@[expose] def v1HeapEnd (w hpDyn : Nat) (bs : Bytes) (v1 : FlatV1) : Nat :=
  if v1.outerPresent = 0 then hpDyn + 5
  else if v1.varTag = 0 then hpDyn + 8
  else
    let hp_rev := hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)
    hp_rev + (9 * ((v1.encodeRawBytes bs).take 64000).length) / w + 3

theorem v1HeapEnd_bounds (hpDyn : Nat) (bs : Bytes) (v1 : FlatV1) (hw : 64 ≤ w) :
    hpDyn + 5 ≤ v1HeapEnd w hpDyn bs v1 ∧
    v1HeapEnd w hpDyn bs v1 ≤
      hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9008 := by
  unfold v1HeapEnd
  split_ifs
  · omega
  · omega
  · dsimp only
    have hk : ((v1.encodeRawBytes bs).take 64000).length ≤ 64000 := List.length_take_le _ _
    have hdiv : (9 * ((v1.encodeRawBytes bs).take 64000).length) / w ≤ 9000 := by
      have : 9 * ((v1.encodeRawBytes bs).take 64000).length ≤ 576000 := by omega
      have := Nat.div_le_div this hw (by decide : 64 ≠ 0); omega
    generalize (9 * ((v1.encodeRawBytes bs).take 64000).length) / w = q at hdiv ⊢
    omega

private theorem v1NonZeroArm_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o (v1NonZeroArm w o))
    (bs : Bytes) (v1 : FlatV1) (encPtsRev encPolysRev decPtsRev : List SliceRef)
    (hb0 fp dst hp hpDyn x q0 : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hhd : hp + 256 ≤ hpDyn) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hv1V : v1.Valid bs.length)
    (hvt_ne : v1.varTag ≠ 0)
    (heqPts : encPtsRev.reverse = v1.encPts)
    (heqPol : encPolysRev.reverse = v1.encPolys)
    (heqDec : decPtsRev.reverse = v1.decPts)
    (hSCPts : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) encPtsRev)
    (hSCPol : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) encPolysRev)
    (hSCDec : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) decPtsRev)
    (hsl81 : m_in (hp + 81) = v1.varTag)
    (hsl82 : m_in (hp + 82) = v1.ucPresent)
    (hsl83 : m_in (hp + 83) = v1.ucEpoch)
    (hsl84 : m_in (hp + 84) = v1.authPresent)
    (hsl85 : m_in (hp + 85) = v1.authRoot.pos) (hsl86 : m_in (hp + 86) = v1.authRoot.len)
    (hsl87 : m_in (hp + 87) = v1.authMac.pos)  (hsl88 : m_in (hp + 88) = v1.authMac.len)
    (hsl89 : m_in (hp + 89) = v1.b3.pos)       (hsl90 : m_in (hp + 90) = v1.b3.len)
    (hsl91 : m_in (hp + 91) = v1.b4.pos)       (hsl92 : m_in (hp + 92) = v1.b4.len)
    (hsl93 : m_in (hp + 93) = v1.b5.pos)       (hsl94 : m_in (hp + 94) = v1.b5.len)
    (hsl95 : m_in (hp + 95) = v1.encPresent)
    (hsl96 : m_in (hp + 96) = v1.encIdx)
    (hsl99 : m_in (hp + 99) = v1.decPresent)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded)
    (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9010)) :
    let hp_rev := hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)
    let hp1 := hp_rev + (9 * ((v1.encodeRawBytes bs).take 64000).length) / w + 3
    ∃ g, DetB (spec := spec) w M p o 1490
      (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (some ((v1.encodeRawBytes bs).take 64000)) (c'.data.mem (hpDyn + 1)))
      (17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
        (v1.encPts.map SliceRef.len).sum +
        (v1.encPolys.map SliceRef.len).sum +
        (v1.decPts.map SliceRef.len).sum + 4492000) := by
  intro hp_rev hp1
  have h576 : 576000 / w ≤ 9000 := Nat.div_le_div le_rfl hw (by decide : 64 ≠ 0)
  have h576_0 : 0 ≤ 576000 / w := Nat.zero_le _
  have hfit_emit : Fits w (hp_rev + 2 + 576000 / w + 1) :=
    fits_mono hfh (by dsimp only [hp_rev]; generalize 576000 / w = q at h576 ⊢; omega)
  have hfit_rev : Fits w hp_rev := fits_mono hfh (by dsimp only [hp_rev]; omega)
  have hk_take : ((v1.encodeRawBytes bs).take 64000).length ≤ 64000 := List.length_take_le _ _
  have hdiv_take : (9 * ((v1.encodeRawBytes bs).take 64000).length) / w ≤ 9000 := by
    have : 9 * ((v1.encodeRawBytes bs).take 64000).length ≤ 576000 := by omega
    have := Nat.div_le_div this hw (by decide : 64 ≠ 0); omega
  have hfit_hp1 : Fits w hp1 := fits_mono hfh (by
    dsimp only [hp1, hp_rev]
    generalize (9 * ((v1.encodeRawBytes bs).take 64000).length) / w = q at hdiv_take ⊢
    omega)
  have hbR : BlockAt p o
      (revAll3Code o ++ (calcAuthAndUcLenCode (o + 85) ++ (calcEncDecLenCode (o + 215) ++
        (calcChkLenCode (o + 302) ++ (openV1OutCode w ++ (emitV1OuterHdr (o + 433) ++
          (emitV1UcCode (o + 508) ++ (emitV1EncDecCode (o + 924) ++ closeBytesBlobCode)))))))) := by
    simpa only [v1NonZeroArm, List.append_assoc] using hb
  obtain ⟨hb1, r1⟩ := blk_split (oB := o + 85) hbR
  obtain ⟨hb2, r2⟩ := blk_split (oB := o + 215) r1
  obtain ⟨hb3, r3⟩ := blk_split (oB := o + 302) r2
  obtain ⟨hb4, r4⟩ := blk_split (oB := o + 408) r3
  obtain ⟨hb5, r5⟩ := blk_split (oB := o + 433) r4
  obtain ⟨hb6, r6⟩ := blk_split (oB := o + 508) r5
  obtain ⟨hb7, r7⟩ := blk_split (oB := o + 924) r6
  obtain ⟨hb8, hb9⟩ := blk_split (oB := o + 1483) r7
  clear hb hbR r1 r2 r3 r4 r5 r6 r7
  -- 1. revAll3_det (85 instrs at o)
  have s1 := revAll3_det (spec := spec) (M := M) o hb1 bs v1 encPtsRev encPolysRev decPtsRev
    fp hp hpDyn q0 m_in hw hhd hv1V heqPts heqPol heqDec hSCPts hSCPol hSCDec hfBs hfit_rev
  let FwdC (m : Nat → Nat) : Prop :=
    SliceChain m (hpDyn + 5) hp_rev (m (hp + 128 + sPtsFwd)) v1.encPts ∧
    SliceChain m (hpDyn + 5) hp_rev (m (hp + 128 + sPolFwd)) v1.encPolys ∧
    SliceChain m (hpDyn + 5) hp_rev (m (hp + 128 + sDecFwd)) v1.decPts
  have keepFwd : ∀ {m1 m2 : Nat → Nat}, FwdC m1 → AgreeOn (hpDyn + 5) hp_rev m1 m2 →
      m2 (hp + 128 + sPtsFwd) = m1 (hp + 128 + sPtsFwd) →
      m2 (hp + 128 + sPolFwd) = m1 (hp + 128 + sPolFwd) →
      m2 (hp + 128 + sDecFwd) = m1 (hp + 128 + sDecFwd) → FwdC m2 :=
    fun ⟨h0, h1, h2⟩ hag e0 e1 e2 =>
      ⟨e0.symm ▸ sliceChain_mono h0 le_rfl le_rfl hag,
       e1.symm ▸ sliceChain_mono h1 le_rfl le_rfl hag,
       e2.symm ▸ sliceChain_mono h2 le_rfl le_rfl hag⟩
  let Sums (m : Nat → Nat) : Prop :=
    m (hp + 128 + sPtsSum) = repSlicesLen v1.encPts ∧
    m (hp + 128 + sPolSum) = repSlicesLen v1.encPolys ∧
    m (hp + 128 + sDecSum) = repSlicesLen v1.decPts
  let Len2 (m : Nat → Nat) : Prop :=
    m (hp + 128 + sAuthL) = v1AuthLen v1 ∧ m (hp + 128 + sUcL) = v1UcLen v1
  let LenED (m : Nat → Nat) : Prop :=
    m (hp + 128 + sEncL) = v1EncLen v1 ∧ m (hp + 128 + sDecL) = v1DecLen v1
  let MidLen (c : RAMCfg numRegs) : Prop :=
    OutInv fp hp hpDyn q0 m_in hp_rev c ∧ FwdC c.data.mem ∧ Len2 c.data.mem ∧ LenED c.data.mem ∧
    c.data.mem (hp + 128 + sChkL) = (v1ChunkedRaw v1 bs).length % 2 ^ 64
  -- 2..4. Length pass (calcAuthAndUcLen + calcEncDecLen + calcChkLen, 323 instrs at o + 85 .. o + 408)
  have s234 : ∃ g, DetB (spec := spec) w M p (o + 85) 323
      (fun c1 => OutInv fp hp hpDyn q0 m_in hp_rev c1 ∧ FwdC c1.data.mem ∧ Sums c1.data.mem) g
      (fun _ c4 => MidLen c4) 1450 := by
    have s2 : ∃ g, DetB (spec := spec) w M p (o + 85) 130
        (fun c1 => OutInv fp hp hpDyn q0 m_in hp_rev c1 ∧ FwdC c1.data.mem ∧ Sums c1.data.mem) g
        (fun _ c2 => OutInv fp hp hpDyn q0 m_in hp_rev c2 ∧ FwdC c2.data.mem ∧ Sums c2.data.mem ∧ Len2 c2.data.mem) 750 := by
      refine det_param_ex (fun c => c.data.mem) fun m1 => ?_
      obtain ⟨_, d2⟩ := calcAuthAndUcLen_det (spec := spec) (M := M) (o + 85) hb2 bs v1
        fp hp hpDyn q0 hp_rev m_in m1 hw hv1V hsl83 hsl84 hsl86 hsl88 hsl90 hsl92 hsl94 hfBs hfit_rev
      exact lift_ex d2 (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
        (fun _ c2 ⟨⟨_, hF, hS0, hS1, hS2⟩, hm⟩ ⟨hI, hAL, hUL, hk⟩ => by
          have hk' : ∀ s, s ≠ sCur → s ≠ sAuthL → s ≠ sUcL → c2.data.mem (hp + 128 + s) = m1 (hp + 128 + s) :=
            fun s h1 h2 h3 => hk _ (by omega) (by omega) (by omega)
          exact ⟨hI, keepFwd (hm ▸ hF) (fun z hz1 _ => hk z (by somega) (by somega) (by somega))
            (hk' _ (by decide) (by decide) (by decide)) (hk' _ (by decide) (by decide) (by decide))
            (hk' _ (by decide) (by decide) (by decide)),
            ⟨(hk' _ (by decide) (by decide) (by decide)).trans (hm ▸ hS0),
             (hk' _ (by decide) (by decide) (by decide)).trans (hm ▸ hS1),
             (hk' _ (by decide) (by decide) (by decide)).trans (hm ▸ hS2)⟩, hAL, hUL⟩)
    have s3 : ∃ g, DetB (spec := spec) w M p (o + 215) 87
        (fun c2 => OutInv fp hp hpDyn q0 m_in hp_rev c2 ∧ FwdC c2.data.mem ∧ Sums c2.data.mem ∧ Len2 c2.data.mem) g
        (fun _ c3 => OutInv fp hp hpDyn q0 m_in hp_rev c3 ∧ FwdC c3.data.mem ∧ Len2 c3.data.mem ∧ LenED c3.data.mem) 260 := by
      refine detParamWit (fun c => c.data.mem) fun m2 hm2w => ?_
      obtain ⟨cw, ⟨_, _, ⟨hS0, hS1, hS2⟩, _⟩, hm2⟩ := hm2w
      rw [hm2] at hS0 hS1 hS2
      obtain ⟨_, d3⟩ := calcEncDecLen_det (spec := spec) (M := M) (o + 215) hb3 bs v1
        fp hp hpDyn q0 hp_rev m_in m2 hw hv1V hsl96 hsl100 hsl101 hsl103 hS0 hS1 hS2 hfBs hfit_rev
      exact lift_ex d3 (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
        (fun _ c3 ⟨⟨_, hF, _, hAL, hUL⟩, hm⟩ ⟨hI, hEL, hDL, hk⟩ => by
          have hk' : ∀ s, s ≠ sEncL → s ≠ sDecL → c3.data.mem (hp + 128 + s) = m2 (hp + 128 + s) :=
            fun s h1 h2 => hk _ (by omega) (by omega)
          exact ⟨hI, keepFwd (hm ▸ hF) (fun z hz1 _ => hk z (by somega) (by somega))
            (hk' _ (by decide) (by decide)) (hk' _ (by decide) (by decide)) (hk' _ (by decide) (by decide)),
            ⟨(hk' _ (by decide) (by decide)).trans (hm ▸ hAL), (hk' _ (by decide) (by decide)).trans (hm ▸ hUL)⟩,
            hEL, hDL⟩)
    have s4 : ∃ g, DetB (spec := spec) w M p (o + 302) 106
        (fun c3 => OutInv fp hp hpDyn q0 m_in hp_rev c3 ∧ FwdC c3.data.mem ∧ Len2 c3.data.mem ∧ LenED c3.data.mem) g
        (fun _ c4 => MidLen c4) 440 := by
      refine detParamWit (fun c => c.data.mem) fun m3 hm3w => ?_
      obtain ⟨cw, ⟨_, _, ⟨_, hUL⟩, hEL, hDL⟩, hm3⟩ := hm3w
      rw [hm3] at hUL hEL hDL
      obtain ⟨_, d4⟩ := calcChkLen_det (spec := spec) (M := M) (o + 302) hb4 bs v1
        fp hp hpDyn q0 hp_rev m_in m3 hw hv1V hsl82 hsl95 hsl99 hUL hEL hDL hfit_rev
      exact lift_ex d4 (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
        (fun _ c4 ⟨⟨_, hF, ⟨hAL, _⟩, _⟩, hm⟩ ⟨hI, hChk, hk⟩ => by
          have hk' : ∀ s, s ≠ sCur → s ≠ sChkL → s ≠ sTmp0 → s ≠ sTmp1 → s ≠ sTmp2 →
              c4.data.mem (hp + 128 + s) = m3 (hp + 128 + s) :=
            fun s h1 h2 h3 h4 h5 => hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ⟨hI, keepFwd (hm ▸ hF) (fun z hz1 _ => hk z (by somega) (by somega) (by somega) (by somega) (by somega))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)),
            ⟨(hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hm ▸ hAL),
             (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hUL⟩,
            ⟨(hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEL,
             (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDL⟩, hChk⟩)
    exact seq_ex s2 (seq_ex s3 s4)
  -- 5..9. Stream open + outer hdr + Uc + EncDec + close (1082 instrs at o + 408 .. o + 1490)
  have sEmit : ∃ g, DetB (spec := spec) w M p (o + 408) 1082 MidLen g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (some ((v1.encodeRawBytes bs).take 64000)) (c'.data.mem (hpDyn + 1))) 4490000 := by
    let hdr : Bytes := [BitVec.ofNat 8 (8 * v1.varTag + 2)] ++ leb ((v1ChunkedRaw v1 bs).length % 2 ^ 64)
    let xs_uc : Bytes := hdr ++ (if v1.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v1 bs) else [])
    let xs_all : Bytes := xs_uc ++
      (if v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v1 bs) else []) ++
      (if v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v1.varTag + 2)) (v1DecRaw v1 bs) else [])
    have hraw_eq : xs_all = v1.encodeRawBytes bs := by
      rw [v1_encodeRawBytes_eq hv1V hvt_ne]; dsimp only [xs_all, xs_uc, hdr, encSubMsg, v1ChunkedRaw]
      simp only [List.append_assoc]
    have h56 : ∃ g, DetB (spec := spec) w M p (o + 408) 100 MidLen g
        (fun _ c6 => V1Stream w fp hp hpDyn q0 m_in hp_rev hdr c6 ∧ FwdC c6.data.mem ∧ Len2 c6.data.mem ∧ LenED c6.data.mem) 460 := by
      refine detParamWit (fun c => c.data.mem) fun m4 hm4w => ?_
      obtain ⟨cw, ⟨_, _, _, _, hC4⟩, hm4⟩ := hm4w
      rw [hm4] at hC4
      have d5 := openV1Out_det (spec := spec) (M := M) (o + 408) hb5 fp hp hpDyn q0 hp_rev
        m_in m4 hw (fits_mono hfh (by dsimp only [hp_rev]; omega))
      have s6 : ∃ g, DetB (spec := spec) w M p (o + 433) 75
          (fun c5 => V1Stream w fp hp hpDyn q0 m_in hp_rev [] c5 ∧
            ∀ z, z < hp_rev → z ≠ hp + 128 → z ≠ hpDyn + 1 → c5.data.mem z = m4 z) g
          (fun _ c6 => V1Stream w fp hp hpDyn q0 m_in hp_rev hdr c6 ∧
            ∀ z, z < hp_rev → z ≠ hp + 128 → z ≠ hpDyn + 1 → c6.data.mem z = m4 z) 435 := by
        refine detParamWit (fun c => c.data.mem) fun m5 hm5w => ?_
        obtain ⟨cw, ⟨hV5, hk5⟩, hm5⟩ := hm5w
        rw [hm5] at hk5
        have hhd5 := hV5.1.2.2.2.2.1; have hcur5 := hV5.1.2.2.2.2.2.1
        have hsChk5 : m5 (hp + 128 + sChkL) = (v1ChunkedRaw v1 bs).length % 2 ^ 64 :=
          (hk5 (hp + 128 + sChkL) (by somega) (by somega) (by somega)).trans hC4
        obtain ⟨_, d6⟩ := emitV1OuterHdr_det (spec := spec) (M := M) (o + 433) hb6 bs v1
          fp hp hpDyn q0 hp_rev m_in m5 hw hv1V.2.1 hsl81 hsChk5 hfit_emit
        exact lift_ex d6 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩)
          (fun _ _ _ ⟨hV, hk6⟩ => ⟨hV, fun z hz h1 h2 => (hk6 z (by somega) h1).trans (hk5 z hz h1 h2)⟩)
      exact lift_ex (seq_ex ⟨_, d5⟩ s6).choose_spec (fun _ ⟨⟨hI, _⟩, hm⟩ => ⟨hI, hm⟩)
        (fun _ c6 ⟨⟨hI0, hF, ⟨hAL, hUL⟩, ⟨hEL, hDL⟩, _⟩, hm⟩ ⟨hV, hk⟩ => by
          have hcur := hI0.2.2.2.2.2.1
          have hk' : ∀ s, 0 < s → s < 128 → c6.data.mem (hp + 128 + s) = m4 (hp + 128 + s) :=
            fun s h1 h2 => hk _ (by omega) (by omega) (by omega)
          exact ⟨hV, keepFwd (hm ▸ hF) (fun z hz1 hz2 => hk z hz2 (by somega) (by somega))
            (hk' _ (by decide) (by decide)) (hk' _ (by decide) (by decide)) (hk' _ (by decide) (by decide)),
            ⟨(hk' _ (by decide) (by decide)).trans (hm ▸ hAL), (hk' _ (by decide) (by decide)).trans (hm ▸ hUL)⟩,
            ⟨(hk' _ (by decide) (by decide)).trans (hm ▸ hEL), (hk' _ (by decide) (by decide)).trans (hm ▸ hDL)⟩⟩)
    have s7 : ∃ g, DetB (spec := spec) w M p (o + 508) 416
        (fun c6 => V1Stream w fp hp hpDyn q0 m_in hp_rev hdr c6 ∧ FwdC c6.data.mem ∧ Len2 c6.data.mem ∧ LenED c6.data.mem) g
        (fun _ c7 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_uc c7 ∧ FwdC c7.data.mem ∧ LenED c7.data.mem)
        (70 * ((64000 - hdr.length) - (64000 - xs_uc.length)) + 4000) := by
      refine detParamWit (fun c => c.data.mem) fun m6 hm6w => ?_
      obtain ⟨cw, ⟨_, _, ⟨hAL, hUL⟩, _⟩, hm6⟩ := hm6w
      rw [hm6] at hAL hUL
      obtain ⟨_, d7⟩ := emitV1Uc_det (spec := spec) (M := M) (o + 508) hb7 bs v1
        hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m6 hdr hw hdst_hb0 hlow0 hBlob hs0 hv1V
        hsl82 hsl83 hsl84 hsl85 hsl86 hsl87 hsl88 hsl89 hsl90 hsl91 hsl92 hsl93 hsl94 hAL hUL hfBs hfit_emit
      exact lift_ex d7 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩)
        (fun _ c7 ⟨⟨hV0, hF, _, hEL, hDL⟩, hm⟩ ⟨hV, hk⟩ => by
          have hcur := hV0.1.2.2.2.2.2.1
          have hk' : ∀ s, 0 < s → s < 128 → s ≠ sCur → s ≠ sTmp0 → s ≠ sTmp1 →
              c7.data.mem (hp + 128 + s) = m6 (hp + 128 + s) :=
            fun s h1 h2 h3 h4 h5 => hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ⟨hV, keepFwd (hm ▸ hF) (fun z hz1 hz2 => hk z (by somega) (by somega) (by somega) (by somega) (by somega))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide))
            (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)),
            ⟨(hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hm ▸ hEL),
             (hk' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hm ▸ hDL)⟩⟩)
    have s8 : ∃ g, DetB (spec := spec) w M p (o + 924) 559
        (fun c7 => V1Stream w fp hp hpDyn q0 m_in hp_rev xs_uc c7 ∧ FwdC c7.data.mem ∧ LenED c7.data.mem) g
        (fun _ c8 => V1Stream w fp hp hpDyn q0 m_in hp_rev (v1.encodeRawBytes bs) c8)
        (70 * ((64000 - xs_uc.length) - (64000 - xs_all.length)) + 5520) := by
      refine detParamWit (fun c => c.data.mem) fun m7 hm7w => ?_
      obtain ⟨cw, ⟨_, ⟨hSC0, hSC1, hSC2⟩, hEL, hDL⟩, hm7⟩ := hm7w
      rw [hm7] at hSC0 hSC1 hSC2 hEL hDL
      obtain ⟨_, d8⟩ := emitV1EncDec_det (spec := spec) (M := M) (o + 924) hb8 bs v1
        hb0 fp dst hp hpDyn x q0 hp_rev m0 m_in m7 xs_uc hw hdst_hb0 hlow0 hBlob hs0 hv1V
        hsl81 hsl95 hsl96 hsl99 hsl100 hsl101 hsl103 hSC0 hSC1 hSC2 hEL hDL hfBs hfit_emit
      exact lift_ex_t d8 (fun _ ⟨⟨hV, _⟩, hm⟩ => ⟨hV, hm⟩) (fun _ _ _ hV => hraw_eq ▸ hV) le_rfl
    have d9 := closeV1Blob_det (spec := spec) (M := M) ℓ Pt (o + 1483) hb9
      fp hp hpDyn q0 hp_rev m_in (v1.encodeRawBytes bs) hw hfit_hp1
    have hlen_hu : hdr.length ≤ xs_uc.length := by dsimp only [xs_uc]; simp [List.length_append]
    have hlen_ua : xs_uc.length ≤ xs_all.length := by dsimp only [xs_all]; simp only [List.length_append]; omega
    exact seq_ex (t := 4490000) h56 (seq_ex s7 (seq_ex s8 ⟨_, d9⟩ (ho := by clear * -; omega)) (ho := by clear * -; omega))
      (ho := by clear * -; omega) (ht := by clear_value hdr xs_uc xs_all; clear * - hlen_hu hlen_ua; omega)
  exact seq_ex (detMonoEx s1 (fun _ h => h) (fun _ _ _ ⟨hI, h0, h1, h2, h3, h4, h5⟩ => ⟨hI, ⟨h0, h1, h2⟩, h3, h4, h5⟩))
    (seq_ex s234 sEmit (ho := by clear * -; omega))
    (ho := by clear * -; omega)
    (ht := by
      generalize 17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
        (v1.encPts.map SliceRef.len).sum + (v1.encPolys.map SliceRef.len).sum +
        (v1.decPts.map SliceRef.len).sum = K
      clear * -; omega)

theorem buildOptV1_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (o : Nat) (hb : BlockAt p o (buildOptV1Code w o))
    (bs : Bytes) (v1 : FlatV1) (encPtsRev encPolysRev decPtsRev : List SliceRef)
    (hb0 fp dst hp hpDyn x q0 : Nat) (m0 m_in : Nat → Nat)
    (hw : 64 ≤ w) (hhd : hp + 256 ≤ hpDyn) (hdst_hb0 : fp + dst < hb0)
    (hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hs0 : m_in hp = x + 1)
    (hv1V : v1.Valid bs.length)
    (heqPts : encPtsRev.reverse = v1.encPts)
    (heqPol : encPolysRev.reverse = v1.encPolys)
    (heqDec : decPtsRev.reverse = v1.decPts)
    (hSCPts : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) encPtsRev)
    (hSCPol : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) encPolysRev)
    (hSCDec : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) decPtsRev)
    (hsl80 : m_in (hp + 80) = v1.outerPresent)
    (hsl81 : m_in (hp + 81) = v1.varTag)
    (hsl82 : m_in (hp + 82) = v1.ucPresent)
    (hsl83 : m_in (hp + 83) = v1.ucEpoch)
    (hsl84 : m_in (hp + 84) = v1.authPresent)
    (hsl85 : m_in (hp + 85) = v1.authRoot.pos) (hsl86 : m_in (hp + 86) = v1.authRoot.len)
    (hsl87 : m_in (hp + 87) = v1.authMac.pos)  (hsl88 : m_in (hp + 88) = v1.authMac.len)
    (hsl89 : m_in (hp + 89) = v1.b3.pos)       (hsl90 : m_in (hp + 90) = v1.b3.len)
    (hsl91 : m_in (hp + 91) = v1.b4.pos)       (hsl92 : m_in (hp + 92) = v1.b4.len)
    (hsl93 : m_in (hp + 93) = v1.b5.pos)       (hsl94 : m_in (hp + 94) = v1.b5.len)
    (hsl95 : m_in (hp + 95) = v1.encPresent)
    (hsl96 : m_in (hp + 96) = v1.encIdx)
    (hsl99 : m_in (hp + 99) = v1.decPresent)
    (hsl100 : m_in (hp + 100) = v1.decPtsNeeded)
    (hsl101 : m_in (hp + 101) = v1.decPolys)
    (hsl103 : m_in (hp + 103) = v1.decIsComplete)
    (hfBs : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9010)) :
    let hp1 := v1HeapEnd w hpDyn bs v1
    ∃ g, DetB (spec := spec) w M p o 1523
      (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (v1.toOptBytes bs) (c'.data.mem (hpDyn + 1)))
      (17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
        (v1.encPts.map SliceRef.len).sum +
        (v1.encPolys.map SliceRef.len).sum +
        (v1.decPts.map SliceRef.len).sum + 4492020) := by
  intro hp1
  have hw0 : 0 < w := by omega
  have hop01 : v1.outerPresent ≤ 1 := hv1V.1
  let tBound := 17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
    (v1.encPts.map SliceRef.len).sum +
    (v1.encPolys.map SliceRef.len).sum +
    (v1.decPts.map SliceRef.len).sum + 4492020
  have hbR : BlockAt p o
      ((ldSlotHi 80 xA +++ [.const u1 0]) +++
       iteCode (.eq xA u1)
         ((ldSlotHi 81 xA +++ [.const u1 0]) +++
           iteCode (.eq xA u1) (v1NonZeroArm w (o + 10)) v1EmptyArm (o + 9))
         v1NoneArm
         (o + 4)) := by
    simpa only [buildOptV1Code, List.append_assoc] using hb
  obtain ⟨hbP80, hbOutIte⟩ := blk_split (oB := o + 4) hbR
    (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotHi_length])
  clear hb hbR
  have dP80 : ∃ g, DetB (spec := spec) w M p o 4
      (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
      (fun _ c1 => OutInv fp hp hpDyn q0 m_in (hpDyn + 5) c1 ∧
        c1.data.regs xA = v1.outerPresent ∧ c1.data.regs u1 = 0) 4 := by
    have ha : hp + 128 - 48 = hp + 80 := by omega
    det_blk hbP80 [ldSlotHi, ha, hsl80] unfolding [OutInv]
  rcases (show v1.outerPresent = 0 ∨ v1.outerPresent = 1 by omega) with hop0 | hop1
  · -- v1.outerPresent = 0 -> v1NoneArm (7 instrs at o + 1516)
    have hhp1_eq : hp1 = hpDyn + 5 := by dsimp only [hp1, v1HeapEnd]; simp [hop0]
    have hopt_none : v1.toOptBytes bs = none := by unfold FlatV1.toOptBytes; simp [hop0]
    have hbNone := ite_then_blk (o' := o + 1516) hbOutIte
      (ho := by simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotHi_length, iteCode_length, v1NonZeroArm_length, v1EmptyArm_length])
    have hNone : ∃ g, DetB (spec := spec) w M p (o + 1516) 7
        (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
            (.opt (B 32)) (v1.toOptBytes bs) (c'.data.mem (hpDyn + 1))) 7 := by
      refine ⟨_, (det_straight_len v1NoneArm (o + 1516) 7 hbNone rfl).mono'
        (fun c hI => by
          have hxF := hI.2.2.2.1; have hsR' : c.data.mem (hp + 128 + 31) = hpDyn := hI.2.2.2.2.2.2.1
          det_simp [v1NoneArm, ldScr, sRes, hxF, hsR']; and_intros <;> fits_close)
        (fun c _ hI _ => by
          have hxF := hI.2.2.2.1; have hsR' : c.data.mem (hp + 128 + 31) = hpDyn := hI.2.2.2.2.2.2.1
          have hmem' : (execs v1NoneArm c).data.mem = Function.update c.data.mem (hpDyn + 1) 0 := by
            det_simp [v1NoneArm, ldScr, sRes, hxF, hsR']
          exact ⟨hhp1_eq ▸ outInv_of_upd hI (by rfl) (fun z hz => by
              rw [hmem', Function.update_of_ne (by unfold sRes at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> omega)]),
            by rw [hopt_none, hmem', Function.update_self]; rfl⟩) le_rfl⟩
    exact seq_ex (t := tBound) dP80 (iteTrue (L := 1519) hbOutIte hNone
      (fun c _ ⟨_, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hop0]) (fun _ _ ⟨hI, _, _⟩ => hI)
      (hoT := by simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotHi_length, iteCode_length, v1NonZeroArm_length, v1EmptyArm_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotHi_length, iteCode_length, v1NonZeroArm_length, v1EmptyArm_length, v1NoneArm_length]))
      (ht := by dsimp only [tBound]; omega)
  · -- v1.outerPresent = 1 -> inner branch on varTag (1510 instrs at o + 5 .. o + 1515)
    have hopt_some : v1.toOptBytes bs = some ((v1.encodeRawBytes bs).take 64000) := by
      unfold FlatV1.toOptBytes; simp [hop1]
    obtain ⟨hbP81, hbInIte⟩ := blk_split (oB := o + 9) (ite_else_blk (o' := o + 5) hbOutIte)
      (ho := by simp only [List.length_append, List.length_cons, List.length_nil, ldSlotHi_length])
    have dP81 : ∃ g, DetB (spec := spec) w M p (o + 5) 4
        (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
        (fun _ c2 => OutInv fp hp hpDyn q0 m_in (hpDyn + 5) c2 ∧
          c2.data.regs xA = v1.varTag ∧ c2.data.regs u1 = 0) 4 := by
      have ha : hp + 128 - 47 = hp + 81 := by omega
      det_blk hbP81 [ldSlotHi, ha, hsl81] unfolding [OutInv]
    have sInIte : ∃ g, DetB (spec := spec) w M p (o + 9) 1506
        (fun c2 => OutInv fp hp hpDyn q0 m_in (hpDyn + 5) c2 ∧
          c2.data.regs xA = v1.varTag ∧ c2.data.regs u1 = 0) g
        (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
          Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
            (.opt (B 32)) (v1.toOptBytes bs) (c'.data.mem (hpDyn + 1)))
        (tBound - 15) := by
      by_cases hvt0 : v1.varTag = 0
      · -- varTag = 0 -> v1EmptyArm (14 instrs at o + 1501)
        have hhp1_eq : hp1 = hpDyn + 8 := by dsimp only [hp1, v1HeapEnd]; simp [hop1, hvt0]
        have hraw_nil : (v1.encodeRawBytes bs).take 64000 = [] := by unfold FlatV1.encodeRawBytes; simp [hvt0]
        have hbEmp := ite_then_blk (o' := o + 1501) hbInIte (ho := by simp only [v1NonZeroArm_length])
        have hEmp : ∃ g, DetB (spec := spec) w M p (o + 1501) 14
            (OutInv fp hp hpDyn q0 m_in (hpDyn + 5)) g
            (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧
              Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (hpDyn + 5) hp1 c'.data.mem
                (.opt (B 32)) (v1.toOptBytes bs) (c'.data.mem (hpDyn + 1))) 14 := by
          refine ⟨_, (det_straight_len v1EmptyArm (o + 1501) 14 hbEmp rfl).mono'
            (fun c hI => by
              have hhp := hI.2.2.1; have hxF := hI.2.2.2.1; have hsR' : c.data.mem (hp + 128 + 31) = hpDyn := hI.2.2.2.2.2.2.1
              det_simp [v1EmptyArm, ldScr, sRes, hhp, hxF, hsR']; and_intros <;> fits_close)
            (fun c _ hI _ => ?_) le_rfl⟩
          set c' := execs v1EmptyArm c
          have hfp := hI.2.1; have hhp := hI.2.2.1; have hxF := hI.2.2.2.1
          have hsR' : c.data.mem (hp + 128 + 31) = hpDyn := hI.2.2.2.2.2.2.1
          have hmem' : c'.data.mem =
              Function.update (Function.update (Function.update
                (Function.update c.data.mem (hpDyn + 1) (hpDyn + 5)) (hpDyn + 5) (hpDyn + 6))
                (hpDyn + 6) 1) (hpDyn + 7) 0 := by
            det_simp [c', v1EmptyArm, ldScr, sRes, hhp, hxF, hsR']
          have hq' : c'.queries = q0 := by simp [c', v1EmptyArm, ldScr, hI.1]
          have hfp' : c'.data.regs regFp = fp := by det_simp [c', v1EmptyArm, ldScr, hfp]
          have hhp' : c'.data.regs regHp = hp1 := by rw [hhp1_eq]; det_simp [c', v1EmptyArm, ldScr, hhp]
          have hxF' : c'.data.regs xF = hp + 128 := by det_simp [c', v1EmptyArm, ldScr, hxF]
          clear_value c'
          have hk_lo : ∀ z, z < hpDyn + 5 → z ≠ hpDyn + 1 → c'.data.mem z = c.data.mem z := fun z hz hne => by
            rw [hmem']; simp (discharger := omega) only [Function.update_of_ne]
          refine ⟨⟨hq', hfp', hhp', hxF', hhd, by rw [hhp1_eq]; omega,
            (hk_lo _ (by unfold sRes; omega) (by unfold sRes; omega)).trans hI.2.2.2.2.2.2.1,
            (hk_lo _ (by omega) (by omega)).trans hI.2.2.2.2.2.2.2.1,
            (hk_lo _ (by omega) (by omega)).trans hI.2.2.2.2.2.2.2.2.1,
            fun z hz => (hk_lo z (by omega) (by omega)).trans (hI.2.2.2.2.2.2.2.2.2.1 z hz),
            fun z hz1 hz2 => (hk_lo z (by omega) (by omega)).trans (hI.2.2.2.2.2.2.2.2.2.2 z hz1 hz2)⟩, ?_⟩
          rw [hopt_some, hraw_nil, hhp1_eq]
          have hd1' : c'.data.mem (hpDyn + 1) = hpDyn + 5 := by rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
          have hr5' : c'.data.mem (hpDyn + 5) = hpDyn + 6 := by rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
          have hr6' : c'.data.mem (hpDyn + 6) = 1 := by rw [hmem']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
          have hr7' : c'.data.mem (hpDyn + 7) = 0 := by rw [hmem']; exact Function.update_self ..
          rw [hd1']
          have hLb : (BitCodec.encode ([] : Bytes)).length = 1 := enc_len []
          have hwf : wordsFor w (BitCodec.encode ([] : Bytes)).length = 1 := by rw [hLb, wordsFor_eq hw0 (by decide)]; simp
          have hBlobNil : BlobAt w c'.data.mem (hpDyn + 5) (hpDyn + 8) (hpDyn + 6) (BitCodec.encode ([] : Bytes)) := by
            refine ⟨by rw [hr6', hLb], by omega, by rw [hwf], ?_⟩
            rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi; obtain rfl : i = 0 := by omega
            have hgd : (BitCodec.encode ([] : Bytes))[0]'(by rw [hLb]; decide) = (BitCodec.encode ([] : Bytes)).getD 0 false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLb]; decide), Option.getD_some]
            rw [hgd, show (0 : Nat) = 9 * ([] : Bytes).length by rfl, enc_gD_last []]; unfold sb
            simp [Nat.zero_div, show hpDyn + 6 + 1 = hpDyn + 7 by omega, hr7']
          exact repr_some_mk (bytes_repr [] (by omega) (fits_64 hw (by decide)) hBlobNil) hr5' (by omega) le_rfl (by omega)
        exact ite_true_ex _ _ _ (o + 9) hbInIte hEmp
          (fun c _ ⟨_, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hvt0]) (fun _ _ ⟨hI, _, _⟩ => hI)
          (hoT := by simp only [v1NonZeroArm_length]) (hlt := rfl)
          (hL := by simp only [v1NonZeroArm_length, v1EmptyArm_length]) (ht := by dsimp only [tBound]; omega)
      · -- varTag ≠ 0 -> v1NonZeroArm (1490 instrs at o + 10)
        have hhp1_eq : hp1 =
            (hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)) +
              (9 * ((v1.encodeRawBytes bs).take 64000).length) / w + 3 := by
          dsimp only [hp1, v1HeapEnd]; simp [hop1, hvt0]
        obtain ⟨gNZ, dNZ⟩ := v1NonZeroArm_det (spec := spec) (M := M) ℓ Pt (o + 10)
          (ite_else_blk (o' := o + 10) hbInIte) bs v1 encPtsRev encPolysRev decPtsRev hb0 fp dst hp hpDyn x q0
          m0 m_in hw hhd hdst_hb0 hlow0 hBlob hs0 hv1V hvt0 heqPts heqPol heqDec hSCPts hSCPol hSCDec
          hsl81 hsl82 hsl83 hsl84 hsl85 hsl86 hsl87 hsl88 hsl89 hsl90 hsl91 hsl92 hsl93
          hsl94 hsl95 hsl96 hsl99 hsl100 hsl101 hsl103 hfBs hfh
        rw [← hhp1_eq, ← hopt_some] at dNZ
        exact ite_false_ex _ _ _ (o + 9) hbInIte (fun c pc' ⟨hI, hR⟩ => ⟨outInv_goto c pc' hI, hR⟩) ⟨gNZ, dNZ⟩
          (fun c _ ⟨_, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hvt0]) (fun _ _ ⟨hI, _, _⟩ => hI)
          (hle := by simp only [v1NonZeroArm_length]) (hL := by simp only [v1NonZeroArm_length, v1EmptyArm_length])
          (ht := by dsimp only [tBound]; omega)
    exact seq_ex (t := tBound) dP80 (iteFalse (L := 1519) hbOutIte
      (fun c pc' ⟨hI, hR⟩ => ⟨outInv_goto c pc' hI, hR⟩) (seq_ex dP81 sInIte)
      (fun c _ ⟨_, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hop1]) (fun _ _ ⟨hI, _, _⟩ => hI)
      (hle := by simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotHi_length, iteCode_length, v1NonZeroArm_length, v1EmptyArm_length])
      (hL := by simp only [List.length_append, List.length_cons, List.length_nil,
        ldSlotHi_length, iteCode_length, v1NonZeroArm_length, v1EmptyArm_length, v1NoneArm_length]))
      (ht := by dsimp only [tBound]; omega)


end Det

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1
