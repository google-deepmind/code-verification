/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# SPQR v1.6.0 `States::from_pb` V2 Group 3 Arms (`Arm 4`, `Arm 6`)

Proves Arm 4 (`EkSentCt1Received`, `B8`, 45 blocks) and Arm 6 (`HeaderReceived`, `B63`, 58 blocks)
on `spqrStatesFromPbIR` using `VDec.V2`, `AtomSep.IPM`, and shared `StatesFromPbV2Defs` combinators.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (Val AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyDecoder PolynomialDecoder ProtoPolynomialDecoder ProtoAuthenticator Authenticator
  V1State States StatesResult spqrPolyApi spqrAuthApi
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE ENCAPSULATION_KEY_SIZE
  CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyDecoderOwn ProtoPolyDecoderOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyDecoderPBOwn PolynomialDecoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  polyDecoderFromPb_isOk
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPb_ir_10 spqrStatesFromPb_ir_104 spqrStatesFromPb_ir_105
  spqrStatesFromPb_ir_106 spqrStatesFromPb_ir_107 spqrStatesFromPb_ir_108 spqrStatesFromPb_ir_109
  spqrStatesFromPb_ir_11 spqrStatesFromPb_ir_12 spqrStatesFromPb_ir_13 spqrStatesFromPb_ir_130
  spqrStatesFromPb_ir_131 spqrStatesFromPb_ir_132 spqrStatesFromPb_ir_133 spqrStatesFromPb_ir_134
  spqrStatesFromPb_ir_135 spqrStatesFromPb_ir_14 spqrStatesFromPb_ir_15 spqrStatesFromPb_ir_16
  spqrStatesFromPb_ir_164 spqrStatesFromPb_ir_17 spqrStatesFromPb_ir_172 spqrStatesFromPb_ir_173
  spqrStatesFromPb_ir_174 spqrStatesFromPb_ir_175 spqrStatesFromPb_ir_179 spqrStatesFromPb_ir_18
  spqrStatesFromPb_ir_180 spqrStatesFromPb_ir_181 spqrStatesFromPb_ir_19 spqrStatesFromPb_ir_199
  spqrStatesFromPb_ir_20 spqrStatesFromPb_ir_207 spqrStatesFromPb_ir_208 spqrStatesFromPb_ir_209
  spqrStatesFromPb_ir_210 spqrStatesFromPb_ir_211 spqrStatesFromPb_ir_212 spqrStatesFromPb_ir_213
  spqrStatesFromPb_ir_303 spqrStatesFromPb_ir_304 spqrStatesFromPb_ir_305 spqrStatesFromPb_ir_306
  spqrStatesFromPb_ir_307 spqrStatesFromPb_ir_308 spqrStatesFromPb_ir_309 spqrStatesFromPb_ir_310
  spqrStatesFromPb_ir_311 spqrStatesFromPb_ir_354 spqrStatesFromPb_ir_355 spqrStatesFromPb_ir_356
  spqrStatesFromPb_ir_357 spqrStatesFromPb_ir_358 spqrStatesFromPb_ir_359 spqrStatesFromPb_ir_360
  spqrStatesFromPb_ir_361 spqrStatesFromPb_ir_375 spqrStatesFromPb_ir_384 spqrStatesFromPb_ir_385
  spqrStatesFromPb_ir_386 spqrStatesFromPb_ir_387 spqrStatesFromPb_ir_419 spqrStatesFromPb_ir_420
  spqrStatesFromPb_ir_421 spqrStatesFromPb_ir_422 spqrStatesFromPb_ir_423 spqrStatesFromPb_ir_424
  spqrStatesFromPb_ir_425 spqrStatesFromPb_ir_426 spqrStatesFromPb_ir_427 spqrStatesFromPb_ir_428
  spqrStatesFromPb_ir_433 spqrStatesFromPb_ir_434 spqrStatesFromPb_ir_435 spqrStatesFromPb_ir_436
  spqrStatesFromPb_ir_440 spqrStatesFromPb_ir_441 spqrStatesFromPb_ir_442 spqrStatesFromPb_ir_445
  spqrStatesFromPb_ir_446 spqrStatesFromPb_ir_447 spqrStatesFromPb_ir_448 spqrStatesFromPb_ir_449
  spqrStatesFromPb_ir_450 spqrStatesFromPb_ir_455 spqrStatesFromPb_ir_456 spqrStatesFromPb_ir_457
  spqrStatesFromPb_ir_63 spqrStatesFromPb_ir_64 spqrStatesFromPb_ir_65 spqrStatesFromPb_ir_66
  spqrStatesFromPb_ir_67 spqrStatesFromPb_ir_68 spqrStatesFromPb_ir_69 spqrStatesFromPb_ir_70
  spqrStatesFromPb_ir_71 spqrStatesFromPb_ir_72 spqrStatesFromPb_ir_8 spqrStatesFromPb_ir_9
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedEkSentCt1ReceivedOwn EkSentCt1ReceivedResultOwn PolyDecoderFromPbOutOwn StatesOwn
  StatesResultOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedHeaderReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap ProtoPolyDecHeap unpack_polyDecoderOwn NestedVecHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps SpqrStatesFromPbPlacement ekSentCt1RecvFromPbAtom
  OptAuthMaxOk V1StateAuthMaxOk req_le_max_of_phys_avail
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optInlineAuthPhys
  optInlineAuthSlots pack_spqrErr_3u64 spqrErrWitness_msgDecode spqrErrWitness_of_tag_stateDecode
  spqrErrWitness_stateDecode statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_200 pack_tail_1e8 sretBytes090_190 sretBytes090_190_len merge_sret_090_190
  sretBytes060_190 sretBytes060_190_len merge_sret_060_190 pack_polyDecoder_u64Done
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reclaim_ite_buf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  IteBuf VecProps merge_pts_off pack_x28_bytes7_slices
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap unpack_optPolyDecPB repack_optPolyDec_some polyDecOut_err_to_uninit
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  EkSentUcParts IteNestedBuf OptAuthFlatSpec P0 Q0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn
  V2SretWritten W0 addPState_eq_false_of_lt63 alloca1_sub8_eq bfi_lsr8_reassemble_v2
  bfi_zero_trunc8_v2 ekSentCt1RecvFromPbV2Spec ekSentCt1RecvFromPbV2_fnSpecAt
  fmov_roundtrip_trunc64 iteBuf_close_ne iteBuf_open_ne iteBuf_to_uninit ite_emp_eq_zero
  ite_emp_ne_zero leBytes128_simdIns64_hi leBytes32_length leBytes64_word64_exact mkOk429Regs
  ofNat64_beq_zero_false ofNat64_beq_zero_true ofNat64_bne_zero_true pack_err_3u64_md_p
  pack_err_3u64_sd_p polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt ptsToUninit_eq_list
  readSlice_append_left readSlice_append_right reassemble_u64_1_4_2_1_v2 subPState32_eq_false
  subPState64_ne_true_of_ne unpack_ekSentUcOwn_v2 unpack_optDecHeap_some unpack_polyDecFromPb_ok
  unpack_spqrErr_3u64_v2 v2_copy23_take23 v2_dec400_readSlice_done v2_dec400_readSlice_mid
  v2_dec400_readSlice_pts v2_flatten_byteVec24 v2_flatten_optAuth48 v2_leBytes32_getD0_readSlice1
  v2_pack_optDecHeap_some v2_polyDec_merge_400 v2_split_400_to_s770 v2_stage_merge_s250_L
  v2_stage_merge_s360 v2_x28_take7_of_readSlice word64_readSlice_0_leBytes64
  word64_readSlice_append_left word64_readSlice_append_right word64_readSlice_leBytes64_exact
  wpOpsG_append wpOps_frame_opaque wpOps_loadPair64_pair wp_err_443 wp_ok_429 ws_s360_hi_take15
  zext64_zext32_8
)
/-! ## 0. Shared Group 3 Helpers -/

private theorem arm46_split_248 (a0 : BitVec 64) :
    ptsToUninit (a0 + 248#64) 1648 =
      (ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 584#64) 32 ∗
       ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗ ptsToUninit (a0 + 648#64) 16 ∗
       ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗ ptsToUninit (a0 + 696#64) 16 ∗
       ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗ ptsToUninit (a0 + 744#64) 16 ∗
       ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗ ptsToUninit (a0 + 792#64) 16 ∗
       ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16 ∗ ptsToUninit (a0 + 840#64) 8 ∗
       ptsToUninit (a0 + 848#64) 8 ∗ ptsToUninit (a0 + 856#64) 24 ∗ ptsToUninit (a0 + 880#64) 8 ∗
       ptsToUninit (a0 + 888#64) 16 ∗ ptsToUninit (a0 + 904#64) 992) := by
  have h := ptsToUninit_eq_list a0 248
    [328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 992] (by decide)
  v2_unfold_list h; exact h

private theorem arm46_merge_4u64 (base : BitVec 64) (dPtr dLen d8 d16 : BitVec 64) (src32 : List (BitVec 8))
    (hsrc32 : leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = src32) :
    (((ptsTo base .full (leBytes64 dPtr) ∗ ptsTo (base + 8#64) .full (leBytes64 dLen)) ∗
      ptsTo (base + 16#64) .full (leBytes64 d8)) ∗ ptsTo (base + 24#64) .full (leBytes64 d16)) ⊢
      ptsTo base .full src32 := by
  have hm : (ptsTo base .full (leBytes64 dPtr) ∗
      (ptsTo (base + 8#64) .full (leBytes64 dLen) ∗
       (ptsTo (base + 16#64) .full (leBytes64 d8) ∗ ptsTo (base + 24#64) .full (leBytes64 d16)))) =
      ptsTo base .full src32 := by
    rw [merge_pts_off (base := base) (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
      merge_pts_off (base := base) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 16) _ _ (leBytes64_length _) (by simp)]
    have h0 := ptsTo_append (dq := .full) (addr := base) (bs1 := leBytes64 dPtr)
      (bs2 := leBytes64 dLen ++ (leBytes64 d8 ++ leBytes64 d16)) (by simp)
    rw [leBytes64_length] at h0; rw [← h0]; simp only [← List.append_assoc, hsrc32]
  iStart as [[[a b] c] d]; rw [← hm]; iFrame!

private theorem arm46_src32_eq (dSrc32 : List (BitVec 8)) (hd32 : dSrc32.length = 32) :
    leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
  rw [leBytes64_word64_readSlice8 dSrc32 0 (by omega), leBytes64_word64_readSlice8 dSrc32 8 (by omega),
    leBytes64_word64_readSlice8 dSrc32 16 (by omega), leBytes64_word64_readSlice8 dSrc32 24 (by omega),
    readSlice_adj_append dSrc32 0 8 8 (by omega), readSlice_adj_append dSrc32 0 16 8 (by omega),
    readSlice_adj_append dSrc32 0 24 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hd32)]

private theorem arm46_repack_vec24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (bs u24 : List (BitVec 8)) (c : Nat) (b : BitVec 64)
    (h24 : dst.toNat + 24 ≤ 2 ^ 64) (vp : VecProps b bs c)
    (hu : u24 = leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++ leBytes64 (BitVec.ofNat 64 bs.length)) :
    (ptsTo dst .full u24 ∗ IteBuf m b bs c) ⊢ SpqrByteVecOwn m.Block dst .full bs := by
  rw [hu]
  have hsp : ptsTo dst .full (leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full b ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), List.length_append, leBytes64_length, leBytes64_length, sepConj_assoc]; rfl
  rw [hsp]; iStart as [[h1 [h2 h3]] hb]
  iApply (pack_byteVec_hdr m dst bs c b h24 vp.hle vp.hc63 vp.hne vp.hbnd); iFrame!

private theorem arm46_repack_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (oa : Option ProtoAuthenticator)
    (a48 : List (BitVec 8)) (H : SepProp) (h48 : a48.length = 48) (hbnd : dst.toNat + 48 ≤ 2 ^ 64)
    (hspec : OptAuthFlatSpec m oa a48 H) :
    (ptsTo dst .full a48 ∗ H) ⊢ OptProtoAuthenticatorOwn m.Block dst .full oa := by
  cases oa with
  | none =>
    rcases hspec with ⟨hw0, rfl⟩
    have hsp : a48 = leBytes64 vecNoneNicheWord ++ a48.drop 8 := by
      rw [← hw0, leBytes64_word64_readSlice8 a48 0 (by omega)]; exact (List.take_append_drop 8 a48).symm
    dsimp only [OptProtoAuthenticatorOwn, ptsToU64]
    conv_lhs => rw [hsp, ptsTo_append (by simp [h48]), leBytes64_length]
    iStart as [[h0 ht] _]; iExists (a48.drop 8)
    iSplitL []; · iPureIntro; exact ⟨hbnd, by simp [h48]⟩
    iFrame!
  | some a =>
    rcases hspec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
    have hsplit_w (o : Nat) (ho : o + 8 ≤ 48) :
        readSlice a48 o 8 = leBytes64 (word64OfBytesLE (readSlice a48 o 8) 0) :=
      (leBytes64_word64_readSlice8 a48 o (by omega)).symm
    have hsp48 : a48 = (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++ leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ++
        (leBytes64 (BitVec.ofNat 64 cMk) ++ leBytes64 bMk ++ leBytes64 (BitVec.ofNat 64 a.macKey.length)) := by
      rw [← hrc, ← hrb, ← hrl, ← hmc, ← hmb, ← hml,
        ← hsplit_w 0 (by decide), ← hsplit_w 8 (by decide), ← hsplit_w 16 (by decide),
        ← hsplit_w 24 (by decide), ← hsplit_w 32 (by decide), ← hsplit_w 40 (by decide)]
      simp only [← List.append_assoc]
      rw [readSlice_adj_append a48 0 8 8 (by omega), readSlice_adj_append a48 0 16 8 (by omega),
        readSlice_adj_append a48 0 24 8 (by omega), readSlice_adj_append a48 0 32 8 (by omega),
        readSlice_adj_append a48 0 40 8 (by omega)]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h48)]
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    conv_lhs => rw [hsp48, ptsTo_append (by simp), show (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++ leBytes64 (BitVec.ofNat 64 a.rootKey.length)).length = 24 by simp]
    iStart as [[hrkP hmkP] [hrkB hmkB]]
    iDestruct (arm46_repack_vec24 m dst a.rootKey _ cRk bRk (by omega) vrk rfl) with [hrkP hrkB] as hRkO
    iDestruct (arm46_repack_vec24 m (dst + 24#64) a.macKey _ cMk bMk (add_ofNat_bound hbnd (by decide)) vmk rfl) with [hmkP hmkB] as hMkO
    iSplitL []; · iPureIntro; exact hbnd
    iFrame!

/-! ## 1. Arm 4: `EkSentCt1Received` (`B8`, 45 blocks) -/

section Arm4

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

private abbrev Arm4ErrPack (sretPtr x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp) : Prop :=
  (ptsTo (sretPtr + 8#64) .full (leBytes64 x26) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 x22) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x24) ∗ R_wit) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

omit [SepPersistent ctx] in
private theorem arm4_err_181 (x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ R_wit) ⊢
      c.wp 181 [.i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1 hwit]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_181]; wp_jump
  wp_steps; dsimp only [spqrStatesFromPb_ir_375]; wp_jump
  simp only [Nat.reduceAdd]
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb err c.physAvail c.slotsAvail pa sa c.hsret herr hpa hsa)
  iFrame!; iApply (hpackErr); iFrame!

omit [SepPersistent ctx] in
private theorem arm4_err_181_sd (x22 x24 x26 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hx26 : x26.truncate 8 = 0#8) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 181 [.i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  iStart as [hsretU hpb hheap ha0 ha1]
  iApply (arm4_err_181 c x22 x24 x26 .stateDecode emp pa sa herr hpa hsa
    (by iStart as [a [b [d _]]]; iApply (pack_err_3u64_sd_p c.sretPtr x26 x22 x24 c.hsret hx26); iFrame!))
  iFrame!

private theorem arm4_drop_pts_174 (d : PolynomialDecoder) (cap : Nat) (bufPtr x22 x24 x26 : BitVec 64)
    (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ IteNestedBuf m bufPtr d.pts cap ∗ R_wit) ⊢
      c.wp 174 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 cap), .i64 bufPtr,
        .i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hbuf hwit]
  iCombine hsretU hpb ha0 ha1 hwit as hK; v2_hide hK => K, hKeq
  have h179 : (ctx ∗ K ∗ m.Heap pa sa ∗
      (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))) ⊢
      c.wp 179 [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x22, .i64 x24, .i64 bufPtr, .i64 x26] := by
    iStart as [#hctx hK hheap hbuf]
    wp_steps; dsimp only [spqrStatesFromPb_ir_179]
    by_cases hc0 : cap = 0
    · iDestruct (ite_emp_eq_zero hc0) with [hbuf] as _; wp_br_true (ofNat64_beq_zero_true hc0)
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] ha0] ha1] hwit]
      iApply (arm4_err_181 c x22 x24 x26 err R_wit pa sa herr hpa hsa hpackErr); v2_frame!
    · iDestruct (ite_emp_ne_zero hc0) with [hbuf] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      wp_steps; v2_dealloc hctx, c.deps, bufPtr, 24 * cap, pa, sa, hu, hblk, hheap, hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_180]; wp_jump
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] ha0] ha1] hwit]
      iApply (arm4_err_181 c x22 x24 x26 err R_wit pa sa herr hpa hsa hpackErr); v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_174]
  v2_drop_nested_loop c.deps, m, d, cap, bufPtr, hle, hbuf, pa, sa,
    spqrStatesFromPb_ir_175, 176, 177, 178, 179,
    [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x22, .i64 x24, .i64 bufPtr, .i64 x26], K, h179

private theorem arm4_err_310 (capCt1 : Nat) (bufCt1 x22 x24 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hct63 : capCt1 < 2 ^ 63) (hctNe : bufCt1 ≠ 0#64) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1)) ⊢
      c.wp 310 [.i64 (BitVec.ofNat 64 capCt1), .i64 bufCt1, .i64 c.sretPtr, .i64 x22, .i64 x24] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hct]
  iCombine hsretU hpb ha0 ha1 as hK; v2_hide hK => K, hKeq
  wp_steps; dsimp only [spqrStatesFromPb_ir_310]
  by_cases hc : capCt1 = 0
  · iDestruct (ite_emp_eq_zero hc) with [hct] as _; wp_br_true (ofNat64_beq_zero_true hc)
    wp_steps; dsimp only [spqrStatesFromPb_ir_361]; wp_jump
    rw [hKeq]; iDestruct hK as [[[hsretU hpb] ha0] ha1]
    iApply (arm4_err_181_sd c x22 x24 0#64 pa sa herr hpa hsa rfl); v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hct] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false hct63 hc)
    wp_steps; v2_dealloc hctx, c.deps, bufCt1, capCt1, pa, sa, hu, hblk, hheap, hctNe
    wp_steps; dsimp only [spqrStatesFromPb_ir_311]; wp_jump
    rw [hKeq]; iDestruct hK as [[[hsretU hpb] ha0] ha1]
    iApply (arm4_err_181_sd c x22 x24 0#64 pa sa herr hpa hsa rfl); v2_frame!

private theorem arm4_err_304 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      c.wp 304 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufDk,
        .i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufMk, .i64 up.bufCt1, .i64 c.sretPtr, .i64 x22] := by
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 [hrk [hmk [hdk hct]]]]
  iCombine hsretU hpb ha0 ha1 as hK; v2_hide hK => K, hKeq
  have h308 : ∀ (x22' x24' : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 308 [.i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1,
        .i64 up.bufDk, .i64 c.sretPtr, .i64 x22', .i64 x24'] := by
    intro x22' x24'; iStart as [#hctx hK hheap [hdk hct]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_308]
    v2_opt_dealloc hctx, c.deps, up.bufDk, up.capDk, pa, sa, hdk, hheap, up.dk63, up.dk_ne, spqrStatesFromPb_ir_309 =>
      (rw [hKeq]; iDestruct hK as [[[hsretU hpb] ha0] ha1]
       iApply (arm4_err_310 c up.capCt1 up.bufCt1 _ _ pa sa herr hpa hsa up.ct63 up.ct_ne); v2_frame!)
  have h306 : ∀ (x22' : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 306 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufDk,
        .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x22'] := by
    intro x22'; iStart as [#hctx hK hheap [hmk [hdk hct]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_306]
    v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_307 =>
      (iApply (h308 _ _); iFrame [hK]; v2_frame!)
  wp_steps; dsimp only [spqrStatesFromPb_ir_304]
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_305 =>
    (iApply (h306 _); iFrame [hK]; v2_frame!)

private theorem arm4_err_358 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 x24 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 32 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ U0 c.a0 128 16 ∗ W0 c.a0 144 up.bufDk ∗
      U0 c.a0 152 64 ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 358 [.i64 c.sretPtr, .i64 x22, .i64 x24] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224 ha1 [hdk hct]]
  have h360 : (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 32 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ U0 c.a0 128 2184 ∗ ptsToUninit c.a1 8 ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 360 [.i64 c.sretPtr, .i64 x22, .i64 x24] := by
    v2_unfold; iStart as [#hctx hsretU hpb hheap hg0 h80 hg88 h120 hg128 ha1 hct]
    wp_steps; dsimp only [spqrStatesFromPb_ir_360]
    v2_forget64 h80, (c.a0 + 80#64) => h80u; v2_forget64 h120, (c.a0 + 120#64) => h120u
    v2_merge_u [hg0 h80u hg88 h120u hg128], c.a0, [80, 8, 32, 8, 2184] => ha0
    by_cases hc : up.capCt1 = 0
    · iDestruct (ite_emp_eq_zero hc) with [hct] as _; rw [hc]; wp_br_f
      wp_steps; dsimp only [spqrStatesFromPb_ir_361]; wp_jump
      iApply (arm4_err_181_sd c x22 _ 0#64 pa sa herr hpa hsa rfl); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hct] as [hu hblk]
      wp_br_true (ofNat64_bne_zero_true up.ct63 hc)
      wp_steps; v2_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hu, hblk, hheap, up.ct_ne
      wp_steps; dsimp only [spqrStatesFromPb_ir_311]; wp_jump
      iApply (arm4_err_181_sd c x22 _ 0#64 pa sa herr hpa hsa rfl); v2_frame!
  iCombine hsretU hpb hg0 h80 hg88 h120 ha1 hct as hK; v2_hide hK => K, hKeq
  wp_steps; dsimp only [spqrStatesFromPb_ir_358]
  v2_forget64 h216, (c.a0 + 216#64) => h216u
  v2_opt_dealloc hctx, c.deps, up.bufDk, up.capDk, pa, sa, hdk, hheap, up.dk63, up.dk_ne, spqrStatesFromPb_ir_359 =>
    (v2_forget64 h144, (c.a0 + 144#64) => h144u
     v2_merge_uo [hg128 h144u hg152 h216u hg224], c.a0, 128, [16, 8, 64, 8, 2088] => hg128_all
     rw [hKeq]; iDestruct hK as [[[[[[[hsretU hpb] hg0] h80] hg88] h120] ha1] hct]
     iApply (h360); v2_frame!)

private theorem arm4_err_354 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 w72 w128 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 72 ∗ W0 c.a0 72 w72 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗
      W0 c.a0 128 w128 ∗ U0 c.a0 136 8 ∗ W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗
      U0 c.a0 176 40 ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      up.dropHeaps) ⊢
      c.wp 354 [.i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufRk, .i64 c.sretPtr, .i64 x22] := by
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hg0a h72 h80 hg88 h96 hg104 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 ha1 [hrk [hmk [hdk hct]]]]
  v2_forget64 h72, (c.a0 + 72#64) => u72; v2_forget64 h128, (c.a0 + 128#64) => u128
  v2_merge_u [hg0a u72], c.a0, [72, 8] => hg0
  v2_merge_uo [u128 hg136], c.a0, 128, [8, 8] => hg128
  iCombine hsretU hpb hg0 h80 h120 hg128 h144 h216 hg224 ha1 hdk hct as hK; v2_hide hK => K, hKeq
  have h356 : (ctx ∗ K ∗ m.Heap pa sa ∗ U0 c.a0 88 32 ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗
      U0 c.a0 176 40 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk)) ⊢
      c.wp 356 [.i64 (BitVec.ofNat 64 up.capMk), .i64 c.sretPtr, .i64 x22] := by
    v2_unfold; iStart as [#hctx hK hheap hg88 hg152 h168 hg176 hmk]
    wp_steps; dsimp only [spqrStatesFromPb_ir_356]
    v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_357 =>
      (v2_forget64 h168, (c.a0 + 168#64) => h168u
       v2_merge_uo [hg152 h168u hg176], c.a0, 152, [16, 8, 40] => hg152_all
       rw [hKeq]; iDestruct hK as [[[[[[[[[[[hsretU hpb] hg0] h80] h120] hg128] h144] h216] hg224] ha1] hdk] hct]
       iApply (arm4_err_358 c uc up x22 _ pa sa herr hpa hsa); v2_frame!)
  wp_steps; dsimp only [spqrStatesFromPb_ir_354]
  v2_forget64 h96, (c.a0 + 96#64) => h96u
  v2_merge_uo [hg88 h96u hg104], c.a0, 88, [8, 8, 16] => hg88_all
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_355 =>
    (iApply (h356); iFrame [hK]; v2_frame!)

omit [SepPersistent ctx] in
private theorem arm4_pack_ok_v2 (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
    (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8))
    (w918 : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28) (hmid : mid376.length = 376)
    (htag : rb.x20 = 6#64)
    (hork_c : rb.x18 = BitVec.ofNat 64 up.capRk) (hork_b : rb.x9 = up.bufRk) (hork_l : rb.x12 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (homk_c : rb.x30 = BitVec.ofNat 64 up.capMk) (homk_b : rb.x16 = up.bufMk) (homk_l : rb.x7 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hdk_c : rb.x13 = BitVec.ofNat 64 up.capDk) (hdk_b : rb.x15 = up.bufDk) (hdk_l : rb.x1 = BitVec.ofNat 64 uc.dk.length)
    (hct_c : rb.x0 = BitVec.ofNat 64 up.capCt1) (hct_b : rb.x3 = up.bufCt1)
    (hct_l : [rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7 = leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hv3 : leBytes128 rb.simd.v3 = leBytes64 uc.epoch ++ leBytes64 (BitVec.ofNat 64 cap0))
    (hmid_eq : (([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4 ++ sretBytes090_190 bbc s250 s360) ++
      (leBytes64 rb.x5 ++ leBytes64 rb.x11 ++ leBytes64 wf0 ++ leBytes64 rb.x24 ++ leBytes64 w918 ++ leBytes64 rb.x10 ++
        leBytes64 wc0 ++ leBytes64 rb.x26 ++ leBytes64 rb.x22 ++ leBytes64 rb.x2 ++ leBytes64 rb.x27 ++ leBytes64 rb.x14) = mid376)
    (hptsN : wd8 = BitVec.ofNat 64 dec.ptsNeeded)
    (hdone : rb.x17.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (V2SretWritten c.sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full (.ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec })) := by
  have hsret := c.hsret
  have hr15 : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
  have h90_len := sretBytes090_190_len bbc s250 s360 hs250 hs360
  set p78 := ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4 ++ sretBytes090_190 bbc s250 s360
  set p190 := leBytes64 rb.x5 ++ leBytes64 rb.x11 ++ leBytes64 wf0 ++ leBytes64 rb.x24 ++ leBytes64 w918 ++ leBytes64 rb.x10 ++
    leBytes64 wc0 ++ leBytes64 rb.x26 ++ leBytes64 rb.x22 ++ leBytes64 rb.x2 ++ leBytes64 rb.x27 ++ leBytes64 rb.x14
  have hm78 : (ptsTo (c.sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (c.sretPtr + 0x88#64) .full rb.x4 ∗ ptsTo (c.sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (c.sretPtr + 0xa8#64) .full (s250.drop 0x20)) = ptsTo (c.sretPtr + 0x78#64) .full p78 := by
    rw [merge_sret_090_190 c.sretPtr bbc s250 s360 hs250 hs360]
    have m1 := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x88) (n1 := 16) (n2 := 8)
      ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) (leBytes64 rb.x4) (by simp [hr15]) (leBytes64_length _)
    have m2 := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x90) (n1 := 24) (n2 := 256)
      (([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4) (sretBytes090_190 bbc s250 s360) (by simp [hr15]) h90_len
    change (ptsTo (c.sretPtr + 0x78#64) .full _ ∗ ptsTo (c.sretPtr + 0x88#64) .full (leBytes64 rb.x4) ∗ _) = _
    rw [← sepConj_assoc, m1, m2]
  have hm190 : (ptsToU64 (c.sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (c.sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (c.sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (c.sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (c.sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (c.sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (c.sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (c.sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (c.sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (c.sretPtr + 0x1d8#64) .full rb.x2 ∗
      ptsToU64 (c.sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (c.sretPtr + 0x1e8#64) .full rb.x14) =
      ptsTo (c.sretPtr + 0x190#64) .full p190 := by
    dsimp only [p190]; simp only [List.append_assoc]; iterate 11 rw [ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  have hm_mid : (ptsTo (c.sretPtr + 0x78#64) .full p78 ∗ ptsTo (c.sretPtr + 0x190#64) .full p190) =
      ptsTo ((c.sretPtr + 0x70#64) + 8#64) .full mid376 := by
    have m := merge_pts_off (base := c.sretPtr) (o1 := 0x78) (o2 := 0x190) (n1 := 280) (n2 := 96) p78 p190
      (by simp [p78, hr15, h90_len]) (by simp [p190])
    change (ptsTo (c.sretPtr + BitVec.ofNat 64 0x78) .full p78 ∗ ptsTo (c.sretPtr + BitVec.ofNat 64 0x190) .full p190) = _
    rw [m, hmid_eq, BitVec.add_assoc]; rfl
  have hv3_pts : ptsTo (c.sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) =
      (ptsToU64 (c.sretPtr + 0x68#64) .full uc.epoch ∗ ptsToU64 (c.sretPtr + 0x70#64) .full (BitVec.ofNat 64 cap0)) := by
    rw [hv3, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have h_rk := pack_byteVec_hdr m (c.sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have h_mk := pack_byteVec_hdr m (c.sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have h_dk := pack_byteVec_hdr m (c.sretPtr + 0x38#64) uc.dk up.capDk up.bufDk (add_ofNat_bound hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
  have h_ct := pack_byteVec_hdr m (c.sretPtr + 0x50#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  have h_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x70#64) dec cap0 mid376 (BitVec.ofNat 64 cap0) wd8 rb.x17 (add_ofNat_bound hsret (by decide)) hmid rfl hptsN hdone
  have h_tail := pack_tail_200 c.sretPtr rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm78 hm190 hm_mid hv3_pts h_rk h_mk h_dk h_ct h_dec h_tail
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, ChunkedEkSentCt1ReceivedOwn,
    UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, EkSentUcParts.liveHeaps]
  simp only [htag, hork_c, hork_b, hork_l, homk_c, homk_b, homk_l, hdk_c, hdk_b, hdk_l, hct_c, hct_b, hct_l,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8
    [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [[hrk [hmk [hdk hct]]] hcore]]
  iDestruct (h_tail) with [hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  rw [hv3_pts]; iDestruct hw68 as [hepoch hcap0]
  iCombine hw78 hw88 hw90 hwa8 as hp78_raw; simp only [sepConj_assoc]; rw [hm78]
  iCombine hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 hw1c0 hw1c8 hw1d0 hw1d8 hw1e0 hw1e8 as hp190_raw; simp only [sepConj_assoc]; rw [hm190]
  iCombine hp78_raw hp190_raw as hmid_raw; rw [hm_mid]
  iDestruct (h_rk) with [hw8 hw10 hw18 hrk] as hRkO; iDestruct (h_mk) with [hw20 hw28 hw30 hmk] as hMkO
  iDestruct (h_dk) with [hw38 hw40 hw48 hdk] as hDkO; iDestruct (h_ct) with [hw50 hw58 hw60 hct] as hCtO
  iDestruct (h_dec) with [hcap0 hmid_raw hw1f0 hw1f8 hcore] as hDecO
  iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
  iSplitL [hw0]; · iExact hw0
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iFrame!

private theorem arm4_ok_109 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (u250 u360lo u360m u360hi s100 bs400 : List (BitVec 8))
    (v3 v4 : BitVec 128) (x28 x2 x27 x20 x12 x30 x4 x5 x11 x24 x10 x14 x21 x26 x22 x17 : BitVec 64)
    (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hu250 : u250.length = 32) (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8)
    (hu360hi : u360hi.length = 16) (hs100 : s100.length = 328)
    (hbs400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = bs400)
    (htag : x20 = 6#64) (hork_l : x12 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (homk_c : x30 = BitVec.ofNat 64 up.capMk)
    (hct_l : [(leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8] ++ (leBytes64 x28).take 7 = leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hv3 : leBytes128 v3 = leBytes64 uc.epoch ++ leBytes64 (BitVec.ofNat 64 cap0))
    (hx21 : x21.truncate 8 = (readSlice bs400 8 1).headD 0#8)
    (hx4 : x4 = word64OfBytesLE (readSlice bs400 24 8) 0) (hx5 : x5 = word64OfBytesLE (readSlice bs400 288 8) 0)
    (hx11 : x11 = word64OfBytesLE (readSlice bs400 296 8) 0) (hx24 : x24 = word64OfBytesLE (readSlice bs400 312 8) 0)
    (hx10 : x10 = word64OfBytesLE (readSlice bs400 328 8) 0) (hx26 : x26 = word64OfBytesLE (readSlice bs400 344 8) 0)
    (hx22 : x22 = word64OfBytesLE (readSlice bs400 352 8) 0) (hx2 : x2 = word64OfBytesLE (readSlice bs400 360 8) 0)
    (hx27 : x27 = word64OfBytesLE (readSlice bs400 368 8) 0) (hx14 : x14 = word64OfBytesLE (readSlice bs400 376 8) 0)
    (hx17 : x17 = word64OfBytesLE (readSlice bs400 392 8) 0)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 40 ∗ Q0 c.a0 40 (BitVec.zeroExtend 128 uc.epoch) ∗ U0 c.a0 56 8 ∗
      W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))) ∗
      W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗ W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 (BitVec.ofNat 64 uc.dk.length) ∗ U0 c.a0 136 8 ∗
      W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 4 ∗
      P0 c.a0 180 (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))) ∗
      W0 c.a0 184 (word64OfBytesLE (readSlice bs400 336 8) 0) ∗ U0 c.a0 192 16 ∗
      W0 c.a0 208 (word64OfBytesLE (readSlice bs400 384 8) 0) ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗
      U0 c.a0 224 8 ∗ W0 c.a0 232 (word64OfBytesLE (readSlice bs400 304 8) 0) ∗
      W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗ P0 c.a0 248 s100 ∗ U0 c.a0 576 8 ∗ P0 c.a0 584 u250 ∗
      Q0 c.a0 616 (word128OfBytesLE (readSlice bs400 56 16) 0) ∗ Q0 c.a0 632 (word128OfBytesLE (readSlice bs400 72 16) 0) ∗
      U0 c.a0 648 16 ∗ Q0 c.a0 664 (word128OfBytesLE (readSlice bs400 104 16) 0) ∗
      Q0 c.a0 680 (word128OfBytesLE (readSlice bs400 120 16) 0) ∗ Q0 c.a0 696 (word128OfBytesLE (readSlice bs400 136 16) 0) ∗
      Q0 c.a0 712 (word128OfBytesLE (readSlice bs400 152 16) 0) ∗ Q0 c.a0 728 (word128OfBytesLE (readSlice bs400 168 16) 0) ∗
      Q0 c.a0 744 (word128OfBytesLE (readSlice bs400 184 16) 0) ∗ Q0 c.a0 760 (word128OfBytesLE (readSlice bs400 200 16) 0) ∗
      Q0 c.a0 776 (word128OfBytesLE (readSlice bs400 216 16) 0) ∗ Q0 c.a0 792 (word128OfBytesLE (readSlice bs400 232 16) 0) ∗
      Q0 c.a0 808 (word128OfBytesLE (readSlice bs400 248 16) 0) ∗ U0 c.a0 824 16 ∗
      W0 c.a0 840 (word64OfBytesLE (readSlice bs400 280 8) 0) ∗ U0 c.a0 848 8 ∗
      P0 c.a0 856 (writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 33 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice bs400 48 8) 0))) ∗
      P0 c.a0 880 u360m ∗
      P0 c.a0 888 (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 9 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 16 8) 0))) ∗
      U0 c.a0 904 992 ∗ P0 c.a0 1896 bs400 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0))) ⊢
      c.wp 109 [.v128 (word128OfBytesLE (readSlice bs400 88 16) 0), .v128 (word128OfBytesLE (readSlice bs400 264 16) 0),
        .i64 c.sretPtr, .i64 up.bufRk, .i64 x28, .i64 x2, .i64 x27, .i64 x20, .v128 v3, .i64 x12, .i64 x30,
        .i64 x4, .i64 x5, .i64 x11, .i64 x24, .i64 x10, .i64 x14, .i64 x21, .i64 x26, .i64 x22, .i64 x17, .v128 v4] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[hctx [hsretU [hpb hheap]]] hucH hcore hg0 h40 hg56 h64 h72 h80 hg88 h96 hg104 h120 h128 hg136 h144 hg152 h168 hg176a h180u h184u hg192 h208u h216 hg224a h232u h240 hs100P hg576 hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u hg848 h856 hu360mP h888 hg904 hdec400 hg2296 ha1]
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  iCombine hctx hsretU hpb hheap hucH hcore hg0 hg56 hg88 hg104 hg136 hg152 hg176a hg192 hg224a hg576 hu250P hs100P hg848 hu360mP hg904 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_109
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K109 %hK109
  v2_auto_steps
  rw [hK109]; clear hK109; iIntros hKeep
  v2_term spqrStatesFromPb_ir_109; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hucH] hcore] hg0] hg56] hg88] hg104] hg136] hg152] hg176a] hg192] hg224a] hg576] hu250P] hs100P] hg848] hu360mP] hg904] hg2296]
  v2_forget128 h40, (allocaBase 0 + 40#64) => h40u; v2_forget64 h64, (allocaBase 0 + 64#64) => h64u
  v2_forget64 h72, (allocaBase 0 + 72#64) => h72u; v2_forget64 h80, (allocaBase 0 + 80#64) => h80u
  v2_forget64 h96, (allocaBase 0 + 96#64) => h96u; v2_forget64 h120, (allocaBase 0 + 120#64) => h120u
  v2_forget64 h128, (allocaBase 0 + 128#64) => h128u; v2_forget64 h144, (allocaBase 0 + 144#64) => h144u
  v2_forget64 h168, (allocaBase 0 + 168#64) => h168u; v2_forget64 h216, (allocaBase 0 + 216#64) => h216u
  v2_forget64 h240, (allocaBase 0 + 240#64) => h240u
  v2_merge_u [hg0 h40u hg56 h64u h72u h80u hg88 h96u hg104 h120u h128u hg136 h144u hg152 h168u hg176a], allocaBase 0, [40, 16, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 8, 16, 8, 4] => h0_180
  v2_split_u h0_180, allocaBase 0, [140, 4, 16, 8, 12] => [hg0_140 [hb94u [hg144 [hwa8u hg168]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94P⟩; iMaterialize hwa8u as ⟨%wa8_bs, %hwa8_len, hwa8P⟩
  v2_merge_uo [h216u hg224a], allocaBase 0, 216, [8, 8] => hg216
  iMod (v2_split_400_to_s770 (allocaBase 0) bs400 hbs400) with [hdec400 hg2296] as [hs770P hg1936_all]
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  iCombine hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u as hs250_raw
  iDestruct (v2_stage_merge_s250_L (allocaBase 0) u250 bs400 56 hu250 (by omega)) with [hs250_raw] as hs250P
  have hloP := v2_copy23_take23 u360lo bs400 33 hu360lo (by omega)
  have hhiP : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 9 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 16 8) 0))).length = 16 ∧
      (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 9 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 16 8) 0))).take 15 = readSlice bs400 9 15 := by
    rw [leBytes64_word64_readSlice8 bs400 9 (by omega), leBytes64_word64_readSlice8 bs400 16 (by omega)]
    exact ws_s360_hi_take15 u360hi bs400 9 hu360hi (by omega)
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 33 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice bs400 48 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 9 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 16 8) 0))
  iDestruct (v2_stage_merge_s360 (allocaBase 0) b856 u360m b888 hloP.1 hu360m hhiP.1) with [h856 hu360mP h888] as hs360P
  set s250 := u250 ++ readSlice bs400 56 232; set s360 := b856 ++ u360m ++ b888
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (by omega : 56 + 232 ≤ bs400.length)]
  have hs360_len : s360.length = 48 := by simp [s360, hloP.1, hu360m, hhiP.1]
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs := (leBytes64_word64_exact wa8_bs hwa8_len).symm
  rw [← hwa8_eq]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 336 8) 0) (word64OfBytesLE (readSlice bs400 384 8) 0)
    (word64OfBytesLE (readSlice bs400 304 8) 0) s100 s250 s360 (bs400.take 40) (word64OfBytesLE (readSlice bs400 320 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) pb physAvail slotsAvail pa sa
    hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · rw [hres]
    apply arm4_pack_ok_v2 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ _ b94 (word64OfBytesLE wa8_bs 0) _ _ _ _ s100 s250 s360 (bs400.take 40) _
      uc up dec cap0 mid376 hs100 hs250_len hs360_len (by simp [hbs400]) hmid htag rfl rfl hork_l homk_c rfl rfl rfl rfl rfl rfl rfl
    · dsimp only [mkOk429Regs]; rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64]; exact hct_l
    · exact hv3
    · dsimp only [mkOk429Regs, sretBytes090_190, s250, s360]
      rw [hx21, hx4, hx5, hx11, hx24, hx10, hx26, hx22, hx2, hx27, hx14]
      have hr23 : (b856 ++ u360m ++ b888).take 23 = readSlice mid376 25 23 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega), hloP.2, hrm 25 23 (by decide)]
      have hr15 : readSlice (b856 ++ u360m ++ b888) 32 15 = readSlice mid376 1 15 := by
        unfold readSlice; rw [List.drop_append, List.drop_of_length_le (by simp [hloP.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [hloP.1, hu360m], Nat.sub_self, List.drop_zero, List.nil_append, hhiP.2, hrm 1 15 (by decide)]; rfl
      have hd250 : (u250 ++ readSlice bs400 56 232).drop 32 = readSlice mid376 48 232 := by
        rw [List.drop_append, List.drop_of_length_le (by omega), hu250, Nat.sub_self, List.drop_zero, List.nil_append, hrm 48 232 (by decide)]
      have h0_1 : [(readSlice bs400 8 1).headD 0#8] = readSlice mid376 0 1 := by
        rw [hrm 0 1 (by decide)]; cases mid376 with | nil => simp at hmid | cons b _ => rfl
      have h24_1 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))).getD 0 0#8] = readSlice mid376 24 1 := by
        rw [v2_leBytes32_getD0_readSlice1 bs400 32 (by omega), hrm 24 1 (by decide)]
      have hw8 : ∀ o, o + 8 ≤ 376 → leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [hr23, hr15, hd250, h0_1, h24_1, hw8 16 (by decide), hw8 280 (by decide), hw8 288 (by decide),
        hw8 296 (by decide), hw8 304 (by decide), hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide),
        hw8 336 (by decide), hw8 344 (by decide), hw8 352 (by decide), hw8 360 (by decide), hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 296 8 72, cat 288 8 80, cat 280 8 88, cat 48 232 96,
        cat 25 23 328, cat 24 1 351, cat 16 8 352, cat 1 15 360, cat 0 1 375]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    · rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64]
    · dsimp only [mkOk429Regs]; rw [hx17, hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone

private theorem arm4_ok_108 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (wCt4 : BitVec 32) (wCt2 : BitVec 16) (wCt1 : BitVec 8) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hct_reasm : [((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)] ++
      (leBytes64 (BitVec.zeroExtend 64 wCt4 ||| (BitVec.zeroExtend 64 (wCt2.zeroExtend 32 ||| (wCt1.zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 40 ∗ Q0 c.a0 40 (BitVec.zeroExtend 128 uc.epoch) ∗ U0 c.a0 56 8 ∗
      W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))) ∗
      W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗ W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 (BitVec.ofNat 64 uc.dk.length) ∗ U0 c.a0 136 8 ∗
      W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗ U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 108 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 wCt2)),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 wCt1)), .i64 (BitVec.ofNat 64 up.capMk),
        .i64 (BitVec.zeroExtend 64 wCt4), .i64 (BitVec.ofNat 64 cap0), .i64 up.bufRk, .i64 c.sretPtr] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[hctx [hsretU [hpb hheap]]] hucH hcore hg0 h40 hg56 h64 h72 h80 hg88 h96 hg104 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248 hdec400 hg2296 ha1]
  v2_split_uo hg176, allocaBase 0, 176, [4, 4, 8, 16, 8] => [hg176a [h180u [h184u [hg192 h208u]]]]
  v2_split_uo hg224, allocaBase 0, 224, [8, 8] => [hg224a h232u]
  rw [arm46_split_248 (allocaBase 0)]
  iDestruct hg248 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩; iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360mP⟩; iMaterialize hu250u as ⟨%u250, %hu250, hu250P⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100P⟩
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  iCombine hctx hsretU hpb hheap hucH hcore hg0 hg56 hg88 hg104 hg136 hg152 hg176a hg192 hg224a hg576 hu250P hs100P hg848 hu360mP hg904 hg2296 h64 h72 h80 h96 h120 h128 h144 h168 h216 h648u h824u as hKeep
  v2_block spqrStatesFromPb_ir_108
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K108 %hK108
  v2_auto_steps
  rw [hK108]; clear hK108; iIntros hKeep
  v2_term spqrStatesFromPb_ir_108; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hucH] hcore] hg0] hg56] hg88] hg104] hg136] hg152] hg176a] hg192] hg224a] hg576] hu250P] hs100P] hg848] hu360mP] hg904] hg2296] h64] h72] h80] h96] h120] h128] h144] h168] h216] h648u] h824u]
  have ht32 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  try dsimp only [Option.getD]
  try simp only [show BitVec.zeroExtend 64 6#32 = 6#64 from rfl, ht32]
  iApply (arm4_ok_109 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ uc up dec cap0 mid376 wDone
    u250 u360lo u360m u360hi s100 bs400 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pa sa
    hres hmid hwDone hu250 hu360lo hu360m hu360hi hs100 hbs400_def rfl rfl rfl hct_reasm
    (leBytes128_simdIns64_hi uc.epoch (BitVec.ofNat 64 cap0))
    (by rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
  v2_frame!

private theorem arm4_b107_dec (v : V1State.Chunked.EkSentCt1Received) (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (d : PolynomialDecoder) (capD : Nat) (src32 : List (BitVec 8))
    (dPtr dLen d8 d16 : BitVec 64) (v8' : BitVec 128) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ekSentCt1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hdec : v.receivingCt2 = some d) (hpts50 : d.ptsNeeded = 0x50#32)
    (h32 : src32.length = 32) (hsrc32 : leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = src32)
    (hv8' : v8'.truncate 64 = d8)
    (hpn_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ pa1)
    (hsn_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ sa1)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - c.deps.decPhysNeed (pbToProtoPolyDecoder d))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - c.deps.decSlotsNeed (pbToProtoPolyDecoder d)) :
    (c.base pa1 sa1 ∗ up.liveHeaps ∗ OptDecHeap m.Block (some d) (BitVec.ofNat 64 capD) src32 ∗
      ptsToUninit c.a0 1896 ∗
      W0 c.a0 1896 (BitVec.ofNat 64 up.capRk) ∗ W0 c.a0 1904 up.bufRk ∗ W0 c.a0 1912 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
      W0 c.a0 1920 (BitVec.ofNat 64 up.capMk) ∗ W0 c.a0 1928 up.bufMk ∗ W0 c.a0 1936 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 1944 (BitVec.ofNat 64 up.capDk) ∗ W0 c.a0 1952 up.bufDk ∗ W0 c.a0 1960 (BitVec.ofNat 64 uc.dk.length) ∗
      W0 c.a0 1968 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1976 up.bufCt1 ∗ W0 c.a0 1984 (BitVec.ofNat 64 uc.ct1.length) ∗
      W0 c.a0 1992 uc.epoch ∗ U0 c.a0 2000 312 ∗ ptsTo c.a1 .full (leBytes64 dPtr)) ⊢
      c.wp 107 [.i64 up.bufMk, .i64 (BitVec.ofNat 64 capD), .i64 up.bufDk,
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufCt1,
        .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 dLen, .i64 (BitVec.ofNat 64 up.capRk),
        .v128 v8', .i64 d16, .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufRk, .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hucLive hdecOptP hg0_1896 h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 hg2000 ha1]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  v2_split_u hg0_1896, c.a0, [40, 16, 8, 8, 16, 8, 8, 16, 16, 8, 8, 16, 8, 40, 8, 16, 8, 656, 8, 8, 8, 8, 8, 952] =>
    [hg0 [h40u [hg56 [h64u [h72_16 [hg88 [h96u [hg104 [h120_16 [hg136 [h144u [hg152 [h168u [hg176 [h216u [hg224 [h240u [hg248 [h904u [h912u [h920u [h928u [h936u hg944]]]]]]]]]]]]]]]]]]]]]]]
  wp_block; rw [(List.take_append_drop 53 spqrStatesFromPb_ir_107.ops).symm]; iApply (wpOpsG_append _ _)
  iCombine hsretU hpbAll hheap hucLive hdecOptP hg0 hg56 hg88 hg104 hg136 hg152 hg176 hg224 hg248 hg944 hg2000 h1896 h1904 h1912 h1920 h1928 h1944 h1952 h1968 h1976 as hK107
  iApply (wpOps_frame_opaque); iFrame [hK107]; iIntros %K107 %hK107
  conv => arg -1; pattern (spqrStatesFromPb_ir_107.ops.take 53); dsimp only [spqrStatesFromPb_ir_107, List.take]
  v2_auto_steps
  rw [hK107]; clear hK107; iIntros hK107
  iDestruct hK107 as [[[[[[[[[[[[[[[[[[[[[[[[hsretU hpbAll] hheap] hucLive] hdecOptP] hg0] hg56] hg88] hg104] hg136] hg152] hg176] hg224] hg248] hg944] hg2000] h1896] h1904] h1912] h1920] h1928] h1944] h1952] h1968] h1976]
  try simp only [Nat.reduceAdd]
  v2_forget64 h1896, (c.a0 + 1896#64) => u0; v2_forget64 h1904, (c.a0 + 1904#64) => u1
  v2_forget64 h1912, (c.a0 + 1912#64) => u2; v2_forget64 h1920, (c.a0 + 1920#64) => u3
  v2_forget64 h1928, (c.a0 + 1928#64) => u4; v2_forget64 h1936, (c.a0 + 1936#64) => u5
  v2_forget64 h1944, (c.a0 + 1944#64) => u6; v2_forget64 h1952, (c.a0 + 1952#64) => u7
  v2_forget64 h1960, (c.a0 + 1960#64) => u8; v2_forget64 h1968, (c.a0 + 1968#64) => u9
  v2_forget64 h1976, (c.a0 + 1976#64) => u10; v2_forget64 h1984, (c.a0 + 1984#64) => u11
  v2_forget64 h1992, (c.a0 + 1992#64) => u12; v2_forget64 ha1, c.a1 => ha1u
  v2_merge_uo [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hg2000], c.a0, 1896, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 312] => h1896_416
  v2_split_uo h1896_416, c.a0, 1896, [400, 16] => [h1896_400 hg2296]
  rw [hv8']
  iCombine h912u h920u h928u h936u as h912_raw
  have h912_m := arm46_merge_4u64 (c.a0 + 912#64) dPtr dLen d8 d16 src32 hsrc32
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h912_m
  iDestruct (h912_m) with [h912_raw] as h912P
  have hrepDec := repack_optPolyDec_some m.Block (c.a0 + 904#64) d (BitVec.ofNat 64 capD) src32 (add_ofNat_bound hab0 (by decide)) h32
  dsimp only [ptsToU64] at hrepDec; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrepDec
  iDestruct (hrepDec) with [h904u h912P hdecOptP] as hdec904
  conv => arg -1; pattern (spqrStatesFromPb_ir_107.ops.drop 53); dsimp only [spqrStatesFromPb_ir_107, List.drop]
  obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
  iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 904#64) (pbToProtoPolyDecoder d) decRes pa1 sa1) with [#hctx] as #hcallDec
  wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896_400 hdec904 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hdecRes, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpn_dec, hsn_dec⟩
    iFrame!
  iIntros ⟨%pa2, %sa2, %hpa2, hdecOut, h904_40, hheap⟩
  have hpa2_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 := by omega
  have hsa2_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 := by omega
  cases decRes with
  | error errP =>
    dsimp only [PolyDecoderFromPbOutOwn]; iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_107; wp_br_t
    iMod (up.reclaimHeaps) with [hucLive] as hucDrop
    v2_forget128 h40u, (c.a0 + 40#64) => u40; v2_forget64 h64u, (c.a0 + 64#64) => u64; v2_forget64 h240u, (c.a0 + 240#64) => u240
    have herr_un := polyDecOut_err_to_uninit (c.a0 + 1896#64) errP
    dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] at herr_un ⊢
    iCombine herrB herrRest as herrBR; iCombine hneg1 herrBR as herrAll
    iMod (herr_un) with [herrAll] as u1896_400
    v2_merge_u [hg0 u40 hg56 u64], c.a0, [40, 16, 8, 8] => hg0_72
    v2_merge_uo [hg224 u240 hg248 h904_40 hg944 u1896_400 hg2296], c.a0, 224, [16, 8, 656, 40, 952, 400, 16] => hg224_all
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
        hdec, hpts50, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc, huc_res, decoderFromPbStateDecode, spqrPolyApi, hdecRes,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm4_err_354 c uc up _ (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8)))
      (BitVec.ofNat 64 uc.dk.length) pa2 sa2 herr_pb hpa2_ok hsa2_ok); v2_frame!
  | ok dec =>
    iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
    rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_107; wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
    simp only [Nat.reduceAdd]
    have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
    dsimp only [ptsToU64] at hm; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
    iCombine hptsP hdoneP as hdec_t1; iCombine hmidP hdec_t1 as hdec_t2; iCombine hcap0P hdec_t2 as hdec400_raw
    iDestruct (hm) with [hdec400_raw] as hdec400
    v2_merge_uo [hg248 h904_40 hg944], c.a0, 248, [656, 40, 952] => hg248_all
    have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
        hdec, hpts50, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc, huc_res, decoderFromPbStateDecode, spqrPolyApi, hdecRes,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    rw [show (readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 by unfold readSlice leBytes64; rfl]
    iApply (arm4_ok_108 c uc up dec cap0 mid376 wDone _ _ _ pa2 sa2 hres_pb hmid_len hwDone (reassemble_u64_1_4_2_1_v2 _) hpa2_ok hsa2_ok)
    v2_frame!

private theorem arm4_b105_uc (v : V1State.Chunked.EkSentCt1Received) (u : V1State.Unchunked.EkSentCt1Received)
    (uc104 : List (BitVec 8)) (dCap dPtr dLen d8 d16 : BitVec 64) (ucHeap decHeap : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hpb : c.pb.innerState = some (.ekSentCt1Received v)) (huc : v.uc = some u) (h104 : uc104.length = 104)
    (hauthMax : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hrepackUc : (ptsTo (c.a0 + 1400#64) .full uc104 ∗ ucHeap) ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block (c.a0 + 1400#64) .full u)
    (hdecBranch : match v.receivingCt2 with
      | none => dCap = vecNoneNicheWord ∧ decHeap = emp
      | some d => d.ptsNeeded = 0x50#32 ∧ ∃ (capD : Nat) (src32 : List (BitVec 8)),
          capD < 2 ^ 63 ∧ dCap = BitVec.ofNat 64 capD ∧ src32.length = 32 ∧
          leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = src32 ∧
          (decHeap ⊢ OptDecHeap m.Block (some d) (BitVec.ofNat 64 capD) src32) ∧
          (decHeap ⊢ ∃ₛ bufD : BitVec 64, ⌜d.pts.length ≤ capD ∧ capD < 2 ^ 59 ∧ bufD ≠ 0#64 ∧
            dPtr = bufD ∧ dLen = BitVec.ofNat 64 d.pts.length⌝ ∗ IteNestedBuf m bufD d.pts capD)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x60 ∗
      ptsTo (c.pbPtr + 0x60#64) .full (readSlice uc104 88 16) ∗ ptsToUninit (c.pbPtr + 0x70#64) 0x70 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗ decHeap ∗
      ptsToUninit c.a0 2312 ∗ ptsTo c.a1 .full (leBytes64 dPtr)) ⊢
      c.wp 105 [.v128 (word128OfBytesLE (readSlice uc104 64 16) 0), .i64 c.pbPtr,
        .i64 (word64OfBytesLE (readSlice uc104 56 8) 0), .v128 (word128OfBytesLE (readSlice uc104 40 16) 0),
        .i64 (word64OfBytesLE (readSlice uc104 32 8) 0), .i64 (word64OfBytesLE (readSlice uc104 80 8) 0),
        .i64 (word64OfBytesLE (readSlice uc104 0 8) 0), .i64 (word64OfBytesLE (readSlice uc104 8 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 16 16) 0), .i64 dCap, .i64 c.sretPtr, .i64 dLen,
        .v128 (BitVec.zeroExtend 128 d8), .i64 d16] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb60 hpb70 hheap hucH hdecH ha0 ha1]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  v2_split_u ha0, c.a0, [1400, 8, 8, 16, 8, 16, 8, 16, 8, 16, 392, 104, 312] =>
    [hg0 [h1400 [h1408 [h1416 [h1432 [h1440 [h1456 [h1464 [h1480 [h1488 [hg1504 [h1896 hg2000]]]]]]]]]]]]
  wp_block; rw [(List.take_append_drop 27 spqrStatesFromPb_ir_105.ops).symm]; iApply (wpOpsG_append _ _)
  iCombine hsretU hpb0 hpb70 hheap hucH hdecH hg0 hg1504 h1896 hg2000 ha1 as hK105
  iApply (wpOps_frame_opaque); iFrame [hK105]; iIntros %K105 %hK105
  conv => arg -1; pattern (spqrStatesFromPb_ir_105.ops.take 27); dsimp only [spqrStatesFromPb_ir_105, List.take]
  have hpb60_l : (readSlice uc104 88 16).length = 16 := readSlice_length (by omega)
  wp_steps
  rw [hK105]; clear hK105; iIntros hK105
  iDestruct hK105 as [[[[[[[[[[hsretU hpb0] hpb70] hheap] hucH] hdecH] hg0] hg1504] h1896] hg2000] ha1]
  v2_forget hpb60, (c.pbPtr + 0x60#64), hpb60_l => hpb60u
  v2_merge_u [hpb0 hpb60u hpb70], c.pbPtr, [0x60, 16, 0x70] => hpbAll
  iCombine h1400 h1408 h1416 h1432 h1440 h1456 h1464 h1480 h1488 as h1400_raw
  have h1400_eq : ((((((((ptsTo (c.a0 + 1400#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 0 8) 0)) ∗
      ptsTo (c.a0 + 1408#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 8 8) 0))) ∗
      ptsTo (c.a0 + 1416#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 16 16) 0))) ∗
      ptsTo (c.a0 + 1432#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 32 8) 0))) ∗
      ptsTo (c.a0 + 1440#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 40 16) 0))) ∗
      ptsTo (c.a0 + 1456#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 56 8) 0))) ∗
      ptsTo (c.a0 + 1464#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 64 16) 0))) ∗
      ptsTo (c.a0 + 1480#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 80 8) 0))) ∗
      ptsTo (c.a0 + 1488#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 88 16) 0))) ⊢
      ptsTo (c.a0 + 1400#64) .full uc104 := by
    rw [leBytes64_word64_readSlice8 uc104 0 (by omega), leBytes64_word64_readSlice8 uc104 8 (by omega),
      leBytes128_word128_readSlice16 uc104 16 (by omega), leBytes64_word64_readSlice8 uc104 32 (by omega),
      leBytes128_word128_readSlice16 uc104 40 (by omega), leBytes64_word64_readSlice8 uc104 56 (by omega),
      leBytes128_word128_readSlice16 uc104 64 (by omega), leBytes64_word64_readSlice8 uc104 80 (by omega),
      leBytes128_word128_readSlice16 uc104 88 (by omega)]
    have ms (o1 o2 a n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a + n1 + n2 ≤ 104 := by decide) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice uc104 a n1) ∗
         ptsTo (c.a0 + BitVec.ofNat 64 o2) .full (readSlice uc104 (a + n1) n2)) =
        ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice uc104 a (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append uc104 a n1 n2 (by omega)]
    iStart as [[[[[[[[a b] d] e] f] g] h] i] j]
    have hmerge : (ptsTo (c.a0 + 1400#64) .full (readSlice uc104 0 8) ∗
        (ptsTo (c.a0 + 1408#64) .full (readSlice uc104 8 8) ∗
        (ptsTo (c.a0 + 1416#64) .full (readSlice uc104 16 16) ∗
        (ptsTo (c.a0 + 1432#64) .full (readSlice uc104 32 8) ∗
        (ptsTo (c.a0 + 1440#64) .full (readSlice uc104 40 16) ∗
        (ptsTo (c.a0 + 1456#64) .full (readSlice uc104 56 8) ∗
        (ptsTo (c.a0 + 1464#64) .full (readSlice uc104 64 16) ∗
        (ptsTo (c.a0 + 1480#64) .full (readSlice uc104 80 8) ∗
         ptsTo (c.a0 + 1488#64) .full (readSlice uc104 88 16))))))))) =
        ptsTo (c.a0 + 1400#64) .full uc104 := by
      rw [ms 1480 1488 80 8 16, ms 1464 1480 64 16 24, ms 1456 1464 56 8 40, ms 1440 1456 40 16 48,
        ms 1432 1440 32 8 64, ms 1416 1432 16 16 72, ms 1408 1416 8 8 88, ms 1400 1408 0 8 96]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h104)]
    rw [← hmerge]; iFrame!
  iDestruct (h1400_eq) with [h1400_raw] as h1400P
  iDestruct (hrepackUc) with [h1400P hucH] as hucPB
  conv => arg -1; pattern (spqrStatesFromPb_ir_105.ops.drop 27); dsimp only [spqrStatesFromPb_ir_105, List.drop]
  have hneedP : statesFromPbPhysNeed c.deps c.pb = optCallAuthPhys c.deps u.auth + optDecPhys c.deps v.receivingCt2 := by
    simp [statesFromPbPhysNeed, hpb, huc]
  have hneedS : statesFromPbSlotsNeed c.deps c.pb = optCallAuthSlots c.deps u.auth + optDecSlots c.deps v.receivingCt2 := by
    simp [statesFromPbSlotsNeed, hpb, huc]
  have hpn_uc : ekSentCt1RecvFromPbPhysNeed c.deps u ≤ c.physAvail := by
    cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optCallAuthPhys, hau] at hneedP ⊢; omega
  have hsn_uc : ekSentCt1RecvFromPbSlotsNeed c.deps u ≤ c.slotsAvail := by
    cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optCallAuthSlots, hau] at hneedS ⊢; omega
  iDestruct (ekSentCt1RecvFromPbV2_fnSpecAt c.deps hpl hcode (c.a0 + 1896#64) (c.a0 + 1400#64) u c.physAvail c.slotsAvail hauthMax) with [#hctx] as #hcallUc
  wp_call; dsimp only [ekSentCt1RecvFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896 hucPB hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpn_uc, hsn_uc⟩
    iFrame!
  iIntros ⟨%pa1, %sa1, %hpa1, hucRes, h1400u, hheap⟩
  v2_merge_u [hg0 h1400u hg1504], c.a0, [1400, 104, 392] => hg0_1896
  cases huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic p => dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]; iDestruct hucRes as %hfalse; exact False.elim hfalse
    | err err =>
      dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
      iDestruct hucRes as ⟨%tail72, %ht72, hneg1, herrOwn, htailP⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iDestruct (unpack_spqrErr_3u64_v2 (c.a0 + 1904#64) err) with [herrOwn] as ⟨%w0e, %w1e, %w2e, he0, he1, he2, hwit⟩
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      wp_steps; v2_term spqrStatesFromPb_ir_105; wp_br_t
      v2_forget64 hneg1, (c.a0 + 1896#64) => hu1896; v2_forget64 he0, (c.a0 + 1904#64) => hu1904
      v2_forget64 he1, (c.a0 + 1912#64) => hu1912; v2_forget64 he2, (c.a0 + 1920#64) => hu1920
      v2_forget htailP, (c.a0 + 1928#64), ht72.2 => hu1928
      v2_merge_u [hg0_1896 hu1896 hu1904 hu1912 hu1920 hu1928 hg2000], c.a0, [1896, 8, 8, 8, 8, 72, 312] => ha0
      wp_steps; dsimp only [spqrStatesFromPb_ir_173]; wp_steps; rw [alloca1_sub8_eq]; wp_steps
      v2_forget64 ha1, c.a1 => ha1u
      have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
      have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
      have hpackE : Arm4ErrPack c.sretPtr w1e w2e w0e err (StatesFromPbCommon.SpqrErrWitness w0e w1e w2e err) := by
        iStart as [a [b [d hw]]]
        have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0e w1e w2e err (add_ofNat_bound c.hsret (by decide))
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp; iApply (hp); iFrame!
      cases hdec : v.receivingCt2 with
      | none =>
        simp only [hdec] at hdecBranch; rcases hdecBranch with ⟨rfl, hdeq⟩; subst hdeq
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
            hdec, huc, huc_res, Bind.bind, Except.bind, Functor.map, Except.map]
        wp_br_t; iApply (arm4_err_181 c w1e w2e w0e err _ pa1 sa1 herr_pb hpa_ok hsa_ok hpackE); v2_frame!
      | some d =>
        simp only [hdec] at hdecBranch; rcases hdecBranch with ⟨hpts50, capD, src32, hcap63, rfl, _, _, _, hdecNest⟩
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
            hdec, hpts50, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc, huc_res, Bind.bind, Except.bind, Functor.map, Except.map]
        iDestruct (hdecNest) with [hdecH] as ⟨%bufD, %hbufD, hnest⟩
        rcases hbufD with ⟨hleD, hc59, hneD, rfl, rfl⟩
        wp_br_false (addPState_eq_false_of_lt63 hcap63)
        iApply (arm4_drop_pts_174 c d capD dPtr w1e w2e w0e err _ pa1 sa1 herr_pb hpa_ok hsa_ok hleD hc59 hneD hpackE); v2_frame!
  | ok uc =>
    dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
    iDestruct (unpack_ekSentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hucRes] as ⟨%up,
      h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, hucLive⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    wp_steps; v2_term spqrStatesFromPb_ir_105; wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    wp_steps; dsimp only [spqrStatesFromPb_ir_106]
    cases hdec : v.receivingCt2 with
    | none =>
      simp only [hdec] at hdecBranch hneedP hneedS; rcases hdecBranch with ⟨rfl, hdeq⟩; subst hdeq
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec, huc, huc_res, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
      wp_br_t; iMod (up.reclaimHeaps) with [hucLive] as hucDrop
      v2_forget64 ha1, c.a1 => ha1u
      v2_forget64 h1896, (c.a0 + 1896#64) => u0; v2_forget64 h1904, (c.a0 + 1904#64) => u1
      v2_forget64 h1912, (c.a0 + 1912#64) => u2; v2_forget64 h1920, (c.a0 + 1920#64) => u3
      v2_forget64 h1928, (c.a0 + 1928#64) => u4; v2_forget64 h1936, (c.a0 + 1936#64) => u5
      v2_forget64 h1944, (c.a0 + 1944#64) => u6; v2_forget64 h1952, (c.a0 + 1952#64) => u7
      v2_forget64 h1960, (c.a0 + 1960#64) => u8; v2_forget64 h1968, (c.a0 + 1968#64) => u9
      v2_forget64 h1976, (c.a0 + 1976#64) => u10; v2_forget64 h1984, (c.a0 + 1984#64) => u11
      v2_forget64 h1992, (c.a0 + 1992#64) => u12
      v2_merge_u [hg0_1896 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hg2000], c.a0, [1896, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 312] => ha0
      have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
      have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
      iApply (arm4_err_304 c uc up _ pa1 sa1 herr_pb hpa_ok hsa_ok); v2_frame!
    | some d =>
      simp only [hdec] at hdecBranch hneedP hneedS
      rcases hdecBranch with ⟨hpts50, capD, src32, hcap63, rfl, h32, hsrc32, hdecOpt, _⟩
      wp_br_false (addPState_eq_false_of_lt63 hcap63)
      iDestruct (hdecOpt) with [hdecH] as hdecOptP
      have hpn_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ pa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
      have hsn_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ sa1 := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
      have hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - c.deps.decPhysNeed (pbToProtoPolyDecoder d) := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
      have hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - c.deps.decSlotsNeed (pbToProtoPolyDecoder d) := by
        cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
      iApply (arm4_b107_dec c v u uc up d capD src32 dPtr dLen d8 d16 _ pa1 sa1 hpb huc huc_res hdec hpts50 h32 hsrc32
        (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi])
        hpn_dec hsn_dec hpa_sub hsa_sub)
      v2_frame!

private abbrev Arm4UcSpec (a0 : BitVec 64) (m : MallocngIface onExit pl) (v : V1State.Chunked.EkSentCt1Received)
    (uc104 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice uc104 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cDk cCt1 : Nat) (bDk bCt1 : BitVec 64),
      VecProps bDk u.dk cDk ∧ VecProps bCt1 u.ct1 cCt1 ∧
      word64OfBytesLE (readSlice uc104 0 8) 0 = BitVec.ofNat 64 cDk ∧
      word64OfBytesLE (readSlice uc104 8 8) 0 = bDk ∧
      word64OfBytesLE (readSlice uc104 24 8) 0 = BitVec.ofNat 64 cCt1 ∧
      word64OfBytesLE (readSlice uc104 32 8) 0 = bCt1 ∧
      ((ptsTo (a0 + 1400#64) .full uc104 ∗ ucHeap) ⊢ UnchunkedEkSentCt1ReceivedPBOwn m.Block (a0 + 1400#64) .full u) ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice uc104 48 8) 0 = vecNoneNicheWord ∧
           ucHeap = (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1)
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice uc104 48 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice uc104 56 8) 0 = bRk ∧
           word64OfBytesLE (readSlice uc104 72 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice uc104 80 8) 0 = bMk ∧
           ucHeap = ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
             IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1))

omit [SepPersistent ctx] in
private theorem arm4_flatten_uc (v : V1State.Chunked.EkSentCt1Received) :
    OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ uc104 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜uc104.length = 104 ∧ Arm4UcSpec c.a0 m v uc104 ucHeap⌝ ∗
        ptsTo (c.pbPtr + 8#64) .full uc104 ∗ ucHeap := by
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; iStart as ⟨%t96, %ht, hn, htP⟩
    iExists (leBytes64 vecNoneNicheWord ++ t96); iExists emp
    iSplitL []
    · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc]; exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 96) (leBytes64 vecNoneNicheWord) t96 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      iCombine hn htP as hall; rw [hm]; iFrame!
  | some u =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
    iStart as [%_huB [hdk [hct [hauth hepoch]]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.dk) with [hdk] as ⟨%dk24, %cDk, %bDk, %hdkP, hdkP, hdkB⟩
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 32#64) u.ct1) with [hct] as ⟨%ct24, %cCt, %bCt, %hctP, hctP, hctB⟩
    iDestruct (v2_flatten_optAuth48 m (c.pbPtr + 56#64) u.auth) with [hauth] as ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hdkP with ⟨hdk24, vdk, hdkEq, hdk0, hdk8, _⟩
    rcases hctP with ⟨hct24, vct, hctEq, hct0, hct8, _⟩
    rcases haP with ⟨ha48, haSpec⟩
    set uc104 := dk24 ++ ct24 ++ a48 ++ leBytes64 u.epoch
    have h104 : uc104.length = 104 := by simp [uc104, hdk24, hct24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full dk24 ∗ ptsTo (c.pbPtr + 32#64) .full ct24 ∗
        ptsTo (c.pbPtr + 56#64) .full a48 ∗ ptsTo (c.pbPtr + 104#64) .full (leBytes64 u.epoch)) =
        ptsTo (c.pbPtr + 8#64) .full uc104 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 56) (o2 := 104) (n1 := 48) (n2 := 8) a48 _ ha48 (leBytes64_length _),
        merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 56) (n1 := 24) (n2 := 56) ct24 _ hct24 (by simp [ha48]),
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 80) dk24 _ hdk24 (by simp [hct24, ha48])]
      simp only [uc104, List.append_assoc]
    have hrepack : (ptsTo (c.a0 + 1400#64) .full uc104 ∗ (aH ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block (c.a0 + 1400#64) .full u := by
      have hsp : ptsTo (c.a0 + 1400#64) .full uc104 =
          (ptsTo (c.a0 + 1400#64) .full dk24 ∗ ptsTo (c.a0 + 1424#64) .full ct24 ∗
           ptsTo (c.a0 + 1448#64) .full a48 ∗ ptsToU64 (c.a0 + 1496#64) .full u.epoch) := by
        dsimp only [uc104]; rw [ptsTo_append (by simp [hdk24, hct24, ha48]), ptsTo_append (by simp [hdk24, hct24, ha48]),
          ptsTo_append (by simp [hdk24, hct24])]
        simp only [List.length_append, hdk24, hct24, ha48, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64, sepConj_assoc]
      rw [hsp]; dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
      iStart as [[hd [hc [ha he]]] [haB [hdkB hctB]]]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iDestruct (arm46_repack_vec24 m (c.a0 + 1400#64) u.dk dk24 cDk bDk (add_ofNat_bound hab0 (by decide)) vdk hdkEq) with [hd hdkB] as hDkO
      iDestruct (arm46_repack_vec24 m (c.a0 + 1424#64) u.ct1 ct24 cCt bCt (add_ofNat_bound hab0 (by decide)) vct hctEq) with [hc hctB] as hCtO
      iDestruct (arm46_repack_optAuth48 m (c.a0 + 1448#64) u.auth a48 aH ha48 (add_ofNat_bound hab0 (by decide)) haSpec) with [ha haB] as hAO
      iSplitL []; · iPureIntro; exact add_ofNat_bound hab0 (by decide)
      iFrame!
    have hdk_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 o 8 = readSlice dk24 o 8 := by
      dsimp only [uc104]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
    have hct_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 (24 + o) 8 = readSlice ct24 o 8 := by
      dsimp only [uc104]; rw [List.append_assoc, List.append_assoc, readSlice_append_right (by omega), hdk24, show 24 + o - 24 = o by omega, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice uc104 (48 + o) 8 = readSlice a48 o 8 := by
      dsimp only [uc104]; rw [readSlice_append_left (by simp [hdk24, hct24, ha48]; omega),
        readSlice_append_right (by simp [hdk24, hct24]), show (dk24 ++ ct24).length = 48 by simp [hdk24, hct24], show 48 + o - 48 = o by omega]
    iCombine hdkP hctP haP hepoch as hall; simp only [sepConj_assoc]; rw [hmerg]
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw48, rfl⟩
      iExists uc104; iExists (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt); iSplitL []
      · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        refine ⟨h104, cDk, cCt, bDk, bCt, vdk, vct, by rw [hdk_r 0 (by decide)]; exact hdk0,
          by rw [hdk_r 8 (by decide)]; exact hdk8, by rw [hct_r 0 (by decide)]; exact hct0,
          by rw [hct_r 8 (by decide)]; exact hct8, ?_, by rw [ha_r 0 (by decide)]; exact hw48, rfl⟩
        iStart as [hp hb]; iApply (hrepack); iFrame!
      · iFrame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, _, hmc, hmb, _, rfl⟩
      iExists uc104; iExists ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)
      iSplitL []
      · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        exact ⟨h104, cDk, cCt, bDk, bCt, vdk, vct, by rw [hdk_r 0 (by decide)]; exact hdk0,
          by rw [hdk_r 8 (by decide)]; exact hdk8, by rw [hct_r 0 (by decide)]; exact hct0,
          by rw [hct_r 8 (by decide)]; exact hct8, hrepack, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 24 (by decide)]; exact hmc, by rw [ha_r 32 (by decide)]; exact hmb, rfl⟩
      · iFrame!

private theorem arm4_b104_check (v : V1State.Chunked.EkSentCt1Received)
    (uc104 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hpb : c.pb.innerState = some (.ekSentCt1Received v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (h104 : uc104.length = 104) (hd32 : dSrc32.length = 32)
    (hucSpec : Arm4UcSpec c.a0 m v uc104 ucHeap)
    (hdecOk : match v.receivingCt2 with | none => True | some d => d.ptsNeeded = 0x50#32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full uc104 ∗
      ptsToUninit (c.pbPtr + 0x70#64) 0x70 ∗ m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      OptDecHeap m.Block v.receivingCt2 dCap dSrc32 ∗ ptsToUninit c.a0 2312 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0))) ⊢
      c.wp 104 [.i64 (word64OfBytesLE (readSlice uc104 0 8) 0), .v128 (word128OfBytesLE (readSlice uc104 64 16) 0),
        .i64 c.pbPtr, .i64 (word64OfBytesLE (readSlice uc104 56 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 40 16) 0), .i64 (word64OfBytesLE (readSlice uc104 32 8) 0),
        .i64 (word64OfBytesLE (readSlice uc104 80 8) 0), .i64 (word64OfBytesLE (readSlice uc104 (0 + 8) 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 16 16) 0), .i64 dCap, .i64 c.sretPtr,
        .i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)),
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 huc104P hpb70 hheap hucH hdecH ha0 ha1]
  rw [show readSlice (readSlice dSrc32 8 8) 0 8 = readSlice dSrc32 8 8 by unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by simp [List.length_take, hd32])]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_104]
  dsimp only [Arm4UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, hucEq⟩; rw [hucEq, hw0]; wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_172]; wp_jump
    wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_173]
    v2_forget huc104P, (c.pbPtr + 8#64), h104 => huc104u; v2_forget64 ha1, c.a1 => ha1u
    v2_merge_u [hpb0 huc104u hpb70], c.pbPtr, [8, 104, 0x70] => hpbAll
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hdec_c : v.receivingCt2 with
      | none => simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb, hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some d => simp only [hdec_c] at hdecOk; simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb, hdec_c, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    cases hdec_c : v.receivingCt2 with
    | none =>
      dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
      iApply (arm4_err_181_sd c _ _ 0#64 c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) rfl); v2_frame!
    | some d =>
      iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
      wp_br_false (addPState_eq_false_of_lt63 (by omega)); rw [hd0, hd8]
      iApply (arm4_drop_pts_174 c d capD bufD _ _ 0#64 .stateDecode emp c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) hleD hc59 hneD
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _)))) (pack_err_3u64_sd_p c.sretPtr 0#64 _ _ c.hsret rfl)))
      v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, hrepUc, _⟩
    rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63); rw [← hw0]
    have hsp104 : ptsTo (c.pbPtr + 8#64) .full uc104 =
        (ptsTo (c.pbPtr + 8#64) .full (uc104.take 88) ∗ ptsTo (c.pbPtr + 0x60#64) .full (readSlice uc104 88 16)) := by
      have h := List.take_append_drop 88 uc104
      rw [show uc104.drop 88 = readSlice uc104 88 16 by unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h104])]] at h
      conv_lhs => rw [← h]
      rw [ptsTo_append (by simp [List.length_take, readSlice_length (by omega : 88 + 16 ≤ uc104.length), h104]),
        show (uc104.take 88).length = 88 by simp [h104], BitVec.add_assoc]; rfl
    rw [hsp104]; iDestruct huc104P as [huc88 huc16]
    v2_forget huc88, (c.pbPtr + 8#64), (show (uc104.take 88).length = 88 by simp [h104]) => huc88u
    v2_merge_u [hpb0 huc88u], c.pbPtr, [8, 88] => hpb0_96
    have hauthMax : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ :=
      hmax.imp (fun h => by simpa [V1StateAuthMaxOk, hpb, huc_c] using h) id
    cases hdec_c : v.receivingCt2 with
    | none =>
      dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone
      iApply (arm4_b105_uc c v u uc104 dCap
        (word64OfBytesLE (readSlice dSrc32 0 8) 0) (word64OfBytesLE (readSlice dSrc32 8 8) 0)
        (word64OfBytesLE (readSlice dSrc32 16 8) 0) (word64OfBytesLE (readSlice dSrc32 24 8) 0)
        ucHeap emp hpl hcode hpb huc_c h104 hauthMax hpa_ge hsa_ge hrepUc (by simp [hdec_c, hdNone]))
      v2_frame!
    | some d =>
      simp only [hdec_c] at hdecOk
      iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, ht25⟩
      iApply (arm4_b105_uc c v u uc104 (BitVec.ofNat 64 capD) _ _ _ _ ucHeap (IteNestedBuf m bufD d.pts capD) hpl hcode hpb huc_c h104 hauthMax hpa_ge hsa_ge hrepUc (by
        simp only [hdec_c]; refine ⟨hdecOk, capD, dSrc32, by omega, rfl, hd32, arm46_src32_eq dSrc32 hd32, v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25, ?_⟩
        iStart as h; iExists bufD; iSplitL []; · iPureIntro; exact ⟨hleD, hc59, hneD, hd0, hd8⟩
        iExact h))
      v2_frame!

private theorem arm4_b10_drop_uc (v : V1State.Chunked.EkSentCt1Received) (d : PolynomialDecoder)
    (capD : Nat) (bufD : BitVec 64) (uc104 dSrc32 : List (BitVec 8)) (ucHeap : SepProp)
    (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode))
    (h104 : uc104.length = 104) (hleD : d.pts.length ≤ capD) (hc59 : capD < 2 ^ 59) (hneD : bufD ≠ 0#64)
    (hd0 : word64OfBytesLE (readSlice dSrc32 0 8) 0 = bufD)
    (hd8 : word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0 = BitVec.ofNat 64 d.pts.length)
    (hucSpec : Arm4UcSpec c.a0 m v uc104 ucHeap) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full uc104 ∗
      ptsToUninit (c.pbPtr + 0x70#64) 0x70 ∗ m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      IteNestedBuf m bufD d.pts capD ∗ ptsToUninit c.a0 2312 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0))) ⊢
      c.wp 10 [.i64 (word64OfBytesLE (readSlice uc104 0 8) 0), .i64 c.pbPtr,
        .i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0), .i64 (BitVec.ofNat 64 capD),
        .i64 (word64OfBytesLE (readSlice uc104 8 8) 0), .i64 (word64OfBytesLE (readSlice uc104 56 8) 0),
        .i64 c.sretPtr, .i64 (word64OfBytesLE (readSlice uc104 32 8) 0),
        .i64 (word64OfBytesLE (readSlice uc104 80 8) 0)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 huc104P hpb70 hheap hucH hnest ha0 ha1]
  dsimp only [Arm4UcSpec] at hucSpec
  have hB20 : ∀ (x22' x24' : BitVec 64), (c.base c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗ IteNestedBuf m bufD d.pts capD) ⊢
      c.wp 20 [.i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0), .i64 (BitVec.ofNat 64 capD),
        .i64 c.sretPtr, .i64 x22', .i64 x24'] := by
    intro x22' x24'; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest]
    wp_steps; dsimp only [spqrStatesFromPb_ir_20]; rw [alloca1_sub8_eq]; wp_steps; wp_jump
    v2_forget64 ha1, c.a1 => ha1u; rw [hd0, hd8, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
    iApply (arm4_drop_pts_174 c d capD bufD x22' x24' 2#64 .msgDecode emp c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) hleD hc59 hneD
      (by iStart as [a [b [e _]]]; iApply (pack_err_3u64_md_p c.sretPtr 2#64 x22' x24' c.hsret rfl); iFrame!))
    v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_10]
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
    v2_forget huc104P, (c.pbPtr + 8#64), h104 => huc104u
    v2_merge_u [hpb0 huc104u hpb70], c.pbPtr, [8, 104, 0x70] => hpbAll
    iApply (hB20 _ _); v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, _, hauSpec⟩
    rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63); rw [← hw0]
    wp_block; dsimp only [spqrStatesFromPb_ir_11]; wp_steps
    v2_load_s huc104P, c.pbPtr + 8#64, uc104, 48; v2_load_s huc104P, c.pbPtr + 8#64, uc104, 24
    have hB16 : ∀ (x24' : BitVec 64), (c.base c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗
        ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗ IteNestedBuf m bufD d.pts capD ∗
        IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt) ⊢
        c.wp 16 [.i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 cCt), .i64 bDk, .i64 bCt,
          .i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0), .i64 (BitVec.ofNat 64 capD), .i64 c.sretPtr, .i64 x24'] := by
      intro x24'; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest hdk hct]
      iCombine hsretU hpbAll ha0 ha1 hnest as hK; v2_hide hK => K, hKeq
      have hB18 : (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m bCt u.ct1 cCt) ⊢
          c.wp 18 [.i64 (BitVec.ofNat 64 cCt), .i64 bCt, .i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0),
            .i64 (BitVec.ofNat 64 capD), .i64 c.sretPtr, .i64 x24'] := by
        iStart as [#hctx hK hheap hct]; wp_steps; dsimp only [spqrStatesFromPb_ir_18]
        v2_opt_dealloc_ite hctx, c.deps, m, bCt, u.ct1, cCt, vct, c.physAvail, c.slotsAvail, hct, hheap, spqrStatesFromPb_ir_19 =>
          (rw [hKeq]; iDestruct hK as [[[[hsretU hpbAll] ha0] ha1] hnest]; iApply (hB20 _ _); v2_frame!)
      wp_steps; dsimp only [spqrStatesFromPb_ir_16]
      v2_opt_dealloc_ite hctx, c.deps, m, bDk, u.dk, cDk, vdk, c.physAvail, c.slotsAvail, hdk, hheap, spqrStatesFromPb_ir_17 =>
        (iApply (hB18); iFrame [hK]; v2_frame!)
    cases hau : u.auth with
    | none =>
      simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; wp_br_t
      v2_forget huc104P, (c.pbPtr + 8#64), h104 => huc104u
      v2_merge_u [hpb0 huc104u hpb70], c.pbPtr, [8, 104, 0x70] => hpbAll
      rw [hw0, hw8, hw24, hw32]; iApply (hB16 _); v2_frame!
    | some a =>
      simp only [hau] at hauSpec
      rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw72, hw80, rfl⟩
      rw [hw48]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63); rw [← hw48]
      wp_block; dsimp only [spqrStatesFromPb_ir_12]; wp_steps
      v2_load_s huc104P, c.pbPtr + 8#64, uc104, 72
      v2_forget huc104P, (c.pbPtr + 8#64), h104 => huc104u
      v2_merge_u [hpb0 huc104u hpb70], c.pbPtr, [8, 104, 0x70] => hpbAll
      rw [hw0, hw8, hw24, hw32, hw48, hw56, hw72, hw80]
      iDestruct hucH as [[hrk hmk] [hdk hct]]
      iCombine hsretU hpbAll ha0 ha1 hnest hdk hct as hK; v2_hide hK => K, hKeq
      have hB14 : (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m bMk a.macKey cMk) ⊢
          c.wp 14 [.i64 (BitVec.ofNat 64 cMk), .i64 (BitVec.ofNat 64 cDk), .i64 bMk, .i64 (BitVec.ofNat 64 cCt),
            .i64 bDk, .i64 bCt, .i64 (word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0), .i64 (BitVec.ofNat 64 capD), .i64 c.sretPtr] := by
        iStart as [#hctx hK hheap hmk]; wp_steps; dsimp only [spqrStatesFromPb_ir_14]
        v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmk, hheap, spqrStatesFromPb_ir_15 =>
          (rw [hKeq]; iDestruct hK as [[[[[[hsretU hpbAll] ha0] ha1] hnest] hdk] hct]; iApply (hB16 _); v2_frame!)
      v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrk, hheap, spqrStatesFromPb_ir_13 =>
        (iApply (hB14); iFrame [hK]; v2_frame!)

end Arm4

/-- Top-level V2 theorem for Arm 4 (`EkSentCt1Received`, entry block `B8`). -/
theorem wp_arm4_ekSentCt1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.EkSentCt1Received)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ekSentCt1Received v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x98#64) 0x48 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 8 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hdecOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0x70#64) v.receivingCt2) with [hdecOwn] as ⟨%dCap, %dSrc32, %hd32P, hdCapP, hdSrcP, hdecH⟩
  have hd32 : dSrc32.length = 32 := hd32P.2; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hd_parts : ptsTo (pbPtr + 0x78#64) .full dSrc32 =
      (ptsTo (pbPtr + 0x78#64) .full (readSlice dSrc32 0 8) ∗ ptsTo (pbPtr + 0x80#64) .full (readSlice dSrc32 8 8) ∗
       ptsTo (pbPtr + 0x88#64) .full (readSlice dSrc32 16 8) ∗ ptsTo (pbPtr + 0x90#64) .full (readSlice dSrc32 24 8)) := by
    have ms (o1 o2 a n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a + n1 + n2 ≤ 32 := by decide) :
        (ptsTo (pbPtr + BitVec.ofNat 64 o1) .full (readSlice dSrc32 a n1) ∗ ptsTo (pbPtr + BitVec.ofNat 64 o2) .full (readSlice dSrc32 (a + n1) n2)) =
        ptsTo (pbPtr + BitVec.ofNat 64 o1) .full (readSlice dSrc32 a (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega), readSlice_adj_append dSrc32 a n1 n2 (by omega)]
    rw [ms 0x88 0x90 16 8 8, ms 0x80 0x88 8 8 16, ms 0x78 0x80 0 8 24]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hd32)]
  iDestruct (arm4_flatten_uc c v) with [hucOwn] as ⟨%uc104, %ucHeap, %hucP, huc104P, hucH⟩
  rcases hucP with ⟨h104, hucSpec⟩
  rw [hd_parts]; iDestruct hdSrcP as [hd78 [hd80 [hd88 hd90]]]
  iCombine hsretU hpb0 hpbHi hheap hucH hdecH ha0 as hK8
  wp_block; iApply (wpOps_frame_opaque); iFrame [hK8]; iIntros %K8 %hK8
  dsimp only [spqrStatesFromPb_ir_8]; wp_steps; dsimp only [ptsToU64]
  iApply (wpOps_loadPair64_pair (dq := .full) (pbPtr + 0x70#64) (pbPtr + 0x78#64) (leBytes64 dCap) (readSlice dSrc32 0 8)
    (leBytes64_length _) (readSlice_length (by omega)) (by rw [BitVec.add_assoc]; rfl))
  iSplit; · v2_addr_eq
  iFrame [hdCapP]; iFrame [hd78]; iIntros [hdCapP hd78]; wp_steps
  v2_loadQ_s huc104P, pbPtr + 8#64, uc104, 16; v2_loadPair64_s huc104P, pbPtr + 8#64, uc104, 0
  v2_load_s huc104P, pbPtr + 8#64, uc104, 32; v2_loadQ_s huc104P, pbPtr + 8#64, uc104, 40
  v2_load_s huc104P, pbPtr + 8#64, uc104, 56; v2_loadQ_s huc104P, pbPtr + 8#64, uc104, 64
  v2_load_s huc104P, pbPtr + 8#64, uc104, 80
  have hd80_l : (readSlice dSrc32 8 8).length = 8 := readSlice_length (by omega)
  have hd88_l : (readSlice dSrc32 16 8).length = 8 := readSlice_length (by omega)
  have hd90_l : (readSlice dSrc32 24 8).length = 8 := readSlice_length (by omega)
  v2_load_s hd80, pbPtr + 0x80#64, readSlice dSrc32 8 8, 0; rw [alloca1_sub8_eq]; wp_steps
  rw [hK8]; clear hK8; iIntros hK8; iDestruct hK8 as [[[[[[hsretU hpb0] hpbHi] hheap] hucH] hdecH] ha0]
  v2_term spqrStatesFromPb_ir_8
  cases hdec_c : v.receivingCt2 with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_forget64 hdCapP, (pbPtr + 0x70#64) => u70; v2_forget hd78, (pbPtr + 0x78#64), (readSlice_length (by omega : 0 + 8 ≤ dSrc32.length)) => u78
    v2_forget hd80, (pbPtr + 0x80#64), hd80_l => u80; v2_forget hd88, (pbPtr + 0x88#64), hd88_l => u88
    v2_forget hd90, (pbPtr + 0x90#64), hd90_l => u90
    v2_merge_uo [u70 u78 u80 u88 u90 hpbHi], pbPtr, 0x70, [8, 8, 8, 8, 8, 0x48] => hpb70
    iApply (arm4_b104_check c v uc104 dSrc32 vecNoneNicheWord ucHeap hpl hcode hpb hmax hpa_ge hsa_ge h104 hd32 hucSpec (by simp [hdec_c]))
    v2_frame!; rw [hdec_c]; dsimp only [OptDecHeap]; iPureIntro; rfl
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8_base, hd16, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    wp_block; dsimp only [spqrStatesFromPb_ir_9]; wp_steps
    v2_load_s hd88, pbPtr + 0x88#64, readSlice dSrc32 16 8, 0
    have hpts_ld : word32OfBytesLE (readSlice (readSlice dSrc32 16 8) 0 4) 0 = d.ptsNeeded := by
      rw [show readSlice (readSlice dSrc32 16 8) 0 4 = readSlice dSrc32 16 4 by unfold readSlice; rw [List.drop_zero, List.take_take]; rfl, hd16]
      exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    v2_forget64 hdCapP, (pbPtr + 0x70#64) => u70; v2_forget hd78, (pbPtr + 0x78#64), (readSlice_length (by omega : 0 + 8 ≤ dSrc32.length)) => u78
    v2_forget hd80, (pbPtr + 0x80#64), hd80_l => u80; v2_forget hd88, (pbPtr + 0x88#64), hd88_l => u88
    v2_forget hd90, (pbPtr + 0x90#64), hd90_l => u90
    v2_merge_uo [u70 u78 u80 u88 u90 hpbHi], pbPtr, 0x70, [8, 8, 8, 8, 8, 0x48] => hpb70
    by_cases h50 : d.ptsNeeded = 0x50#32
    · rw [hpts_ld, h50]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hdecO
      iApply (arm4_b104_check c v uc104 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpl hcode hpb hmax hpa_ge hsa_ge h104 hd32 hucSpec (by simp [hdec_c, h50]))
      rw [hdec_c]; v2_frame!
    · rw [hpts_ld]; wp_br_false (subPState32_eq_false h50)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        have h50_nat : d.ptsNeeded.toNat ≠ 80 := fun h => h50 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, h50_nat, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      have hd8 : word64OfBytesLE (readSlice (readSlice dSrc32 8 8) 0 8) 0 = BitVec.ofNat 64 d.pts.length := by
        rw [show readSlice (readSlice dSrc32 8 8) 0 8 = readSlice dSrc32 8 8 by unfold readSlice; rw [List.drop_zero, List.take_take, Nat.min_self], hd8_base]
      iApply (arm4_b10_drop_uc c v d capD bufD uc104 dSrc32 ucHeap herr_pb h104 hleD hc59 hneD hd0 hd8 hucSpec)
      v2_frame!

/-! ## 2. Arm 6: `HeaderReceived` (`B63`, 58 blocks) -/

section Arm6

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

private abbrev Arm6ErrPack (sretPtr x25 x28 : BitVec 64) (err : Error) : Prop :=
  ∀ wf8, (ptsTo (sretPtr + 8#64) .full (leBytes64 x25) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 wf8) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x28)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

omit [SepPersistent ctx] in
private theorem arm6_err_442_uninit (x25 x28 : BitVec 64) (err : Error) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 442 [.i64 c.sretPtr, .i64 x25, .i64 x28] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1]
  v2_err_u64_443 c.deps, c.allocaBase 0, c.pbPtr, c.sretPtr, c.pb, err, c.physAvail, c.slotsAvail,
    pa, sa, c.hsret, herr, hpa, hsa, hpack, 240, 2064, hsretU, ha0, spqrStatesFromPb_ir_442

private theorem arm6_drop_pts_435 (d : PolynomialDecoder) (cap : Nat) (bufPtr x25 x28 : BitVec 64)
    (err : Error) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ IteNestedBuf m bufPtr d.pts cap) ⊢
      c.wp 435 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 cap), .i64 bufPtr,
        .i64 c.sretPtr, .i64 x25, .i64 x28] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hbuf]
  iCombine hsretU hpb ha0 ha1 as hK; v2_hide hK => K, hKeq
  have h440 : (ctx ∗ K ∗ m.Heap pa sa ∗
      (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))) ⊢
      c.wp 440 [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 bufPtr] := by
    iStart as [#hctx hK hheap hbuf]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_440]; wp_steps
    by_cases hc0 : cap = 0
    · iDestruct (ite_emp_eq_zero hc0) with [hbuf] as _; wp_br_true (ofNat64_beq_zero_true hc0)
      rw [hKeq]; iDestruct hK as [[[hsretU hpb] ha0] ha1]
      iApply (arm6_err_442_uninit c x25 x28 err pa sa herr hpa hsa hpack); v2_frame!
    · iDestruct (ite_emp_ne_zero hc0) with [hbuf] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      wp_block_hi; dsimp only [spqrStatesFromPb_ir_441]; wp_steps
      v2_dealloc hctx, c.deps, bufPtr, 24 * cap, pa, sa, hu, hblk, hheap, hne; wp_steps; wp_jump
      rw [hKeq]; iDestruct hK as [[[hsretU hpb] ha0] ha1]
      iApply (arm6_err_442_uninit c x25 x28 err pa sa herr hpa hsa hpack); v2_frame!
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_435]; wp_steps
  v2_drop_nested_loop c.deps, m, d, cap, bufPtr, hle, hbuf, pa, sa,
    spqrStatesFromPb_ir_436, 437, 438, 439, 440,
    [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 bufPtr], K, h440

private theorem arm6_err_434 (dCap dPtr dLen x25 x28 : BitVec 64)
    (optDec : Option PolynomialDecoder) (dSrc32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hdecSrc : match optDec with
      | none => True
      | some _ => dPtr = word64OfBytesLE (readSlice dSrc32 0 8) 0 ∧ dLen = word64OfBytesLE (readSlice dSrc32 8 8) 0 ∧ dSrc32.length = 32)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ OptDecHeap m.Block optDec dCap dSrc32) ⊢
      c.wp 434 [.i64 dCap, .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 dLen, .i64 dPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hdecH]
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_434]; wp_steps
  cases optDec with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    iApply (arm6_err_442_uninit c x25 x28 err pa sa herr hpa hsa hpack); v2_frame!
  | some d =>
    rcases hdecSrc with ⟨rfl, rfl, hd32⟩
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega)); rw [hd0, hd8]
    iApply (arm6_drop_pts_435 c d capD bufD x25 x28 err pa sa herr hpa hsa hleD hc59 hneD hpack); v2_frame!

private theorem arm6_err_447 (dstMk ptrHdr : BitVec 64) (mkBs hdrBs : List (BitVec 8)) (capHdr : Nat) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (vhdr : VecProps ptrHdr hdrBs capHdr) :
    (c.base pa sa ∗ ptsToUninit c.a0 144 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗
      U0 c.a0 176 40 ∗ W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      ClonedVecBuf m dstMk mkBs ∗ IteBuf m ptrHdr hdrBs capHdr) ⊢
      c.wp 447 [.i64 (BitVec.ofNat 64 mkBs.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h144 hg152 h168 hg176 h216 hg224 ha1 hmkC hhdrB]
  iCombine hsretU hpb hg0 h144 h216 hg224 ha1 hhdrB as hK; v2_hide hK => K, hKeq
  have h449 : (ctx ∗ K ∗ m.Heap pa sa ∗ U0 c.a0 152 64) ⊢
      c.wp 449 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 mkBs.length)] := by
    v2_unfold; iStart as [#hctx hK hheap hg152]
    rw [hKeq]; iDestruct hK as [[[[[[[hsretU hpb] hg0] h144] h216] hg224] ha1] hhdrB]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_449]; wp_steps
    v2_forget64 h216, (c.a0 + 216#64) => h216u
    have hpackS : Arm6ErrPack c.sretPtr 0#64 (BitVec.ofNat 64 mkBs.length) .stateDecode :=
      fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl
    iMod (iteBuf_to_uninit m ptrHdr hdrBs capHdr vhdr) with [hhdrB] as hhdrD
    by_cases hc : capHdr = 0
    · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
      wp_block_hi; dsimp only [spqrStatesFromPb_ir_457]; wp_steps; wp_jump
      v2_forget64 h144, (c.a0 + 144#64) => h144u
      v2_merge_u [hg0 h144u hg152 h216u hg224], c.a0, [144, 8, 64, 8, 2088] => ha0
      iApply (arm6_err_442_uninit c 0#64 _ .stateDecode pa sa herr hpa hsa hpackS); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
      wp_block_hi; dsimp only [spqrStatesFromPb_ir_450]; wp_steps
      v2_dealloc hctx, c.deps, ptrHdr, capHdr, pa, sa, hu, hblk, hheap, vhdr.hne; wp_steps; wp_jump
      v2_forget64 h144, (c.a0 + 144#64) => h144u
      v2_merge_u [hg0 h144u hg152 h216u hg224], c.a0, [144, 8, 64, 8, 2088] => ha0
      iApply (arm6_err_442_uninit c 0#64 _ .stateDecode pa sa herr hpa hsa hpackS); v2_frame!
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_447]; wp_steps
  v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstMk, mkBs, pa, sa, hmkC, hheap, spqrStatesFromPb_ir_448 =>
    (v2_forget64 h168, (c.a0 + 168#64) => h168u
     v2_merge_uo [hg152 h168u hg176], c.a0, 152, [16, 8, 40] => hg152_all
     iApply (h449); iFrame [hK]; v2_frame!)

omit [SepPersistent ctx] in
private theorem arm6_pack_ok_v2 (ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.HeaderReceived) (capHdr : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hmid : mid376.length = 376)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (vhdr : VecProps ptrHdr u.hdr capHdr)
    (hx20 : rb.x20 = 8#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length) (hx9 : rb.x9 = dstRk)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length)
    (hx16 : rb.x16 = dstMk) (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length) (hx13 : rb.x13 = BitVec.ofNat 64 capHdr)
    (hx15 : rb.x15 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 u.hdr.length) (hx0 : rb.x0 = u.epoch)
    (hx3 : rb.x3 = BitVec.ofNat 64 cap0) (hx2 : rb.x2 = BitVec.ofNat 64 dec.ptsNeeded)
    (hx27 : rb.x27.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hmid_eq : sretBytes060_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++
      (leBytes64 wf0 ++ (leBytes64 rb.x24 ++ (leBytes64 w918 ++ (leBytes64 rb.x10 ++
        (leBytes64 wc0 ++ (leBytes64 rb.x26 ++ leBytes64 rb.x22)))))))) = mid376) :
    (V2SretWritten c.sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full
        (.ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
          { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec))) := by
  have hsret := c.hsret
  have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
  have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
  have hhdr := pack_byteVec_hdr m (c.sretPtr + 0x38#64) u.hdr capHdr ptrHdr (add_ofNat_bound hsret (by decide)) vhdr.hle vhdr.hc63 vhdr.hne vhdr.hbnd
  have htail := pack_tail_1e8 c.sretPtr rb.x14 wd8 rb.x17 rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  have hm60 := merge_sret_060_190 c.sretPtr rb bbc s250 s360 hs250 hs360
  have hlen60 := sretBytes060_190_len rb bbc s250 s360 hs250 hs360
  have hm_mid : (ptsTo (c.sretPtr + 0x60#64) .full (sretBytes060_190 rb bbc s250 s360) ∗
      ptsToU64 (c.sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (c.sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (c.sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (c.sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (c.sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (c.sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (c.sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (c.sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (c.sretPtr + 0x1d0#64) .full rb.x22) = ptsTo ((c.sretPtr + 0x58#64) + 8#64) .full mid376 := by
    change (ptsTo (c.sretPtr + 0x60#64) .full _ ∗ ptsTo (c.sretPtr + 0x190#64) .full (leBytes64 rb.x5) ∗
      ptsTo (c.sretPtr + 0x198#64) .full (leBytes64 rb.x11) ∗ ptsTo (c.sretPtr + 0x1a0#64) .full (leBytes64 wf0) ∗
      ptsTo (c.sretPtr + 0x1a8#64) .full (leBytes64 rb.x24) ∗ ptsTo (c.sretPtr + 0x1b0#64) .full (leBytes64 w918) ∗
      ptsTo (c.sretPtr + 0x1b8#64) .full (leBytes64 rb.x10) ∗ ptsTo (c.sretPtr + 0x1c0#64) .full (leBytes64 wc0) ∗
      ptsTo (c.sretPtr + 0x1c8#64) .full (leBytes64 rb.x26) ∗ ptsTo (c.sretPtr + 0x1d0#64) .full (leBytes64 rb.x22)) = _
    rw [merge_pts_off (base := c.sretPtr) (o1 := 0x1c8) (o2 := 0x1d0) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
      merge_pts_off (base := c.sretPtr) (o1 := 0x1c0) (o2 := 0x1c8) (n1 := 8) (n2 := 16) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x1b8) (o2 := 0x1c0) (n1 := 8) (n2 := 24) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 48) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 56) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 64) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := c.sretPtr) (o1 := 0x60) (o2 := 0x190) (n1 := 304) (n2 := 72) _ _ hlen60 (by simp),
      hmid_eq, BitVec.add_assoc]; rfl
  have hdec_pack := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x58#64) dec cap0 mid376 rb.x3 rb.x2 rb.x27 (add_ofNat_bound hsret (by decide)) hmid hx3 hx2 hx27
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hhdr htail hm60 hm_mid hdec_pack
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn, Authenticator.fromPb, IteBuf]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8
    [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [hrkC [hmkC [hhdrB hcore]]]]
  iDestruct (htail) with [hw1e8 hw1f0 hw1f8 hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  iCombine hw60 hw68 hw78 hw88 hw90 hwa8 as h60_raw; simp only [sepConj_assoc]; rw [hm60]
  iCombine h60_raw hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 hw1c0 hw1c8 hw1d0 as hmid_raw; simp only [sepConj_assoc]; rw [hm_mid]
  iDestruct (hrk) with [hw8 hw10 hw18 hrkC] as hRkO; iDestruct (hmk) with [hw20 hw28 hw30 hmkC] as hMkO
  iDestruct (hhdr) with [hw38 hw40 hw48 hhdrB] as hHdrO; iDestruct (hdec_pack) with [hw58 hmid_raw hw1d8 hw1e0 hcore] as hDecO
  iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
  iSplitL [hw0]; · iExact hw0
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iFrame!

private theorem arm6_ok_428 (ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.HeaderReceived) (capHdr : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (u250 u360lo u360m u360hi s100 bs400 : List (BitVec 8)) (x28 : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)))
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hu250 : u250.length = 32) (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8)
    (hu360hi : u360hi.length = 16) (hs100 : s100.length = 328)
    (hbs400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = bs400)
    (hx28 : x28 = (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
      (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
        ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32)))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 4 ∗
      P0 c.a0 180 (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))) ∗
      W0 c.a0 184 (word64OfBytesLE (readSlice bs400 360 8) 0) ∗ U0 c.a0 192 24 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ P0 c.a0 248 s100 ∗ U0 c.a0 576 8 ∗ P0 c.a0 584 u250 ∗
      Q0 c.a0 616 (word128OfBytesLE (readSlice bs400 80 16) 0) ∗ Q0 c.a0 632 (word128OfBytesLE (readSlice bs400 96 16) 0) ∗
      Q0 c.a0 648 (word128OfBytesLE (readSlice bs400 112 16) 0) ∗ Q0 c.a0 664 (word128OfBytesLE (readSlice bs400 128 16) 0) ∗
      Q0 c.a0 680 (word128OfBytesLE (readSlice bs400 144 16) 0) ∗ Q0 c.a0 696 (word128OfBytesLE (readSlice bs400 160 16) 0) ∗
      Q0 c.a0 712 (word128OfBytesLE (readSlice bs400 176 16) 0) ∗ Q0 c.a0 728 (word128OfBytesLE (readSlice bs400 192 16) 0) ∗
      Q0 c.a0 744 (word128OfBytesLE (readSlice bs400 208 16) 0) ∗ Q0 c.a0 760 (word128OfBytesLE (readSlice bs400 224 16) 0) ∗
      Q0 c.a0 776 (word128OfBytesLE (readSlice bs400 240 16) 0) ∗ U0 c.a0 792 16 ∗ U0 c.a0 808 16 ∗ U0 c.a0 824 16 ∗
      W0 c.a0 840 (word64OfBytesLE (readSlice bs400 304 8) 0) ∗ U0 c.a0 848 8 ∗
      P0 c.a0 856 (writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 57 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice bs400 72 8) 0))) ∗
      P0 c.a0 880 u360m ∗
      P0 c.a0 888 (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 33 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 40 8) 0))) ∗
      U0 c.a0 904 992 ∗ P0 c.a0 1896 bs400 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0))) ⊢
      c.wp 428 [.v128 (word128OfBytesLE (readSlice bs400 272 16) 0), .v128 (word128OfBytesLE (readSlice bs400 288 16) 0),
        .v128 (word128OfBytesLE (readSlice bs400 256 16) 0), .i64 c.sretPtr, .i64 dstRk, .i64 x28,
        .i64 (word64OfBytesLE (readSlice bs400 384 8) 0), .i64 (word64OfBytesLE (readSlice bs400 392 8) 0),
        .i64 8#64, .i64 (BitVec.ofNat 64 a.rootKey.length), .v128 (word128OfBytesLE (readSlice bs400 16 16) 0),
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 a.macKey.length), .i64 (word64OfBytesLE (readSlice bs400 48 8) 0),
        .i64 (word64OfBytesLE (readSlice bs400 312 8) 0), .i64 (word64OfBytesLE (readSlice bs400 320 8) 0),
        .i64 (word64OfBytesLE (readSlice bs400 336 8) 0), .i64 (word64OfBytesLE (readSlice bs400 352 8) 0),
        .i64 (BitVec.ofNat 64 cap0),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))),
        .i64 (word64OfBytesLE (readSlice bs400 368 8) 0), .i64 (word64OfBytesLE (readSlice bs400 376 8) 0)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[hctx [hsretU [hpb hheap]]] hrkC hmkC hhdrB hcore hg0 h120 h128 hg136 h144 hg152 h168 hg176a h180u h184u hg192 h216 hg224a h232u h240 hs100P hg576 hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u hg848 h856 hu360mP h888 hg904 hdec400 hg2296 ha1]
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  iCombine hctx hsretU hpb hheap hrkC hmkC hhdrB hcore hg0 hg136 hg152 hg176a hg192 hg224a hg576 hu250P hs100P hg848 hu360mP hg904 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_428
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K428 %hK428
  v2_auto_steps; wp_steps
  rw [hK428]; clear hK428; iIntros hKeep
  v2_term spqrStatesFromPb_ir_428; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hrkC] hmkC] hhdrB] hcore] hg0] hg136] hg152] hg176a] hg192] hg224a] hg576] hu250P] hs100P] hg848] hu360mP] hg904] hg2296]
  v2_forget64 h120, (allocaBase 0 + 120#64) => u120; v2_forget64 h128, (allocaBase 0 + 128#64) => u128
  v2_forget64 h144, (allocaBase 0 + 144#64) => u144; v2_forget64 h168, (allocaBase 0 + 168#64) => u168
  v2_forget64 h216, (allocaBase 0 + 216#64) => u216; v2_forget64 h240, (allocaBase 0 + 240#64) => u240
  v2_merge_u [hg0 u120 u128 hg136 u144 hg152 u168 hg176a], allocaBase 0, [120, 8, 8, 8, 8, 16, 8, 4] => h0_180
  v2_split_u h0_180, allocaBase 0, [140, 4, 16, 8, 12] => [hg0_140 [hb94u [hg144 [hwa8u hg168]]]]
  v2_split_uo hg192, allocaBase 0, 192, [16, 8] => [hg192a hwd8u]
  v2_merge_uo [u216 hg224a], allocaBase 0, 216, [8, 8] => hg216
  iMaterialize hb94u as ⟨%b94, %hb94, hb94P⟩; iMaterialize hwa8u as ⟨%wa8_bs, %hwa8_len, hwa8P⟩
  iMaterialize hwd8u as ⟨%wd8_bs, %hwd8_len, hwd8P⟩
  iMod (v2_split_400_to_s770 (allocaBase 0) bs400 hbs400) with [hdec400 hg2296] as [hs770P hg1936_all]
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  iCombine hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u as hs250_raw
  iDestruct (v2_stage_merge_s250_L (allocaBase 0) u250 bs400 80 hu250 (by omega)) with [hs250_raw] as hs250P
  have hloP := v2_copy23_take23 u360lo bs400 57 hu360lo (by omega)
  have hhiP : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 33 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 40 8) 0))).length = 16 ∧
      (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 33 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 40 8) 0))).take 15 = readSlice bs400 33 15 := by
    rw [leBytes64_word64_readSlice8 bs400 33 (by omega), leBytes64_word64_readSlice8 bs400 40 (by omega)]
    exact ws_s360_hi_take15 u360hi bs400 33 hu360hi (by omega)
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 57 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice bs400 72 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 33 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice bs400 40 8) 0))
  iDestruct (v2_stage_merge_s360 (allocaBase 0) b856 u360m b888 hloP.1 hu360m hhiP.1) with [h856 hu360mP h888] as hs360P
  set s250 := u250 ++ readSlice bs400 80 232; set s360 := b856 ++ u360m ++ b888
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (by omega : 80 + 232 ≤ bs400.length)]
  have hs360_len : s360.length = 48 := by simp [s360, hloP.1, hu360m, hhiP.1]
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs := (leBytes64_word64_exact wa8_bs hwa8_len).symm
  have hwd8_eq : leBytes64 (word64OfBytesLE wd8_bs 0) = wd8_bs := (leBytes64_word64_exact wd8_bs hwd8_len).symm
  rw [← hwa8_eq, ← hwd8_eq]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 360 8) 0) (word64OfBytesLE wd8_bs 0)
    (word64OfBytesLE (readSlice bs400 328 8) 0) s100 s250 s360 (bs400.take 40) (word64OfBytesLE (readSlice bs400 344 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · rw [hres]
    apply arm6_pack_ok_v2 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ ptrHdr dstRk dstMk a u capHdr dec cap0 mid376 _
      b94 (word64OfBytesLE wa8_bs 0) _ _ (word64OfBytesLE wd8_bs 0) _ s100 s250 s360 (bs400.take 40) _
      hmid hs100 hs250_len hs360_len (by simp [hbs400]) vhdr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · dsimp only [mkOk429Regs]; rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64]
    · dsimp only [mkOk429Regs]; rw [hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone
    · dsimp only [mkOk429Regs, sretBytes060_190, sretBytes090_190, s250, s360]; rw [hx28]
      have hr23 : (b856 ++ u360m ++ b888).take 23 = readSlice mid376 49 23 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega), hloP.2, hrm 49 23 (by decide)]
      have hr15 : readSlice (b856 ++ u360m ++ b888) 32 15 = readSlice mid376 25 15 := by
        unfold readSlice; rw [List.drop_append, List.drop_of_length_le (by simp [hloP.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [hloP.1, hu360m], Nat.sub_self, List.drop_zero, List.nil_append, hhiP.2, hrm 25 15 (by decide)]; rfl
      have hd250 : (u250 ++ readSlice bs400 80 232).drop 32 = readSlice mid376 72 232 := by
        rw [List.drop_append, List.drop_of_length_le (by omega), hu250, Nat.sub_self, List.drop_zero, List.nil_append, hrm 72 232 (by decide)]
      have hb1 (o : Nat) (ho : o < 376) : [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 (8 + o) 1).headD 0#8))).truncate 8] = readSlice mid376 o 1 := by
        rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64, hrm o 1 (by omega)]; unfold readSlice; cases hd : mid376.drop o with
        | nil => have := congrArg List.length hd; simp [hmid] at this; omega
        | cons _ _ => rfl
      have h0_8 : [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))).truncate 8] ++
          (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
            (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
              ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32))).take 7 = readSlice mid376 0 8 := by
        rw [hb1 0 (by decide), v2_x28_take7_of_readSlice bs400 8 (by omega), hrm 1 7 (by decide), readSlice_adj_append mid376 0 1 7 (by omega)]
      have hv3_eq : leBytes128 (word128OfBytesLE (readSlice bs400 16 16) 0) = readSlice mid376 8 16 := by
        rw [hrm 8 16 (by decide), leBytes128_word128_readSlice16 mid376 8 (by omega)]
      have hbbc0 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))).getD 0 0#8] = readSlice mid376 48 1 := by
        rw [v2_leBytes32_getD0_readSlice1 bs400 56 (by omega), hrm 48 1 (by decide)]
      have hw8 : ∀ o, o + 8 ≤ 376 → leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [hr23, hr15, hd250, h0_8, hv3_eq, hb1 24 (by decide), hbbc0, hw8 40 (by decide), hw8 304 (by decide),
        hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide), hw8 336 (by decide), hw8 344 (by decide),
        hw8 352 (by decide), hw8 360 (by decide), hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 72 232 72, cat 49 23 304, cat 48 1 327, cat 40 8 328,
        cat 25 15 336, cat 24 1 351, cat 8 16 352, cat 0 8 368]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]

private theorem arm6_ok_427 (ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.HeaderReceived) (capHdr : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)))
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗
      U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 427 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 dstRk, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 cap0)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[hctx [hsretU [hpb hheap]]] hrkC hmkC hhdrB hcore hg0 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248 hdec400 hg2296 ha1]
  v2_split_uo hg176, allocaBase 0, 176, [4, 4, 8, 24] => [hg176a [h180u [h184u hg192]]]
  v2_split_uo hg224, allocaBase 0, 224, [8, 8] => [hg224a h232u]
  rw [arm46_split_248 (allocaBase 0)]
  iDestruct hg248 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩; iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360mP⟩; iMaterialize hu250u as ⟨%u250, %hu250, hu250P⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100P⟩
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  iCombine hctx hsretU hpb hheap hrkC hmkC hhdrB hcore hg0 hg136 hg152 hg176a hg192 hg224a hg576 hu250P hs100P hg848 hu360mP hg904 hg2296 h120 h128 h144 h168 h216 h808u h824u as hKeep
  v2_block spqrStatesFromPb_ir_427
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K427 %hK427
  v2_auto_steps
  rw [hK427]; clear hK427; iIntros hKeep
  v2_term spqrStatesFromPb_ir_427; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hrkC] hmkC] hhdrB] hcore] hg0] hg136] hg152] hg176a] hg192] hg224a] hg576] hu250P] hs100P] hg848] hu360mP] hg904] hg2296] h120] h128] h144] h168] h216] h808u] h824u]
  try simp only [show BitVec.zeroExtend 64 8#32 = 8#64 from rfl]
  iApply (arm6_ok_428 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ ptrHdr dstRk dstMk a u capHdr dec cap0 mid376 wDone
    u250 u360lo u360m u360hi s100 bs400 _ pa sa hres vhdr hmid hwDone hu250 hu360lo hu360m hu360hi hs100 hbs400_def rfl hpa hsa)
  v2_frame!

private theorem arm6_b425_dec (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (ptrHdr dstRk dstMk dCap dPtr dLen d8 d16 : BitVec 64)
    (v8 : BitVec 128) (capHdr : Nat) (dSrc32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hv8 : v8.truncate 64 = d8)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with
      | none => True
      | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
          leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = dSrc32) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗
      U0 c.a0 248 2064 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 425 [.i64 dstRk, .i64 dCap, .i64 (dstRk >>> 8), .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 dPtr, .i64 dLen, .v128 v8, .i64 d16, .i64 (BitVec.ofNat 64 a.macKey.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkC hmkC hhdrB hdecH hg0 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248 ha1]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  wp_steps; dsimp only [spqrStatesFromPb_ir_425]
  have hbfi : Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (dstRk.truncate 32)) (dstRk >>> 8) 56 55 = dstRk :=
    bfi_lsr8_reassemble_v2 dstRk
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hdec, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
        hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
    v2_forget64 h120, (c.a0 + 120#64) => u120; v2_forget64 h128, (c.a0 + 128#64) => u128; v2_forget64 h240, (c.a0 + 240#64) => u240
    v2_merge_u [hg0 u120 u128 hg136], c.a0, [120, 8, 8, 8] => hg0_144
    v2_merge_uo [hg224 u240 hg248], c.a0, 224, [16, 8, 2064] => hg224_all
    have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa := by simp [hdec, optDecPhys] at hpa_sub; omega
    have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa := by simp [hdec, optDecSlots] at hsa_sub; omega
    iCombine hsretU hpbAll hmkC hhdrB hg0_144 h144 hg152 h168 hg176 h216 hg224_all ha1 as hK; v2_hide hK => K, hKeq
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_445]; wp_steps; rw [hbfi]
    v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_446 =>
      (rw [hKeq]; iDestruct hK as [[[[[[[[[[[hsretU hpbAll] hmkC] hhdrB] hg0_144] h144] hg152] h168] hg176] h216] hg224_all] ha1]
       iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa sa herr_pb hpa_ok hsa_ok vhdr); v2_frame!)
  | some d =>
    simp only [hdec] at hdecOk; rcases hdecOk with ⟨hpts240, hd32, hsrc32⟩
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, _, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_split_uo hg248, c.a0, 248, [1152, 8, 8, 8, 8, 8, 456, 400, 16] =>
      [hg248a [h1400 [h1408 [h1416 [h1424 [h1432 [hg1440 [h1896_400 hg2296]]]]]]]]
    wp_block; rw [(List.take_append_drop 12 spqrStatesFromPb_ir_426.ops).symm]; iApply (wpOpsG_append _ _)
    iCombine hsretU hpbAll hrkC hmkC hhdrB hg0 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248a hg1440 hg2296 ha1 as hK426
    iCombine hK426 hheap hnest h1896_400 as hK426a
    iApply (wpOps_frame_opaque); iFrame [hK426a]; iIntros %K426 %hK426
    (conv => arg -1; pattern (spqrStatesFromPb_ir_426.ops.take 12); dsimp only [spqrStatesFromPb_ir_426, List.take])
    v2_auto_steps
    rw [hK426]; clear hK426; iIntros [[[hK426 hheap] hnest] h1896_400]; rw [hv8]
    iCombine h1408 h1416 h1424 h1432 as h1408_raw
    have h1408_m := arm46_merge_4u64 (c.a0 + 1408#64) dPtr dLen d8 d16 dSrc32 hsrc32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1408_m
    iDestruct (h1408_m) with [h1408_raw] as h1408P
    iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hoptD
    have hr := repack_optPolyDec_some m.Block (c.a0 + 1400#64) d (BitVec.ofNat 64 capD) dSrc32 (add_ofNat_bound hab0 (by decide)) hd32
    dsimp only [ptsToU64] at hr; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iDestruct (hr) with [h1400 h1408P hoptD] as hdec1400
    conv => arg -1; pattern (spqrStatesFromPb_ir_426.ops.drop 12); dsimp only [spqrStatesFromPb_ir_426, List.drop]
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1400#64) (pbToProtoPolyDecoder d) decRes pa sa) with [#hctx] as #hcallDec
    wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896_400 hdec1400 hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hdecRes, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpa_ge, hsa_ge⟩
      iFrame!
    iIntros ⟨%pa1, %sa1, %hpa1, hdecOut, h1400_40, hheap⟩
    iDestruct hK426 as [[[[[[[[[[[[[[[[[[[hsretU hpbAll] hrkC] hmkC] hhdrB] hg0] h120] h128] hg136] h144] hg152] h168] hg176] h216] hg224] h240] hg248a] hg1440] hg2296] ha1]
    v2_merge_uo [hg248a h1400_40 hg1440], c.a0, 248, [1152, 40, 456] => hg248_all
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]; iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64]
      wp_steps; v2_term spqrStatesFromPb_ir_426; wp_br_t
      wp_block_hi; dsimp only [spqrStatesFromPb_ir_455]; wp_steps
      v2_forget64 h120, (c.a0 + 120#64) => u120; v2_forget64 h128, (c.a0 + 128#64) => u128; v2_forget64 h240, (c.a0 + 240#64) => u240
      have herr_un := polyDecOut_err_to_uninit (c.a0 + 1896#64) errP
      dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] at herr_un ⊢
      iCombine herrB herrRest as herrBR; iCombine hneg1 herrBR as herrAll
      iMod (herr_un) with [herrAll] as u1896_400
      v2_merge_u [hg0 u120 u128 hg136], c.a0, [120, 8, 8, 8] => hg0_144
      v2_merge_uo [hg224 u240 hg248_all u1896_400 hg2296], c.a0, 224, [16, 8, 1648, 400, 16] => hg224_all
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      iMod (reclaim_clonedVecBuf m dstRk a.rootKey) with [hrkC] as [%hrkP hrkD]
      iCombine hsretU hpbAll hmkC hhdrB hg0_144 h144 hg152 h168 hg176 h216 hg224_all ha1 as hK; v2_hide hK => K, hKeq
      by_cases hc : a.rootKey.length = 0
      · iDestruct (ite_emp_eq_zero hc) with [hrkD] as _; rw [hc]; wp_br_f
        wp_block_hi; dsimp only [spqrStatesFromPb_ir_456]; wp_steps; wp_jump
        rw [hKeq]; iDestruct hK as [[[[[[[[[[[hsretU hpbAll] hmkC] hhdrB] hg0_144] h144] hg152] h168] hg176] h216] hg224_all] ha1]
        iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1 herr_pb (by omega) (by omega) vhdr); v2_frame!
      · iDestruct (ite_emp_ne_zero hc) with [hrkD] as [hu hblk]
        wp_br_true (ofNat64_bne_zero_true hrkP.2.2 hc)
        rw [hbfi]; wp_block_hi; dsimp only [spqrStatesFromPb_ir_446]; wp_steps
        v2_dealloc hctx, c.deps, dstRk, a.rootKey.length, pa1, sa1, hu, hblk, hheap, hrkP.1; wp_steps; wp_jump
        rw [hKeq]; iDestruct hK as [[[[[[[[[[[hsretU hpbAll] hmkC] hhdrB] hg0_144] h144] hg152] h168] hg176] h216] hg224_all] ha1]
        iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1 herr_pb (by omega) (by omega) vhdr); v2_frame!
    | ok dec =>
      iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      wp_steps; v2_term spqrStatesFromPb_ir_426; wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      simp only [Nat.reduceAdd]
      have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hm; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
      iCombine hptsP hdoneP as hdec_t1; iCombine hmidP hdec_t1 as hdec_t2; iCombine hcap0P hdec_t2 as hdec400_raw
      iDestruct (hm) with [hdec400_raw] as hdec400
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
            { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [hbfi]
      iApply (arm6_ok_427 c ptrHdr dstRk dstMk a u capHdr dec cap0 mid376 wDone pa1 sa1 hres_pb vhdr hmid_len hwDone (by omega) (by omega))
      v2_frame!

private theorem arm6_b420_free (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dstRk dstMk dCap : BitVec 64) (v8_2 : BitVec 128)
    (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (hd32 : dSrc32.length = 32) (hv8_2 : v8_2.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0)
    (hpa2_ge : optDecPhys c.deps v.receivingEk ≤ pa2) (hsa2_ge : optDecSlots c.deps v.receivingEk ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optDecPhys c.deps v.receivingEk)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base pa2 sa2 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr ∗
      OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 bHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 cHdr) ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗
      U0 c.a0 248 2064 ∗ ptsTo c.a1 .full (leBytes64 dstRk)) ⊢
      c.wp 420 [.i64 (BitVec.ofNat 64 cRk), .i64 (BitVec.ofNat 64 cMk), .i64 bRk,
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 bMk, .i64 dCap,
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 v8_2, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length)] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkC hmkC hrkB hmkB hhdrB hdecH hg0 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_420]; rw [alloca1_sub8_eq]; wp_steps
  v2_forget64 ha1, c.a1 => ha1u
  iCombine hsretU hpbAll hrkC hmkC hhdrB hdecH hg0 h120 h128 hg136 h144 hg152 h168 hg176 h216 hg224 hg248 ha1u as hK
  v2_hide hK => K, hKeq
  have hB424 : ∀ (v8_4 : BitVec 128), v8_4.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0 →
      (ctx ∗ K ∗ m.Heap pa2 sa2 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length)) ⊢
      c.wp 424 [.i64 dstRk, .i64 (dstRk >>> 8), .i64 dCap, .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .v128 v8_4, .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length)] := by
    intro v8_4 hv8_4; v2_unfold; iStart as [#hctx hK hheap h240]
    wp_steps; dsimp only [spqrStatesFromPb_ir_424]
    wp_br_false (addPState_eq_false_of_lt63 (by have := vrk.hle; have := vrk.hc63; omega))
    have hdecOk' : match v.receivingEk with
        | none => True
        | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
            leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++ leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
            leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++ leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
      cases hdc : v.receivingEk with
      | none => trivial
      | some d => simp only [hdc] at hdecOk; exact ⟨hdecOk, hd32, arm46_src32_eq dSrc32 hd32⟩
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[hsretU hpbAll] hrkC] hmkC] hhdrB] hdecH] hg0] h120] h128] hg136] h144] hg152] h168] hg176] h216] hg224] hg248] ha1u]
    iApply (arm6_b425_dec c v u a bHdr dstRk dstMk dCap _ _ _ _ v8_4 cHdr dSrc32 pa2 sa2 hpb huc_c hhdr64 hau vhdr hv8_4 hpa2_ge hsa2_ge hpa2_sub hsa2_sub hdecOk')
    v2_frame!
  have hB422 : ∀ (v8_3 : BitVec 128), v8_3.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0 →
      (ctx ∗ K ∗ m.Heap pa2 sa2 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ IteBuf m bMk a.macKey cMk) ⊢
      c.wp 422 [.i64 dstRk, .i64 (BitVec.ofNat 64 cMk), .i64 bMk, .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 dCap, .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 v8_3, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length)] := by
    intro v8_3 hv8_3; v2_unfold; iStart as [#hctx hK hheap h240 hmkB]
    wp_steps; dsimp only [spqrStatesFromPb_ir_422]
    v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap, spqrStatesFromPb_ir_423 =>
      (iApply (hB424 _ ?_); · v2_unfold; iFrame [hK]; v2_frame!
       (try rw [fmov_roundtrip_trunc64]); exact hv8_3)
  v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap, spqrStatesFromPb_ir_421 =>
    (iApply (hB422 _ ?_); · v2_unfold; iFrame [hK]; v2_frame!
     (try rw [fmov_roundtrip_trunc64]); exact hv8_2)

private theorem arm6_b385_clone_mk (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dstRk dCap : BitVec 64) (v8_1 : BitVec 128) (cHdr cRk cMk : Nat)
    (dSrc32 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (hd32 : dSrc32.length = 32) (hv8_1 : v8_1.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0)
    (hpa1_ge : optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingEk ≤ pa1)
    (hsa1_ge : optAllocSlotsCost a.macKey.length + optDecSlots c.deps v.receivingEk ≤ sa1)
    (hpa1_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - (optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingEk))
    (hsa1_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - (optAllocSlotsCost a.macKey.length + optDecSlots c.deps v.receivingEk))
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base pa1 sa1 ∗ ClonedVecBuf m dstRk a.rootKey ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 bHdr ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 cHdr) ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗ ptsTo c.a1 .full (leBytes64 dstRk)) ⊢
    c.wp 385 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
      .i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 (BitVec.ofNat 64 cMk), .i64 bRk, .i64 dCap,
      .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
      .v128 v8_1, .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkC hrkB hmkB hhdrB hdecH hg0 h120 h128 hg136 h144 hg152 h168u hg176 h216 hg224a h232u h240 hg248 ha1]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingEk := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hmk_leMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun hnz =>
    req_le_max_of_phys_avail (by simp only [hnz, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).2) id)
  v2_merge_uo [hg224a h232u], c.a0, 224, [8, 8] => hg224
  wp_steps; dsimp only [spqrStatesFromPb_ir_385]
  iCombine hsretU hpbAll hrkC hrkB hhdrB hdecH hg0 h120 h128 hg136 h144 hg152 hg176 h216 hg224 h240 hg248 ha1 as hK
  v2_hide hK => K, hKeq
  have h420 : ∀ (dstMk : BitVec 64) (v8_2 : BitVec 128), v8_2.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0 →
      (ctx ∗ K ∗ m.Heap (pa1 - optAllocPhysCost a.macKey.length) (sa1 - optAllocSlotsCost a.macKey.length) ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bMk a.macKey cMk ∗ W0 c.a0 168 dstMk) ⊢
      c.wp 420 [.i64 (BitVec.ofNat 64 cRk), .i64 (BitVec.ofNat 64 cMk), .i64 bRk,
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 bMk, .i64 dCap,
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 v8_2, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length)] := by
    intro dstMk v8_2 hv8_2; v2_unfold; iStart as [#hctx hK hheap hmkC hmkB h168]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[hsretU hpbAll] hrkC] hrkB] hhdrB] hdecH] hg0] h120] h128] hg136] h144] hg152] hg176] h216] hg224] h240] hg248] ha1]
    iApply (arm6_b420_free c v u a bHdr bRk bMk dstRk dstMk dCap v8_2 cHdr cRk cMk dSrc32
      (pa1 - optAllocPhysCost a.macKey.length) (sa1 - optAllocSlotsCost a.macKey.length)
      hpb huc_c hhdr64 hau vhdr vrk vmk hd32 hv8_2 (by omega) (by omega) (by omega) (by omega) hdecOk)
    v2_frame!
  have hCont (dstMk : BitVec 64) := fun (v8_2 : BitVec 128) (hv : v8_2.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0) => h420 dstMk v8_2 hv
  by_cases hmk0 : a.macKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hmk0); wp_steps; dsimp only [spqrStatesFromPb_ir_419]; wp_jump
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    iDestruct (clonedVecBuf_empty m a.macKey hmk0) as hmkC
    have h420' := hCont 1#64 v8_1 hv8_1
    rw [show optAllocPhysCost a.macKey.length = 0 by simp [optAllocPhysCost, hmk0],
        show optAllocSlotsCost a.macKey.length = 0 by simp [optAllocSlotsCost, hmk0], Nat.sub_zero, Nat.sub_zero] at h420'
    iApply (h420'); v2_unfold; iFrame [hK]; v2_frame!
  · wp_br_false (ofNat64_beq_zero_false (by have := vmk.hle; have := vmk.hc63; omega) hmk0)
    have hmk63 : a.macKey.length < 2 ^ 63 := by have := vmk.hle; have := vmk.hc63; omega
    have hmkNe : cMk ≠ 0 := by have := vmk.hle; omega
    have hreq : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hpa1_m : optAllocPhysCost a.macKey.length = mallocPhysCost a.macKey.length := by simp [optAllocPhysCost, hmk0]
    have hsa1_m : optAllocSlotsCost a.macKey.length = mallocSlotsCost a.macKey.length := by simp [optAllocSlotsCost, hmk0]
    wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, pa1, sa1, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; exact hmk_leMax hmk0, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
       by rw [hreq, ← hpa1_m]; omega, by rw [hreq, ← hsa1_m]; omega⟩
    iIntros %dstMk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_386]
    have hfl : (dstMk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m bMk a.macKey cMk hmkNe) with [hmkB] as [hmkSrc [hmkTail hmkSrcBlk]]
    wp_steps; v2_memcpy hctx, c.deps, a.macKey, hdstU, hmkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vmk.hle; have := vmk.hbnd; omega)
    iIntros %_mc [hdstBs [hmkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_387]; wp_jump
    iDestruct (clonedVecBuf_nonempty m dstMk a.macKey hmk0 hretP.1 hretP.2.2.2 hmk63) with [hdstBs hdstBlk] as hmkC
    iDestruct (iteBuf_close_ne m bMk a.macKey cMk hmkNe) with [hmkSrc hmkTail hmkSrcBlk] as hmkB
    rw [← hpa1_m, ← hsa1_m]
    iApply (h420 dstMk _ ?_)
    · v2_unfold; iFrame [hK]; v2_frame!
    · rw [fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, hv8_1]

private theorem arm6_b133_clone (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dCap : BitVec 64) (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (hd32 : dSrc32.length = 32)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
      ptsToUninit c.a1 8) ⊢
      c.wp 133 [.i64 u.epoch, .i64 bHdr, .i64 (BitVec.ofNat 64 cHdr), .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 (BitVec.ofNat 64 a.macKey.length), .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 bRk, .i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 (BitVec.ofNat 64 cMk), .i64 dCap,
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkB hmkB hhdrB hdecH hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_133]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingEk := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optDecSlots c.deps v.receivingEk := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  have hv8_0 : (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)).truncate 64 =
      word64OfBytesLE (readSlice dSrc32 16 8) 0 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  iCombine hsretU hpbAll hmkB hhdrB hdecH hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h240u hg248 as hK
  v2_hide hK => K, hKeq
  by_cases hrk0 : a.rootKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hrk0); wp_steps; dsimp only [spqrStatesFromPb_ir_384]; rw [alloca1_sub8_eq]; wp_steps; wp_jump
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.zero_add] at hpn_eq hsn_eq
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[hsretU hpbAll] hmkB] hhdrB] hdecH] hg0] h120u] h128] hg136] h144u] hg152] h168u] hg176] h216u] hg224a] h240u] hg248]
    iDestruct (clonedVecBuf_empty m a.rootKey hrk0) as hrkC
    have h385 := arm6_b385_clone_mk c v u a bHdr bRk bMk 1#64 dCap _ cHdr cRk cMk dSrc32 c.physAvail c.slotsAvail
      hpb hmax hpa_ge huc_c hhdr64 hau vhdr vrk vmk hd32 hv8_0
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega) hdecOk
    iApply (h385); v2_frame!
  · wp_br_false (ofNat64_beq_zero_false (by have := vrk.hle; have := vrk.hc63; omega) hrk0)
    have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
    have hrkNe : cRk ≠ 0 := by have := vrk.hle; omega
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte] at hpn_eq hsn_eq
    have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ :=
      req_le_max_of_phys_avail (by omega : mallocPhysCost a.rootKey.length ≤ c.physAvail)
        (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).1) id)
    have hreq : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, c.physAvail, c.slotsAvail, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; omega, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega, by rw [hreq]; omega, by rw [hreq]; omega⟩
    iIntros %dstRk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_134]
    have hfl : (dstRk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m bRk a.rootKey cRk hrkNe) with [hrkB] as [hrkSrc [hrkTail hrkSrcBlk]]
    wp_steps; rw [alloca1_sub8_eq]; wp_steps
    v2_memcpy hctx, c.deps, a.rootKey, hdstU, hrkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vrk.hle; have := vrk.hbnd; omega)
    iIntros %_mc [hdstBs [hrkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_135]; wp_jump
    v2_forget64 h232u, (c.a0 + 232#64) => h232u'
    iDestruct (clonedVecBuf_nonempty m dstRk a.rootKey hrk0 hretP.1 hretP.2.2.2 hrk63) with [hdstBs hdstBlk] as hrkC
    iDestruct (iteBuf_close_ne m bRk a.rootKey cRk hrkNe) with [hrkSrc hrkTail hrkSrcBlk] as hrkB
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[hsretU hpbAll] hmkB] hhdrB] hdecH] hg0] h120u] h128] hg136] h144u] hg152] h168u] hg176] h216u] hg224a] h240u] hg248]
    iApply (arm6_b385_clone_mk c v u a bHdr bRk bMk dstRk dCap _ cHdr cRk cMk dSrc32
      (c.physAvail - mallocPhysCost a.rootKey.length) (c.slotsAvail - mallocSlotsCost a.rootKey.length)
      hpb hmax hpa_ge huc_c hhdr64 hau vhdr vrk vmk hd32
      (by rw [fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, hv8_0])
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega) hdecOk)
    v2_frame!

private abbrev Arm6UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.HeaderReceived)
    (u80 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice u80 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cHdr : Nat) (bHdr : BitVec 64),
      VecProps bHdr u.hdr cHdr ∧
      word64OfBytesLE (readSlice u80 0 8) 0 = BitVec.ofNat 64 cHdr ∧
      word64OfBytesLE (readSlice u80 8 8) 0 = bHdr ∧
      word64OfBytesLE (readSlice u80 16 8) 0 = BitVec.ofNat 64 u.hdr.length ∧
      word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice u80 24 8) 0 = vecNoneNicheWord ∧ ucHeap = IteBuf m bHdr u.hdr cHdr
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice u80 24 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice u80 32 8) 0 = bRk ∧
           word64OfBytesLE (readSlice u80 40 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
           word64OfBytesLE (readSlice u80 48 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice u80 56 8) 0 = bMk ∧
           word64OfBytesLE (readSlice u80 64 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
           ucHeap = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr))

omit [SepPersistent ctx] in
private theorem arm6_flatten_uc (v : V1State.Chunked.HeaderReceived) :
    OptUnchunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u80 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u80.length = 80 ∧ Arm6UcSpec m v u80 ucHeap⌝ ∗ ptsTo (c.pbPtr + 8#64) .full u80 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn]; iStart as ⟨%t72, %ht, hn, htP⟩
    iExists (leBytes64 vecNoneNicheWord ++ t72); iExists emp
    iSplitL []
    · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc]; exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 72) (leBytes64 vecNoneNicheWord) t72 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      iCombine hn htP as hall; rw [hm]; iFrame!
  | some u =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
    iStart as [%_huB [hhdr [hauth hepoch]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.hdr) with [hhdr] as ⟨%hdr24, %cHdr, %bHdr, %hhP, hhdrP, hhdrB⟩
    iDestruct (v2_flatten_optAuth48 m (c.pbPtr + 32#64) u.auth) with [hauth] as ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hhP with ⟨hhdr24, vhdr, _, hh0, hh8, hh16⟩; rcases haP with ⟨ha48, haSpec⟩
    set u80 := hdr24 ++ a48 ++ leBytes64 u.epoch
    have hu80 : u80.length = 80 := by simp [u80, hhdr24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full hdr24 ∗ ptsTo (c.pbPtr + 32#64) .full a48 ∗
        ptsTo (c.pbPtr + 80#64) .full (leBytes64 u.epoch)) = ptsTo (c.pbPtr + 8#64) .full u80 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 80) (n1 := 48) (n2 := 8) a48 _ ha48 (leBytes64_length _),
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 56) hdr24 _ hhdr24 (by simp [ha48])]
      simp only [u80, List.append_assoc]
    have hh_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u80 o 8 = readSlice hdr24 o 8 := by
      dsimp only [u80]; rw [List.append_assoc, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice u80 (24 + o) 8 = readSlice a48 o 8 := by
      dsimp only [u80]; rw [readSlice_append_left (by simp [hhdr24, ha48]; omega), readSlice_append_right (by omega), hhdr24, show 24 + o - 24 = o by omega]
    have hep : word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch := by
      dsimp only [u80]; rw [word64_readSlice_append_right (by simp [hhdr24, ha48]), show (hdr24 ++ a48).length = 72 by simp [hhdr24, ha48], Nat.sub_self]
      exact word64_readSlice_leBytes64_exact _
    iCombine hhdrP haP hepoch as hall; simp only [sepConj_assoc]; rw [hmerg]
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw24, rfl⟩
      iExists u80; iExists (IteBuf m bHdr u.hdr cHdr); iSplitL []
      · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        exact ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0, by rw [hh_r 8 (by decide)]; exact hh8,
          by rw [hh_r 16 (by decide)]; exact hh16, hep, by rw [ha_r 0 (by decide)]; exact hw24, rfl⟩
      · iFrame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
      iExists u80; iExists (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr)
      iSplitL []
      · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        exact ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0, by rw [hh_r 8 (by decide)]; exact hh8,
          by rw [hh_r 16 (by decide)]; exact hh16, hep, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 16 (by decide)]; exact hrl, by rw [ha_r 24 (by decide)]; exact hmc,
          by rw [ha_r 32 (by decide)]; exact hmb, by rw [ha_r 40 (by decide)]; exact hml, rfl⟩
      · iFrame!

private theorem arm6_b212_err (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (bHdr dCap x24' x28' : BitVec 64) (v8' : BitVec 128) (cHdr : Nat) (dSrc32 : List (BitVec 8))
    (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vhdr : VecProps bHdr u.hdr cHdr) (hd32 : dSrc32.length = 32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 212 [.i64 (BitVec.ofNat 64 cHdr), .i64 bHdr, .i64 x24', .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 dCap, .i64 c.sretPtr, .i64 x28', .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .v128 v8'] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hhdrB hdecH hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248 ha1]
  have hpack_sd : ∀ (x28'' : BitVec 64), Arm6ErrPack c.sretPtr (Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 0#32) x24' 56 55) x28'' .stateDecode :=
    fun x28'' wf8 => pack_err_3u64_sd_p c.sretPtr _ wf8 x28'' c.hsret (by simpa using bfi_zero_trunc8_v2 x24')
  iMod (iteBuf_to_uninit m bHdr u.hdr cHdr vhdr) with [hhdrB] as hhdrD
  v2_forget64 h128, (c.a0 + 128#64) => h128u
  wp_steps; dsimp only [spqrStatesFromPb_ir_212]
  by_cases hc : cHdr = 0
  · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
    wp_steps; dsimp only [spqrStatesFromPb_ir_303]; wp_jump
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_433]; wp_steps; wp_jump
    v2_merge_u [hg0 h120u h128u hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248], c.a0, [120, 8, 8, 8, 8, 16, 8, 40, 8, 8, 8, 8, 2064] => ha0
    iApply (arm6_err_434 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _)); v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
    iCombine hsretU hpbAll hdecH hg0 h120u h128u hg136 hg152 h168u hg176 hg224a h232u hg248 ha1 as hK; v2_hide hK => K, hKeq
    wp_steps; dsimp only [spqrStatesFromPb_ir_213]; wp_jump
    wp_steps; v2_dealloc hctx, c.deps, bHdr, cHdr, c.physAvail, c.slotsAvail, hu, hblk, hheap, vhdr.hne
    wp_steps; dsimp only [spqrStatesFromPb_ir_423]; wp_jump
    wp_steps; dsimp only [spqrStatesFromPb_ir_424]; wp_br_t
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_433]; wp_steps; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[hsretU hpbAll] hdecH] hg0] h120u] h128u] hg136] hg152] h168u] hg176] hg224a] h232u] hg248] ha1]
    v2_forget64 h144u, (c.a0 + 144#64) => u144; v2_forget64 h216u, (c.a0 + 216#64) => u216; v2_forget64 h240u, (c.a0 + 240#64) => u240
    v2_merge_u [hg0 h120u h128u hg136 u144 hg152 h168u hg176 u216 hg224a h232u u240 hg248], c.a0, [120, 8, 8, 8, 8, 16, 8, 40, 8, 8, 8, 8, 2064] => ha0
    iApply (arm6_err_434 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _)); v2_frame!

private theorem arm6_b207_err (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (bHdr dCap : BitVec 64) (cHdr : Nat) (u80 dSrc32 : List (BitVec 8)) (ucHeap : SepProp)
    (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vhdr : VecProps bHdr u.hdr cHdr) (hd32 : dSrc32.length = 32)
    (hauSpec : match u.auth with
      | none => word64OfBytesLE (readSlice u80 24 8) 0 = vecNoneNicheWord ∧ ucHeap = IteBuf m bHdr u.hdr cHdr
      | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
          VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
          word64OfBytesLE (readSlice u80 24 8) 0 = BitVec.ofNat 64 cRk ∧
          word64OfBytesLE (readSlice u80 32 8) 0 = bRk ∧
          word64OfBytesLE (readSlice u80 40 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
          word64OfBytesLE (readSlice u80 48 8) 0 = BitVec.ofNat 64 cMk ∧
          word64OfBytesLE (readSlice u80 56 8) 0 = bMk ∧
          word64OfBytesLE (readSlice u80 64 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
          ucHeap = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr)) :
    (c.base c.physAvail c.slotsAvail ∗ ucHeap ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 207 [.i64 (word64OfBytesLE (readSlice u80 24 8) 0), .i64 (BitVec.ofNat 64 cHdr), .i64 bHdr,
        .i64 (word64OfBytesLE (readSlice u80 48 8) 0), .i64 (word64OfBytesLE (readSlice u80 32 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 (word64OfBytesLE (readSlice u80 56 8) 0),
        .i64 dCap, .i64 c.sretPtr, .i64 c.pbPtr, .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0))] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hucH hdecH hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248 ha1]
  iCombine hsretU hpbAll hdecH hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248 ha1 as hK
  v2_hide hK => K, hKeq
  wp_steps; dsimp only [spqrStatesFromPb_ir_207]
  cases hau : u.auth with
  | none =>
    simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[hsretU hpbAll] hdecH] hg0] h120u] h128] hg136] h144u] hg152] h168u] hg176] h216u] hg224a] h232u] h240u] hg248] ha1]
    iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32); v2_frame!
  | some a =>
    simp only [hau] at hauSpec
    rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
    rw [hw24, hw32, hw48, hw56]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
    iDestruct hucH as [hrkB [hmkB hhdrB]]
    have hB210 : ∀ (x24' x28' : BitVec 64) (v8' : BitVec 128),
        (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr) ⊢
        c.wp 210 [.i64 (BitVec.ofNat 64 cMk), .i64 (BitVec.ofNat 64 cHdr), .i64 bHdr, .i64 bMk,
          .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 x24', .i64 dCap, .i64 c.sretPtr,
          .i64 x28', .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .v128 v8'] := by
      intro x24' x28' v8'; iStart as [#hctx hK hheap hmkB hhdrB]
      wp_steps; dsimp only [spqrStatesFromPb_ir_210]
      v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap, spqrStatesFromPb_ir_211 =>
        (rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[hsretU hpbAll] hdecH] hg0] h120u] h128] hg136] h144u] hg152] h168u] hg176] h216u] hg224a] h232u] h240u] hg248] ha1]
         iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32); v2_frame!)
    wp_steps; dsimp only [spqrStatesFromPb_ir_208]
    v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap, spqrStatesFromPb_ir_209 =>
      (iApply (hB210 _ _ _); iFrame [hK]; v2_frame!)

private theorem arm6_b130_check (v : V1State.Chunked.HeaderReceived)
    (u80 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hd32 : dSrc32.length = 32) (hucSpec : Arm6UcSpec m v u80 ucHeap)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base c.physAvail c.slotsAvail ∗ ucHeap ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 130 [.i64 (word64OfBytesLE (readSlice u80 0 8) 0), .i64 (word64OfBytesLE (readSlice u80 16 8) 0),
        .i64 dCap, .i64 (word64OfBytesLE (readSlice u80 24 8) 0), .i64 c.sretPtr, .i64 c.pbPtr,
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (word64OfBytesLE (readSlice u80 72 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 8 8) 0), .i64 (word64OfBytesLE (readSlice u80 40 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 (word64OfBytesLE (readSlice u80 48 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 32 8) 0), .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 64 8) 0), .i64 (word64OfBytesLE (readSlice u80 56 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0))] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hucH hdecH ha0 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_130]; dsimp only [Arm6UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_199]; wp_jump
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hdec_c : v.receivingEk with
      | none => simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some d => simp only [hdec_c] at hdecOk; simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm6_err_434 c dCap _ _ 0#64 _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) (by cases v.receivingEk <;> simp [hd32]) (fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl))
    v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, hw16, hw72, hauSpec⟩
    rw [hw0, hw8, hw16, hw72]; wp_br_false (addPState_eq_false_of_lt63 vhdr.hc63)
    v2_split_u ha0, c.a0, [120, 8, 8, 8, 8, 16, 8, 40, 8, 8, 8, 8, 2064] =>
      [hg0 [h120u [h128u [hg136 [h144u [hg152 [h168u [hg176 [h216u [hg224a [h232u [h240u hg248]]]]]]]]]]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_131]
    by_cases hhdr64 : u.hdr.length = 64
    · rw [hhdr64]; wp_br_f
      wp_steps; dsimp only [spqrStatesFromPb_ir_132]
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          cases hdec_c : v.receivingEk with
          | none => simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          | some d => simp only [hdec_c] at hdecOk; simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
        iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32); rw [hhdr64]; v2_frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, hw40, hw48, hw56, hw64, rfl⟩
        rw [hw24, hw32, hw40, hw48, hw56, hw64]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        iDestruct hucH as [hrkB [hmkB hhdrB]]
        iApply (arm6_b133_clone c v u a bHdr bRk bMk dCap cHdr cRk cMk dSrc32 hpb hmax hpa_ge hsa_ge huc_c hhdr64 hau vhdr vrk vmk hd32 hdecOk)
        rw [hhdr64]; v2_frame!
    · have hne_bv : BitVec.ofNat 64 u.hdr.length ≠ 64#64 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
        have := vhdr.hle; have := vhdr.hc63; omega
      wp_br_true (subPState64_ne_true_of_ne hne_bv)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hdec_c : v.receivingEk with
        | none => simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        | some d => simp only [hdec_c] at hdecOk; simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb, hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm6_b207_err c v u bHdr dCap cHdr u80 dSrc32 ucHeap herr_pb vhdr hd32 hauSpec); v2_frame!

end Arm6

/-- Top-level V2 theorem for Arm 6 (`HeaderReceived`, entry block `B63`). -/
theorem wp_arm6_headerReceived {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.HeaderReceived)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x80#64) 0x60 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 63 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedHeaderReceivedPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hdecOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0x58#64) v.receivingEk) with [hdecOwn] as ⟨%dCap, %dSrc32, %hd32P, hdCapP, hdSrcP, hdecH⟩
  have hd32 : dSrc32.length = 32 := hd32P.2; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (arm6_flatten_uc c v) with [hucOwn] as ⟨%u80, %ucHeap, %hu80P, hu80P_pts, hucH⟩
  rcases hu80P with ⟨hu80_len, hucSpec⟩
  set pb120 := u80 ++ leBytes64 dCap ++ dSrc32
  have hpb120_len : pb120.length = 120 := by simp [pb120, hu80_len, hd32]
  have hpb120_m : (ptsTo (pbPtr + 8#64) .full u80 ∗ ptsTo (pbPtr + 0x58#64) .full (leBytes64 dCap) ∗ ptsTo (pbPtr + 0x60#64) .full dSrc32) =
      ptsTo (pbPtr + 8#64) .full pb120 := by
    rw [merge_pts_off (base := pbPtr) (o1 := 0x58) (o2 := 0x60) (n1 := 8) (n2 := 32) (leBytes64 dCap) dSrc32 (leBytes64_length _) hd32,
      merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x58) (n1 := 80) (n2 := 40) u80 _ hu80_len (by simp [hd32])]
    simp only [pb120, List.append_assoc]
  dsimp only [ptsToU64]; iCombine hu80P_pts hdCapP hdSrcP as hpb120P; simp only [sepConj_assoc]; rw [hpb120_m]
  iCombine hsretU hpb0 hpbHi hheap hucH hdecH ha0 ha1 as hK63
  v2_block spqrStatesFromPb_ir_63
  iApply (wpOps_frame_opaque); iFrame [hK63]; iIntros %K63 %hK63
  v2_auto_steps
  rw [hK63]; clear hK63; iIntros hK63; iDestruct hK63 as [[[[[[[hsretU hpb0] hpbHi] hheap] hucH] hdecH] ha0] ha1]
  have hru (o : Nat) (ho : o + 8 ≤ 80) : word64OfBytesLE (readSlice pb120 o 8) 0 = word64OfBytesLE (readSlice u80 o 8) 0 := by
    dsimp only [pb120]; rw [List.append_assoc, word64_readSlice_append_left (by omega)]
  have hrdCap : word64OfBytesLE (readSlice pb120 80 8) 0 = dCap := by
    dsimp only [pb120]; rw [word64_readSlice_append_left (by simp [hu80_len]), word64_readSlice_append_right (by omega), hu80_len, Nat.sub_self, show readSlice (leBytes64 dCap) 0 8 = leBytes64 dCap by unfold readSlice; simp, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hrd (o : Nat) (ho : o + 8 ≤ 32) : word64OfBytesLE (readSlice pb120 (88 + o) 8) 0 = word64OfBytesLE (readSlice dSrc32 o 8) 0 := by
    dsimp only [pb120]; rw [word64_readSlice_append_right (by simp [hu80_len]), show (u80 ++ leBytes64 dCap).length = 88 by simp [hu80_len], show 88 + o - 88 = o by omega]
  v2_term spqrStatesFromPb_ir_63
  rw [hrdCap, hru 0 (by decide), hru 8 (by decide), hru 16 (by decide), hru 24 (by decide),
    hru 32 (by decide), hru 40 (by decide), hru 48 (by decide), hru 56 (by decide),
    hru 64 (by decide), hru 72 (by decide), hrd 0 (by decide), hrd 8 (by decide), hrd 16 (by decide), hrd 24 (by decide)]
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_forget hpb120P, (pbPtr + 8#64), hpb120_len => hpb120u
    v2_merge_u [hpb0 hpb120u hpbHi], pbPtr, [8, 120, 0x60] => hpbAll
    iApply (arm6_b130_check c v u80 dSrc32 vecNoneNicheWord ucHeap hpb hmax hpa_ge hsa_ge hd32 hucSpec (by simp [hdec_c]))
    v2_frame!; simp only [OptDecHeap, hdec_c]; iPureIntro; trivial
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, hd16, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    wp_block; dsimp only [spqrStatesFromPb_ir_64]; wp_steps
    v2_load_s hpb120P, pbPtr + 8#64, pb120, 104
    v2_forget hpb120P, (pbPtr + 8#64), hpb120_len => hpb120u
    v2_merge_u [hpb0 hpb120u hpbHi], pbPtr, [8, 120, 0x60] => hpbAll
    have hpts_ld : word32OfBytesLE (readSlice pb120 104 4) 0 = d.ptsNeeded := by
      have h4 : readSlice pb120 104 4 = leBytes32 d.ptsNeeded := by
        dsimp only [pb120]; unfold readSlice
        rw [List.drop_append, List.drop_of_length_le (by simp [hu80_len]),
          show (u80 ++ leBytes64 (BitVec.ofNat 64 capD)).length = 88 by simp [hu80_len], show 104 - 88 = 16 from rfl, List.nil_append]
        exact hd16
      rw [h4]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    by_cases h240 : d.ptsNeeded = 0x240#32
    · rw [hpts_ld, h240]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hdecO
      iApply (arm6_b130_check c v u80 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpb hmax hpa_ge hsa_ge hd32 hucSpec (by simp [hdec_c, h240]))
      rw [hdec_c]; v2_frame!
    · rw [hpts_ld]; wp_br_false (subPState32_eq_false h240)
      dsimp only [Arm6UcSpec] at hucSpec
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        have h240_nat : d.ptsNeeded.toNat ≠ 576 := fun h => h240 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, h240_nat, ENCAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      have hpack_md : ∀ (x28' : BitVec 64), Arm6ErrPack sretPtr 2#64 x28' .msgDecode :=
        fun x28' wf8 => pack_err_3u64_md_p sretPtr 2#64 wf8 x28' hsret rfl
      iCombine hsretU hpbAll ha0 ha1 hnest as hK; v2_hide hK => K, hKeq
      have hB164 : ∀ (x28' : BitVec 64), (ctx ∗ K ∗ m.Heap physAvail slotsAvail) ⊢
          c.wp 164 [.i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
            .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 sretPtr, .i64 x28'] := by
        intro x28'; iStart as [#hctx hK hheap]
        wp_steps; dsimp only [spqrStatesFromPb_ir_164]; wp_jump
        rw [hd0, hd8, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        rw [hKeq]; iDestruct hK as [[[[hsretU hpbAll] ha0] ha1] hnest]
        iApply (arm6_drop_pts_435 c d capD bufD 2#64 x28' .msgDecode physAvail slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) hleD hc59 hneD (hpack_md x28'))
        v2_frame!
      wp_steps; dsimp only [spqrStatesFromPb_ir_65]
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
        iApply (hB164 _); iFrame [hK]; v2_frame!
      | some u =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, _, _, hauSpec⟩
        rw [hw0, hw8]; wp_br_false (addPState_eq_false_of_lt63 vhdr.hc63)
        have hB71 : ∀ (x28' : BitVec 64), (ctx ∗ K ∗ m.Heap physAvail slotsAvail ∗ IteBuf m bHdr u.hdr cHdr) ⊢
            c.wp 71 [.i64 (BitVec.ofNat 64 cHdr), .i64 bHdr, .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
              .i64 (BitVec.ofNat 64 capD), .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 sretPtr, .i64 x28'] := by
          intro x28'; iStart as [#hctx hK hheap hhdrB]
          iMod (iteBuf_to_uninit m bHdr u.hdr cHdr vhdr) with [hhdrB] as hhdrD
          wp_steps; dsimp only [spqrStatesFromPb_ir_71]
          by_cases hc : cHdr = 0
          · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
            iApply (hB164 _); iFrame [hK]; v2_frame!
          · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
            wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
            wp_steps; v2_dealloc hctx, deps, bHdr, cHdr, physAvail, slotsAvail, hu, hblk, hheap, vhdr.hne
            wp_steps; dsimp only [spqrStatesFromPb_ir_72]; wp_jump
            rw [hd0, hd8, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
            rw [hKeq]; iDestruct hK as [[[[hsretU hpbAll] ha0] ha1] hnest]
            iApply (arm6_drop_pts_435 c d capD bufD 2#64 x28' .msgDecode physAvail slotsAvail herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) hleD hc59 hneD (hpack_md x28'))
            v2_frame!
        wp_steps; dsimp only [spqrStatesFromPb_ir_66]
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
          iApply (hB71 _); iFrame [hK]; v2_frame!
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
          rw [hw24, hw32, hw48, hw56]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
          iDestruct hucH as [hrkB [hmkB hhdrB]]
          have hB69 : ∀ (x28' : BitVec 64), (ctx ∗ K ∗ m.Heap physAvail slotsAvail ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr) ⊢
              c.wp 69 [.i64 (BitVec.ofNat 64 cMk), .i64 (BitVec.ofNat 64 cHdr), .i64 bHdr, .i64 bMk,
                .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
                .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 sretPtr, .i64 x28'] := by
            intro x28'; iStart as [#hctx hK hheap hmkB hhdrB]; wp_steps; dsimp only [spqrStatesFromPb_ir_69]
            v2_opt_dealloc_ite hctx, deps, m, bMk, a.macKey, cMk, vmk, physAvail, slotsAvail, hmkB, hheap, spqrStatesFromPb_ir_70 =>
              (iApply (hB71 _); iFrame [hK]; v2_frame!)
          wp_steps; dsimp only [spqrStatesFromPb_ir_67]
          v2_opt_dealloc_ite hctx, deps, m, bRk, a.rootKey, cRk, vrk, physAvail, slotsAvail, hrkB, hheap, spqrStatesFromPb_ir_68 =>
            (iApply (hB69 _); iFrame [hK]; v2_frame!)

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
