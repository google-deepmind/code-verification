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
# SPQR v1.6.0 `States::from_pb` V2 Group 2 Arms (`Arm 5`, `Arm 9`)

Proves Arm 5 (`NoHeaderReceived`, `B56`, 44 blocks) and Arm 9 (`Ct1Acknowledged`, `B21`, 42 blocks)
on `spqrStatesFromPbIR` using `VDec.V2`, `AtomSep.IPM`, and shared `StatesFromPbV2Defs` combinators.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2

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
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyDecoderOwn ProtoPolyDecoderOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  ChunkedCt1AcknowledgedPBOwn ChunkedNoHeaderReceivedPBOwn OptPolyDecoderPBOwn
  OptProtoAuthenticatorOwn OptUnchunkedCt1SentPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  PolynomialDecoderPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentPBOwn
  UnchunkedNoHeaderReceivedPBOwn nicheMinus2Word polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn PolyDecoderFromPbOutOwn StatesOwn StatesResultOwn UnchunkedCt1SentOwn
  UnchunkedNoHeaderReceivedOwn polyErrTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap ProtoPolyDecHeap unpack_polyDecoderOwn NestedVecHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk OptAuthMaxOk optAllocPhysCost optAllocSlotsCost
  inlineAuthPhysCost inlineAuthSlotsCost add_ofNat_bound ofNat64_ne_nicheMinus1
  leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed SpqrErrWitness pack_spqrErr_3u64
  optInlineAuthPhys optInlineAuthSlots optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots
  spqrErrWitness_stateDecode spqrErrWitness_msgDecode
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_1d0 pack_tail_218 pack_polyDecoder_u64Done sretBytes048_190 sretBytes060_190 sretBytes090_190
  merge_sret_048_190 merge_sret_090_190 sretBytes048_190_len
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reclaim_ite_buf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  ofNat64_ne_nicheMinus2 leBytes32_zext8_slice1 byte_getD_readSlice1 zext_trunc8_slice1
  pack_x28_bytes7_slices u64_pair32_eq u64_u8_pad7_eq zext64_trunc8
  merge_pts_off bupd_sep bupd_uninit_pts
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap unpack_optPolyDecPB repack_optPolyDec_some optDec_some_pure unpack_optDec_some_drop
  Ct1SentPBHeap unpack_unchunkedCt1SentPB repack_unchunkedCt1SentPB
  polyDecOut_err_to_uninit lsr8_reconstruct_u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  Ct1SentUcParts SWP V2OkStageGaps V2OkStageOwn V2SretWritten addPState_eq_false_of_lt63
  addPState_ls_false_niche1 addPState_ls_false_niche2 addPState_ls_true_of_lt63 allocV2Spec
  allocV2_fnSpecAt alloca1_sub8_eq bv64_add_eq_of_eq byte0_append_drop1_u64 copy24_b1_q16_u8
  ct1SentFromPbV2Spec ct1SentFromPbV2_fnSpecAt dropGlueV2Spec dropPbCt1EkV2_fnSpecAt
  fmov_roundtrip_trunc64 leBytes128_length leBytes128_simdIns64_hi leBytes32_length
  leBytes64_word64_exact list_headD_eq_getD0 memcpyV2Spec memcpyV2_fnSpecAt mkOk429Regs
  nat_eq_zero_of_ofNat64_beq polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt readSlice_append_left
  subPState32_eq_false subPState_cc_false_of_lt63 subPState_cc_true_niche1 subPState_cc_true_niche2
  trunc8_word64_1byte uninit_0_split uninit_merge2 uninit_off_merge2 uninit_off_split
  unpack_ct1SentUcOwn_v2 unpack_spqrErr_3u64_v2 v2_polyDec_merge_400 v2_split_400_to_s770
  v2_stage_merge_s250_L v2_stage_merge_s360 v2_x28_eq_v1_x28 wpOpsG_append wpOps_frame_opaque
  wpOps_loadPair64_pair wpOps_loadPair64_slice wp_drop_byteVecSlice_body wp_err_443 wp_ok_429
  writeSlice_length_eq writeSlice_take_exact ws_s360_hi_take15 ws_s360_lo_rev_take23
  ws_s360_lo_take23 zext64_1_32 zext64_zext32_8
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR
  spqrStatesFromPb_ir_56 spqrStatesFromPb_ir_57 spqrStatesFromPb_ir_58 spqrStatesFromPb_ir_59
  spqrStatesFromPb_ir_60 spqrStatesFromPb_ir_61 spqrStatesFromPb_ir_62
  spqrStatesFromPb_ir_128 spqrStatesFromPb_ir_129 spqrStatesFromPb_ir_163
  spqrStatesFromPb_ir_165 spqrStatesFromPb_ir_166 spqrStatesFromPb_ir_167
  spqrStatesFromPb_ir_277 spqrStatesFromPb_ir_278 spqrStatesFromPb_ir_279 spqrStatesFromPb_ir_280
  spqrStatesFromPb_ir_281 spqrStatesFromPb_ir_282 spqrStatesFromPb_ir_283 spqrStatesFromPb_ir_284
  spqrStatesFromPb_ir_285 spqrStatesFromPb_ir_286 spqrStatesFromPb_ir_287 spqrStatesFromPb_ir_288
  spqrStatesFromPb_ir_289 spqrStatesFromPb_ir_290 spqrStatesFromPb_ir_291 spqrStatesFromPb_ir_292
  spqrStatesFromPb_ir_293 spqrStatesFromPb_ir_294 spqrStatesFromPb_ir_295 spqrStatesFromPb_ir_296
  spqrStatesFromPb_ir_297 spqrStatesFromPb_ir_298 spqrStatesFromPb_ir_299
  spqrStatesFromPb_ir_350 spqrStatesFromPb_ir_351 spqrStatesFromPb_ir_352 spqrStatesFromPb_ir_353
  spqrStatesFromPb_ir_451 spqrStatesFromPb_ir_452 spqrStatesFromPb_ir_453 spqrStatesFromPb_ir_454
  spqrStatesFromPb_ir_21 spqrStatesFromPb_ir_22 spqrStatesFromPb_ir_23 spqrStatesFromPb_ir_24
  spqrStatesFromPb_ir_110 spqrStatesFromPb_ir_111 spqrStatesFromPb_ir_112 spqrStatesFromPb_ir_113
  spqrStatesFromPb_ir_114 spqrStatesFromPb_ir_115 spqrStatesFromPb_ir_182 spqrStatesFromPb_ir_195
  spqrStatesFromPb_ir_225 spqrStatesFromPb_ir_226 spqrStatesFromPb_ir_227 spqrStatesFromPb_ir_228
  spqrStatesFromPb_ir_229 spqrStatesFromPb_ir_230 spqrStatesFromPb_ir_231 spqrStatesFromPb_ir_232
  spqrStatesFromPb_ir_233 spqrStatesFromPb_ir_312 spqrStatesFromPb_ir_313 spqrStatesFromPb_ir_314
  spqrStatesFromPb_ir_315 spqrStatesFromPb_ir_316 spqrStatesFromPb_ir_317 spqrStatesFromPb_ir_318
  spqrStatesFromPb_ir_319 spqrStatesFromPb_ir_362 spqrStatesFromPb_ir_363 spqrStatesFromPb_ir_364
  spqrStatesFromPb_ir_365 spqrStatesFromPb_ir_366 spqrStatesFromPb_ir_367 spqrStatesFromPb_ir_368
  spqrStatesFromPb_ir_369 spqrStatesFromPb_ir_370 spqrStatesFromPb_ir_371 spqrStatesFromPb_ir_372
  spqrStatesFromPb_ir_373 spqrStatesFromPb_ir_374 spqrStatesFromPb_ir_375
)

/-! ### 0. Local V2 Slice Macros & Pure Byte / Flag Lemmas -/

private theorem ws_b248_15 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let b16 := writeSlice
      (writeSlice u16 0 (leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8) 0)))
      7 (leBytes64 w1)
    b16.length = 16 ∧
    readSlice b16 7 8 = leBytes64 w1 ∧
    b16.take 8 = (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1 := by
  intro b16
  have hrw : leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8) 0) =
      readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8 :=
    leBytes64_word64_readSlice8 (leBytes64 w0 ++ leBytes64 w1) 1 (by simp)
  set s8 := readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8
  have hs8 : s8.length = 8 := readSlice_length (by simp)
  have h1 : (writeSlice u16 0 s8).length = 16 := (writeSlice_length_eq (by rw [hu, hs8]; decide)).trans hu
  have hb16 : b16 = writeSlice (writeSlice u16 0 s8) 7 (leBytes64 w1) := by dsimp only [b16]; rw [hrw]
  have h2 : b16.length = 16 := by rw [hb16]; exact (writeSlice_length_eq (by rw [h1, leBytes64_length]; decide)).trans h1
  have hw1_t8 : (writeSlice u16 0 s8).take 8 = s8 := by
    simpa [hs8] using writeSlice_take_exact u16 s8 0 (by rw [hu, hs8]; decide)
  have hw1_t7 : (writeSlice u16 0 s8).take 7 = (leBytes64 w0).drop 1 := by
    have h7 : (writeSlice u16 0 s8).take 7 = ((writeSlice u16 0 s8).take 8).take 7 := by simp [List.take_take]
    rw [h7, hw1_t8]; dsimp only [s8]; unfold readSlice
    rw [List.take_take, show min 7 8 = 7 by decide, List.drop_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hb_t15 : b16.take 15 = (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
    rw [hb16]
    have := writeSlice_take_exact (writeSlice u16 0 s8) (leBytes64 w1) 7 (by rw [h1, leBytes64_length]; decide)
    rw [leBytes64_length, hw1_t7] at this; exact this
  refine ⟨h2, ?_, ?_⟩
  · unfold readSlice
    have : (b16.drop 7).take 8 = (b16.take 15).drop 7 := by rw [List.drop_take]
    rw [this, hb_t15, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  · have : b16.take 8 = (b16.take 15).take 8 := by simp [List.take_take]
    rw [this, hb_t15, List.take_append, List.take_of_length_le (by simp),
      show 8 - ((leBytes64 w0).drop 1).length = 1 by simp]

private theorem ws_s360_hi_arm9 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let x8 := word64OfBytesLE ((leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1) 0
    (writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 (leBytes64 x8)).take 15 =
      (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
  intro x8
  set lo8 := (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1
  have hx8_len : lo8.length = 8 := by simp [lo8]
  have hx8_eq : leBytes64 x8 = lo8 := by
    dsimp only [x8]
    have hlen : ((leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1).length = 8 := by simp
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hx8_eq]
  have h1 : (writeSlice u16 7 (leBytes64 w1)).length = 16 :=
    (writeSlice_length_eq (by rw [hu, leBytes64_length]; decide)).trans hu
  have hw1_t15 : (writeSlice u16 7 (leBytes64 w1)).take 15 = u16.take 7 ++ leBytes64 w1 := by
    simpa [leBytes64_length] using writeSlice_take_exact u16 (leBytes64 w1) 7 (by rw [hu, leBytes64_length]; decide)
  have hw1_d8_t7 : ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = (leBytes64 w1).drop 1 := by
    have : ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = ((writeSlice u16 7 (leBytes64 w1)).take 15).drop 8 := by
      rw [List.drop_take]
    rw [this, hw1_t15, List.drop_append, List.drop_of_length_le (by simp [hu]), List.nil_append]
    simp [hu]
  rw [show writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 lo8 =
      (writeSlice u16 7 (leBytes64 w1)).take 0 ++ lo8 ++
      (writeSlice u16 7 (leBytes64 w1)).drop (0 + lo8.length) from rfl,
    List.take_zero, List.nil_append, Nat.zero_add, hx8_len, List.take_append, hx8_len,
    List.take_of_length_le (by omega), show 15 - 8 = 7 by decide, hw1_d8_t7]
  dsimp only [lo8]; rw [List.append_assoc, List.take_append_drop]

/-! ## 1. Arm 5 (`NoHeaderReceived`, `B56` — 44 Blocks) -/

section Arm5

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
  (pb : V1State) (physAvail slotsAvail : Nat)

omit [SepPersistent ctx] in
private theorem arm5_err_299 (x26 x25 : BitVec 64) (err : Error) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 299 [.i64 sretPtr, .i64 x26, .i64 x25] := by
  iStart as [hwit hsretU hpb hheap ha0 ha1]
  have hsp : ptsToUninit sretPtr 0x3a0 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 0x10#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 0x390) (by decide),
      show (sretPtr + 8#64) + 8#64 = sretPtr + 0x10#64 by bv_omega,
      ptsToUninit_add (addr := sretPtr + 0x10#64) (m := 16) (n := 0x380) (by decide),
      show (sretPtr + 0x10#64) + 16#64 = sretPtr + 0x20#64 by bv_omega]
  rw [hsp]; iDestruct hsretU as [hs0 [hs8 [hs10 hsTail]]]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_299]
  wp_jump
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) x26 vecNoneNicheWord x25 err (add_ofNat_bound hsret (by decide))
  have h10 : (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 := by bv_omega
  have h18 : (sretPtr + 8#64) + 16#64 = sretPtr + BitVec.ofNat 64 (16 + 8) := by bv_omega
  rw [h10, h18] at hpack
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb err physAvail slotsAvail pa sa hsret herr hpa hsa)
  iFrame!
  iApply (hpack); iFrame!

private theorem arm5_drop_pts_292 (x26 x25 : BitVec 64) (err : Error)
    (pts : List (List (BitVec 8))) (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ NestedVecHeap m.Block pts capPts bufPts ∗
      SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 292 [.i64 (BitVec.ofNat 64 pts.length), .i64 (BitVec.ofNat 64 capPts), .i64 bufPts,
             .i64 sretPtr, .i64 x26, .i64 x25] := by
  iStart as [#hctx hnv hwit hsretU hpb hheap ha0 ha1]
  dsimp only [NestedVecHeap]
  iDestruct hnv as [%hnv_p hbuf]
  rcases hnv_p with ⟨hle, hcap24, hne, hal, hbnd⟩
  have h297 : ∀ (pa' : Nat), physAvail - statesFromPbPhysNeed deps pb ≤ pa' →
      (ctx ∗ (if capPts = 0 then emp else ptsToUninit bufPts (capPts * 24) ∗ m.Block bufPts (capPts * 24)) ∗
        SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa' sa ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 297 [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x26, .i64 x25, .i64 bufPts] := by
    intro pa' hpa'
    iStart as [#hctx hrem hwit hsretU hpb hheap ha0 ha1]
    by_cases hc0 : capPts = 0
    · subst hc0
      wp_steps; dsimp only [spqrStatesFromPb_ir_297]
      wp_br_t
      iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x26 x25 err pa' sa hsret herr hpa' hsa)
      iFrame!
    · have hne0 : (BitVec.ofNat 64 capPts == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
      simp only [hc0, ↓reduceIte]
      iDestruct hrem as [hu hblk]
      wp_steps; dsimp only [spqrStatesFromPb_ir_297]
      wp_br_false hne0
      wp_steps
      v2_dealloc hctx, deps, bufPts, capPts * 24, pa', sa, hu, hblk, hheap, hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_298]; wp_jump
      iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x26 x25 err pa' sa hsret herr hpa' hsa)
      iFrame!
  cases hpts : pts with
  | nil =>
    simp only [hpts, List.length_nil] at *
    wp_steps; dsimp only [spqrStatesFromPb_ir_292]
    wp_br_t
    iApply (h297 pa hpa); iFrame!
    by_cases hc0 : capPts = 0
    · subst hc0; simp only [↓reduceIte]; iFrame!
    · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, Nat.zero_mul, Nat.sub_zero,
        BitVec.add_zero] at *
      iDestruct hbuf as [_ [hu hblk]]; iFrame!
  | cons p ps =>
    have hcap_ne : capPts ≠ 0 := by simp [hpts] at hle; omega
    simp only [hcap_ne, ↓reduceIte, hpts] at *
    have hlen_ne : (BitVec.ofNat 64 (p :: ps).length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have hz := nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h)
      simp at hz
    iDestruct hbuf as [hsl [htail hblk]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_292]
    wp_br_false hlen_ne
    wp_steps; dsimp only [spqrStatesFromPb_ir_293]; wp_jump
    iCombine htail hblk hwit hsretU hpb ha0 ha1 as hR
    have hexit297 : (ctx ∗ ptsToUninit bufPts (24 * (p :: ps).length) ∗ m.Heap pa sa ∗
        ((((((ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ SpqrErrWitness x26 vecNoneNicheWord x25 err) ∗
          ptsToUninit sretPtr 0x3a0) ∗ ptsToUninit pbPtr 0xe0) ∗
          ptsToUninit (allocaBase 0) 2312) ∗ ptsToUninit (allocaBase 1) 8)) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 297 [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x26, .i64 x25, .i64 bufPts] := by
      iStart as [#hctx hu hheap hR]
      iDestruct hR as [[[[[[htail hblk] hwit] hsretU] hpb] ha0] ha1]
      have hmerg : (ptsToUninit bufPts (24 * (p :: ps).length) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24)) ⊢
          ptsToUninit bufPts (capPts * 24) := by
        have hm1 : 24 * (p :: ps).length = (p :: ps).length * 24 := Nat.mul_comm _ _
        have hm2 : (p :: ps).length * 24 + (capPts - (p :: ps).length) * 24 = capPts * 24 := by omega
        rw [hm1, ← ptsToUninit_add (addr := bufPts) (m := (p :: ps).length * 24)
          (n := (capPts - (p :: ps).length) * 24) (by omega), hm2]
        exact Entails.rfl
      iDestruct (hmerg) with [hu htail] as hall
      iApply (h297 pa hpa)
      iFrame!
    iApply (wp_drop_byteVecSlice_body deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
      294 295 296 297
      [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x26, .i64 x25, .i64 bufPts]
      _ (by dsimp only [List.length]; decide) (by dsimp only [List.length]; decide)
      (by dsimp only [List.length]; decide) p ps bufPts (by omega) hexit297)
    iFrame!

private theorem arm5_err_352 (x25 dstMk : BitVec 64) (mk : List (BitVec 8)) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hx25 : x25 = BitVec.ofNat 64 mk.length) (hmk63 : mk.length < 2 ^ 63) :
    (ctx ∗ ClonedVecBuf m dstMk mk ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0) 168 ∗ ptsToUninit (allocaBase 0 + 176#64) 2136 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 352 [.i64 x25, .i64 sretPtr] := by
  iStart as [#hctx hmk h168 ha0a ha0b ha1 hsretU hpb hheap]
  subst hx25
  by_cases h0 : mk.length = 0
  · dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]
    iDestruct hmk as [%_h hmkE]
    wp_steps; dsimp only [spqrStatesFromPb_ir_352]
    wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_454]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 dstMk)) with [h168] as h168u
    iDestruct (uninit_merge2 (allocaBase 0) 168 8) with [ha0a h168u] as ha0ab
    iDestruct (uninit_merge2 (allocaBase 0) 176 2136) with [ha0ab ha0b] as ha0
    iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 0#64 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iExact hmkE
  · have hne : (BitVec.ofNat 64 mk.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact h0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
    dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]
    iDestruct hmk as [%hmk_p [hpts hblk]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_352]
    wp_br_false hne
    wp_steps
    iMod (ptsTo_uninit_of_full dstMk mk) with [hpts] as hu
    v2_dealloc hctx, deps, dstMk, mk.length, pa, sa, hu, hblk, hheap, hmk_p.1
    wp_steps; dsimp only [spqrStatesFromPb_ir_353]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 dstMk)) with [h168] as h168u
    iDestruct (uninit_merge2 (allocaBase 0) 168 8) with [ha0a h168u] as ha0ab
    iDestruct (uninit_merge2 (allocaBase 0) 176 2136) with [ha0ab ha0b] as ha0
    iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 (BitVec.ofNat 64 mk.length) .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iPureIntro

private theorem arm5_err_453 (x25 dstMk : BitVec 64) (mk : List (BitVec 8)) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hx25 : x25 = BitVec.ofNat 64 mk.length) (hmk63 : mk.length < 2 ^ 63) :
    (ctx ∗ ClonedVecBuf m dstMk mk ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0) 168 ∗ ptsToUninit (allocaBase 0 + 176#64) 2136 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 453 [.i64 x25, .i64 sretPtr] := by
  iStart as [#hctx hmk h168 ha0a ha0b ha1 hsretU hpb hheap]
  subst hx25
  by_cases h0 : mk.length = 0
  · dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]
    iDestruct hmk as [%_h hmkE]
    wp_steps; dsimp only [spqrStatesFromPb_ir_453]
    wp_br_f
    wp_steps; dsimp only [spqrStatesFromPb_ir_454]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 dstMk)) with [h168] as h168u
    iDestruct (uninit_merge2 (allocaBase 0) 168 8) with [ha0a h168u] as ha0ab
    iDestruct (uninit_merge2 (allocaBase 0) 176 2136) with [ha0ab ha0b] as ha0
    iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 0#64 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iExact hmkE
  · have hne : (BitVec.ofNat 64 mk.length != 0#64) = true := by
      simp only [bne_iff_ne]; intro h
      exact h0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
    dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]
    iDestruct hmk as [%hmk_p [hpts hblk]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_453]
    wp_br_true hne
    wp_steps
    iMod (ptsTo_uninit_of_full dstMk mk) with [hpts] as hu
    v2_dealloc hctx, deps, dstMk, mk.length, pa, sa, hu, hblk, hheap, hmk_p.1
    wp_steps; dsimp only [spqrStatesFromPb_ir_353]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 dstMk)) with [h168] as h168u
    iDestruct (uninit_merge2 (allocaBase 0) 168 8) with [ha0a h168u] as ha0ab
    iDestruct (uninit_merge2 (allocaBase 0) 176 2136) with [ha0ab ha0b] as ha0
    iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 (BitVec.ofNat 64 mk.length) .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iPureIntro

variable (v : V1State.Chunked.NoHeaderReceived)

private theorem arm5_err_291 (x25 w23 w27 w20 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hdec_rel : match v.receivingHdr with
      | none => w23 = vecNoneNicheWord
      | some rhdr => ∃ capPts : Nat, capPts < 2 ^ 63 ∧ w23 = BitVec.ofNat 64 capPts ∧
          w27 = BitVec.ofNat 64 rhdr.pts.length) :
    (ctx ∗ (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜w23 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w20) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 291 [.i64 w23, .i64 sretPtr, .i64 0#64, .i64 x25, .i64 w27, .i64 w20] := by
  iStart as [#hctx hdec hsretU hpb hheap ha0 ha1]
  cases hrh : v.receivingHdr with
  | none =>
    simp only [hrh] at hdec_rel ⊢; subst hdec_rel
    wp_steps; dsimp only [spqrStatesFromPb_ir_291]
    wp_br_t
    iApply (arm5_err_299 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 x25 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iExact hdec
  | some rhdr =>
    simp only [hrh] at hdec_rel ⊢
    rcases hdec_rel with ⟨capPts, hcap63, rfl, rfl⟩
    iDestruct hdec as ⟨%capPts', %heq, hnv⟩
    dsimp only [NestedVecHeap]
    iDestruct hnv as [%hp hbuf]
    have hc_eq : capPts = capPts' := by
      have h1 : (BitVec.ofNat 64 capPts).toNat = (BitVec.ofNat 64 capPts').toNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at h1
      omega
    subst hc_eq
    wp_steps; dsimp only [spqrStatesFromPb_ir_291]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    iApply (arm5_drop_pts_292 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 x25 .stateDecode rhdr.pts capPts w20 pa sa hsret herr hpa hsa)
    iFrame!
    iSplitL [hbuf]
    · dsimp only [NestedVecHeap]; iSplitL []
      · iPureIntro; exact hp
      · iFrame!
    · iApply (spqrErrWitness_stateDecode _ _); iPureIntro

private theorem arm5_pack_ok_v2 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (rhdr : PolynomialDecoder) (dec : PolyDecoder) (cap0 : Nat)
    (dstRk dstMk : BitVec 64) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hx20 : rb.x20 = 7#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length)
    (hx9 : rb.x9 = dstRk) (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length)
    (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length) (hx16 : rb.x16 = dstMk)
    (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length) (hx13 : rb.x13 = u.epoch)
    (hx15 : rb.x15 = BitVec.ofNat 64 cap0) (hwc0 : wc0 = BitVec.ofNat 64 dec.ptsNeeded)
    (hx26 : rb.x26 = wDone)
    (hmid_eq : sretBytes048_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++
      (leBytes64 wf0 ++ (leBytes64 rb.x24 ++ (leBytes64 w918 ++ leBytes64 rb.x10))))) = mid376) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.noHeaderReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a } dec)) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
      hrhdr, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb,
      hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdec,
      StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
  have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
  have htail := pack_tail_1d0 sretPtr rb.x22 rb.x2 rb.x27 rb.x14 wd8 rb.x17 rb.simd.v4 wa8 b94 s100 s250 s770
    hs100 (by omega) hs770
  have hm48 := merge_sret_048_190 sretPtr rb bbc s250 s360 hs250 hs360
  have hlen48 := sretBytes048_190_len rb bbc s250 s360 hs250 hs360
  have hm_mid : (ptsTo (sretPtr + 0x48#64) .full (sretBytes048_190 rb bbc s250 s360) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10) =
      ptsTo ((sretPtr + 0x40#64) + 8#64) .full mid376 := by
    change (ptsTo (sretPtr + 0x48#64) .full _ ∗ ptsTo (sretPtr + 0x190#64) .full (leBytes64 rb.x5) ∗
      ptsTo (sretPtr + 0x198#64) .full (leBytes64 rb.x11) ∗ ptsTo (sretPtr + 0x1a0#64) .full (leBytes64 wf0) ∗
      ptsTo (sretPtr + 0x1a8#64) .full (leBytes64 rb.x24) ∗ ptsTo (sretPtr + 0x1b0#64) .full (leBytes64 w918) ∗
      ptsTo (sretPtr + 0x1b8#64) .full (leBytes64 rb.x10)) = ptsTo ((sretPtr + 0x40#64) + 8#64) .full mid376
    rw [merge_pts_off (base := sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
      merge_pts_off (base := sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 16) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 24) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) (by simp),
      merge_pts_off (base := sretPtr) (o1 := 0x48) (o2 := 0x190) (n1 := 328) (n2 := 48) _ _ hlen48 (by simp),
      hmid_eq, BitVec.add_assoc]; rfl
  have hdec_pack := pack_polyDecoder_u64Done m.Block (sretPtr + 0x40#64) dec cap0 mid376 rb.x15 wc0 rb.x26
    (add_ofNat_bound hsret (by decide)) hmid hx15 hwc0 (by rw [hx26]; exact hwDone)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hm_mid hdec_pack
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedNoHeaderReceivedOwn,
    AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8 [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [hcrk [hcmk hcore]]]
  iDestruct (htail) with [hw1d0 hw1d8 hw1e0 hw1e8 hw1f0 hw1f8 hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  iDestruct (hrk) with [hw8 hw10 hw18 hcrk] as hRkOwn
  iDestruct (hmk) with [hw20 hw28 hw30 hcmk] as hMkOwn
  iCombine hw48 hw50 hw58 hw60 hw68 hw78 hw88 hw90 hwa8 as h48all
  have h48_eq : ((((((((ptsToU64 (sretPtr + 72#64) .full rb.x1 ∗ ptsToU64 (sretPtr + 80#64) .full rb.x0) ∗
      ptsToU64 (sretPtr + 88#64) .full rb.x3) ∗ ptsTo (sretPtr + 96#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7)) ∗
      ptsTo (sretPtr + 104#64) .full (leBytes128 rb.simd.v3)) ∗ ptsTo (sretPtr + 120#64) .full ([rb.x21.truncate 8] ++ readSlice s360 32 15)) ∗
      ptsToU64 (sretPtr + 136#64) .full rb.x4) ∗ ptsTo (sretPtr + 144#64) .full ([bbc.getD 0 0#8] ++ s360.take 23)) ∗
      ptsTo (sretPtr + 168#64) .full (s250.drop 32)) ⊢
      ptsTo (sretPtr + 72#64) .full (sretBytes048_190 rb bbc s250 s360) := by
    iStart as [[[[[[[[a b] c] d] e] f] g] h] i]
    rw [← hm48]; iFrame!
  iDestruct (h48_eq) with [h48all] as h48
  iCombine h48 hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 as hmidall
  have hmid_ent : ((((((ptsTo (sretPtr + 72#64) .full (sretBytes048_190 rb bbc s250 s360) ∗
      ptsToU64 (sretPtr + 400#64) .full rb.x5) ∗ ptsToU64 (sretPtr + 408#64) .full rb.x11) ∗
      ptsToU64 (sretPtr + 416#64) .full wf0) ∗ ptsToU64 (sretPtr + 424#64) .full rb.x24) ∗
      ptsToU64 (sretPtr + 432#64) .full w918) ∗ ptsToU64 (sretPtr + 440#64) .full rb.x10) ⊢
      ptsTo (sretPtr + 72#64) .full mid376 := by
    iStart as [[[[[[a b] c] d] e] f] g]
    rw [← hm_mid]; iFrame!
  iDestruct (hmid_ent) with [hmidall] as hmidP
  iDestruct (hdec_pack) with [hw40 hmidP hw1c0 hw1c8 hcore] as hDecOwn
  iExists tail
  iSplit
  · exact ⟨hsret, htl⟩
  · iSplitL [hw0]
    · iFrame!
    · iSplitL [hRkOwn hMkOwn hw38]
      · iSplit
        · exact add_ofNat_bound hsret (by decide)
        · iSplitL [hRkOwn hMkOwn]
          · iSplit
            · exact add_ofNat_bound hsret (by decide)
            · iFrame!
          · iFrame!
      · iFrame!

private theorem arm5_mid_fin (a : ProtoAuthenticator) (u : V1State.Unchunked.NoHeaderReceived)
    (cap0 : Nat) (dstRk dstMk x27 x22 wDone u0 u1 u2 : BitVec 64) (v4 : BitVec 128)
    (mid376 u250 u360lo u360m u360hi : List (BitVec 8))
    (hmid : mid376.length = 376) (hu250 : u250.length = 32)
    (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8) (hu360hi : u360hi.length = 16) :
    let bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).headD 0#8))
    let s250 := u250 ++ readSlice mid376 96 232
    let s360 := writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
        0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0)) ++ u360m ++
      writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
        7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))
    let rb := mkOk429Regs dstRk
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice mid376 25 4) 0) |||
        BitVec.zeroExtend 64
          (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice mid376 29 2) 0) |||
            BitVec.zeroExtend 32 ((readSlice mid376 31 1).headD 0#8) <<< 16) <<< 32)
      (word64OfBytesLE (readSlice mid376 0 8) 0) (word64OfBytesLE (readSlice mid376 8 8) 0)
      u0 x27 (BitVec.zeroExtend 64 7#32) (BitVec.ofNat 64 a.rootKey.length)
      (word128OfBytesLE (readSlice mid376 32 16) 0) (BitVec.ofNat 64 a.rootKey.length)
      (BitVec.ofNat 64 a.macKey.length) dstMk (BitVec.ofNat 64 a.macKey.length) u.epoch
      (BitVec.ofNat 64 cap0) (word64OfBytesLE (readSlice mid376 64 8) 0)
      (word64OfBytesLE (readSlice mid376 328 8) 0) (word64OfBytesLE (readSlice mid376 336 8) 0)
      (word64OfBytesLE (readSlice mid376 352 8) 0) (word64OfBytesLE (readSlice mid376 368 8) 0)
      u1 (word64OfBytesLE (readSlice mid376 16 8) 0)
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 24 1).headD 0#8)))
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 48 1).headD 0#8)))
      wDone x22 u2 v4
    sretBytes048_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++
      (leBytes64 (word64OfBytesLE (readSlice mid376 344 8) 0) ++ (leBytes64 rb.x24 ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 360 8) 0) ++ leBytes64 rb.x10))))) = mid376 := by
  intro bbc s250 s360 rb
  have hs360lo_len : (writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))).length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)) (off := 15) (by rw [hu360lo, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes128_length]; decide)).trans (h1.trans hu360lo)
  have ht23 : s360.take 23 = readSlice mid376 73 23 := by
    dsimp only [s360]
    rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    exact ws_s360_lo_rev_take23 u360lo mid376 73 hu360lo (by omega)
  have hr15 : readSlice s360 0x20 15 = readSlice mid376 49 15 := by
    rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]
    dsimp only [s360]
    rw [List.drop_append,
      show (writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
        0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0)) ++ u360m).length = 32 by simp [hs360lo_len, hu360m],
      List.drop_of_length_le (by simp [hs360lo_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero]
    rw [leBytes64_word64_readSlice8 mid376 49 (by omega), leBytes64_word64_readSlice8 mid376 56 (by omega)]
    exact (ws_s360_hi_take15 u360hi mid376 49 hu360hi (by omega)).2
  have hd20 : s250.drop 0x20 = readSlice mid376 96 232 := by
    dsimp only [s250]; rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  have hx28_eq : rb.x28 =
      (word32OfBytesLE (readSlice mid376 25 4) 0).zeroExtend 64 |||
        ((BitVec.truncate 32 ((word16OfBytesLE (readSlice mid376 29 2) 0).zeroExtend 64 |||
          (((readSlice mid376 31 1).getD 0 0#8).zeroExtend 32 <<< 16).zeroExtend 64)).zeroExtend 64 <<< 32) := by
    dsimp only [rb, mkOk429Regs]
    rw [list_headD_eq_getD0]
    exact v2_x28_eq_v1_x28 _ _ _
  dsimp only [sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx28_eq]
  dsimp only [rb, mkOk429Regs, bbc]
  rw [list_headD_eq_getD0 (readSlice mid376 24 1), list_headD_eq_getD0 (readSlice mid376 48 1),
    list_headD_eq_getD0 (readSlice mid376 72 1), zext64_zext32_8, zext64_zext32_8,
    leBytes64_word64_readSlice8 mid376 0 (by omega), leBytes64_word64_readSlice8 mid376 8 (by omega),
    leBytes64_word64_readSlice8 mid376 16 (by omega), zext_trunc8_slice1 mid376 24 (by omega),
    pack_x28_bytes7_slices (readSlice mid376 25 4) (readSlice mid376 29 2) ((readSlice mid376 31 1).getD 0 0#8)
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    byte_getD_readSlice1 mid376 31 (by omega), leBytes128_word128_readSlice16 mid376 32 (by omega),
    zext_trunc8_slice1 mid376 48 (by omega), hr15, leBytes64_word64_readSlice8 mid376 64 (by omega),
    leBytes32_zext8_slice1 mid376 72 (by omega), ht23, hd20,
    leBytes64_word64_readSlice8 mid376 328 (by omega), leBytes64_word64_readSlice8 mid376 336 (by omega),
    leBytes64_word64_readSlice8 mid376 344 (by omega), leBytes64_word64_readSlice8 mid376 352 (by omega),
    leBytes64_word64_readSlice8 mid376 360 (by omega), leBytes64_word64_readSlice8 mid376 368 (by omega)]
  simp only [List.append_assoc]
  rw [readSlice_adj_append mid376 360 8 8 (by omega), readSlice_adj_append mid376 352 8 16 (by omega),
    readSlice_adj_append mid376 344 8 24 (by omega), readSlice_adj_append mid376 336 8 32 (by omega),
    readSlice_adj_append mid376 328 8 40 (by omega), readSlice_adj_append mid376 96 232 48 (by omega),
    readSlice_adj_append mid376 73 23 280 (by omega), readSlice_adj_append mid376 72 1 303 (by omega),
    readSlice_adj_append mid376 64 8 304 (by omega), readSlice_adj_append mid376 49 15 312 (by omega),
    readSlice_adj_append mid376 48 1 327 (by omega), readSlice_adj_append mid376 32 16 328 (by omega),
    readSlice_adj_append mid376 31 1 344 (by omega), readSlice_adj_append mid376 29 2 345 (by omega),
    readSlice_adj_append mid376 25 4 347 (by omega), readSlice_adj_append mid376 24 1 351 (by omega),
    readSlice_adj_append mid376 16 8 352 (by omega), readSlice_adj_append mid376 8 8 360 (by omega),
    readSlice_adj_append mid376 0 8 368 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]

private theorem arm5_ok_290 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (rhdr : PolynomialDecoder) (dec : PolyDecoder) (cap0 : Nat)
    (dstRk dstMk x27 x22 : BitVec 64) (mid376 b94 wa8bs wd8bs s100 u250 u360lo u360m u360hi : List (BitVec 8))
    (wDone : BitVec 64) (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hb94 : b94.length = 4) (hwa8bs : wa8bs.length = 8) (hwd8bs : wd8bs.length = 8)
    (hs100 : s100.length = 328) (hu250 : u250.length = 32)
    (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8) (hu360hi : u360hi.length = 16)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      V2OkStageGaps (allocaBase 0) ∗
      ptsTo (allocaBase 0 + 140#64) .full b94 ∗
      ptsTo (allocaBase 0 + 160#64) .full wa8bs ∗
      ptsTo (allocaBase 0 + 180#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).headD 0#8))) ∗
      ptsTo (allocaBase 0 + 184#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
      ptsTo (allocaBase 0 + 208#64) .full wd8bs ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 (word64OfBytesLE (readSlice mid376 344 8) 0)) ∗
      ptsTo (allocaBase 0 + 248#64) .full s100 ∗
      ptsTo (allocaBase 0 + 584#64) .full u250 ∗
      ptsToUninit (allocaBase 0 + 616#64) 16 ∗ ptsToUninit (allocaBase 0 + 632#64) 16 ∗
      ptsToUninit (allocaBase 0 + 648#64) 16 ∗
      ptsTo (allocaBase 0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 144 16) 0)) ∗
      ptsTo (allocaBase 0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 160 16) 0)) ∗
      ptsTo (allocaBase 0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 176 16) 0)) ∗
      ptsTo (allocaBase 0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 192 16) 0)) ∗
      ptsTo (allocaBase 0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 208 16) 0)) ∗
      ptsTo (allocaBase 0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 224 16) 0)) ∗
      ptsTo (allocaBase 0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 240 16) 0)) ∗
      ptsTo (allocaBase 0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 256 16) 0)) ∗
      ptsTo (allocaBase 0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 (256 + 16) 16) 0)) ∗
      ptsTo (allocaBase 0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 288 16) 0)) ∗
      ptsTo (allocaBase 0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice mid376 (288 + 16) 16) 0)) ∗
      ptsTo (allocaBase 0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice mid376 320 8) 0)) ∗
      ptsTo (allocaBase 0 + 856#64) .full
        (writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
          0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0)) ++ u360m ++
         writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
          7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))) ∗
      ptsTo (allocaBase 0 + 1896#64) .full
        ((leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone).take 40) ∗
      ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice mid376 360 8) 0))) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 290 [.v128 (word128OfBytesLE (readSlice mid376 96 16) 0),
         .v128 (word128OfBytesLE (readSlice mid376 112 16) 0),
         .i64 (BitVec.ofNat 64 a.rootKey.length),
         .v128 (word128OfBytesLE (readSlice mid376 128 16) 0),
         .i64 sretPtr, .i64 dstRk,
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice mid376 25 4) 0) |||
           BitVec.zeroExtend 64
             (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice mid376 29 2) 0) |||
               BitVec.zeroExtend 32 ((readSlice mid376 31 1).headD 0#8) <<< 16) <<< 32),
         .i64 (word64OfBytesLE (readSlice mid376 0 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 8 8) 0),
         .i64 x27, .i64 (BitVec.zeroExtend 64 7#32),
         .v128 (word128OfBytesLE (readSlice mid376 32 16) 0),
         .i64 (BitVec.ofNat 64 a.macKey.length), .i64 dstMk,
         .i64 (BitVec.ofNat 64 a.macKey.length), .i64 u.epoch,
         .i64 (BitVec.ofNat 64 cap0),
         .i64 (word64OfBytesLE (readSlice mid376 64 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 328 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 336 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 352 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 368 8) 0),
         .i64 (word64OfBytesLE (readSlice mid376 16 8) 0),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 24 1).headD 0#8))),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 48 1).headD 0#8))),
         .i64 wDone, .i64 x22] := by
  iStart as [hctx hsretU hpb hheap hcrk hcmk hcore hgaps hb94 hwa8p h180 h184 hwd8p h232 hs100
    hu250 h616u h632u h648u h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 hs360 hs770 ha1]
  iCombine hctx hsretU hpb hheap hcrk hcmk hcore hgaps hb94 hwa8p h180 h184 hwd8p h232 hs100
    hu250 h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 hs360 hs770 ha1 as hB290All
  wp_block
  iApply (wpOps_frame_opaque); iFrame [hB290All]; iIntros %K3 %hK3
  dsimp only [spqrStatesFromPb_ir_290]
  wp_steps
  v2_storePairQ_d h616u, h632u, allocaBase 0 + 616#64, allocaBase 0 + 632#64
  rw [hK3]; iIntros hB290All
  v2_term spqrStatesFromPb_ir_290
  v2_jump_fast
  iDestruct hB290All as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hcrk] hcmk] hcore] hgaps] hb94] hwa8p] h180] h184] hwd8p] h232] hs100] hu250] h664] h680] h696] h712] h728] h744] h760] h776] h792] h808] h824] h840] hs360] hs770] ha1]
  iCombine hu250 h616u h632u h648u h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 as hs250_all
  iDestruct (v2_stage_merge_s250_L (allocaBase 0) u250 mid376 96 hu250 (by omega)) with [hs250_all] as hs250
  have hs360lo_len : (writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))).length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)) (off := 15) (by rw [hu360lo, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes128_length]; decide)).trans (h1.trans hu360lo)
  have hs360hi_len : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))).length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)) (off := 0) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  rw [leBytes64_word64_exact _ hwa8bs, leBytes64_word64_exact _ hwd8bs]
  set s250 : List (BitVec 8) := u250 ++ readSlice mid376 96 232
  set s360 : List (BitVec 8) :=
    writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0)) ++ u360m ++
    writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))
  set s770 : List (BitVec 8) :=
    (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone).take 40
  have hs250_len : s250.length = 264 := by
    simp [s250, hu250, readSlice_length (show 96 + 232 ≤ mid376.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hs360lo_len, hu360m, hs360hi_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8bs 0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).headD 0#8)))
    (BitVec.ofNat 64 dec.ptsNeeded) (word64OfBytesLE wd8bs 0)
    (word64OfBytesLE (readSlice mid376 344 8) 0) s100 s250 s360 s770 (word64OfBytesLE (readSlice mid376 360 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len hs770_len hpa hsa
    (arm5_pack_ok_v2 sretPtr pb v u a rhdr dec cap0 dstRk dstMk mid376 wDone _
      b94 _ _ _ _ _ s100 s250 s360 s770 _ hsret hmid hwDone hs100 hs250_len hs360_len hs770_len
      hpb huc hauth hrhdr hptsN hdec (by dsimp only [mkOk429Regs]; decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (arm5_mid_fin a u cap0 dstRk dstMk x27 x22 wDone _ _ _ _ mid376 u250 u360lo u360m u360hi
        hmid hu250 hu360lo hu360m hu360hi)))
  dsimp only [V2OkStageOwn]; iFrame!

private theorem arm5_ok_289 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (rhdr : PolynomialDecoder) (dec : PolyDecoder) (cap0 : Nat)
    (dstRk dstMk x27 x22 : BitVec 64) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit (allocaBase 0) 168 ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
      ptsToUninit (allocaBase 0 + 224#64) 16 ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      ptsToUninit (allocaBase 0 + 248#64) 1648 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full mid376 ∗
      ptsTo (allocaBase 0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
      ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 wDone) ∗
      ptsToUninit (allocaBase 0 + 2296#64) 16 ∗
      ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 289 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 dstRk, .i64 sretPtr,
             .i64 x27, .i64 (BitVec.ofNat 64 cap0), .i64 x22] := by
  iStart as [hctx hsretU hpb hheap hcrk hcmk hcore ha0_0 h168 ha0_176 h216 ha0_224 h240 ha0_248
    h1896 hmidP h2280 h2288 hg2296 ha1]
  have hsp0 : ptsToUninit (allocaBase 0) 168 =
      (ptsToUninit (allocaBase 0) 140 ∗ ptsToUninit (allocaBase 0 + 140#64) 4 ∗
        ptsToUninit (allocaBase 0 + 144#64) 16 ∗ ptsToUninit (allocaBase 0 + 160#64) 8) := by
    rw [uninit_0_split (allocaBase 0) 140 28, uninit_off_split (allocaBase 0) 140 4 24,
      uninit_off_split (allocaBase 0) 144 16 8]
  have hsp176 : ptsToUninit (allocaBase 0 + 176#64) 40 =
      (ptsToUninit (allocaBase 0 + 176#64) 4 ∗ ptsToUninit (allocaBase 0 + 180#64) 4 ∗
        ptsToUninit (allocaBase 0 + 184#64) 8 ∗ ptsToUninit (allocaBase 0 + 192#64) 16 ∗
        ptsToUninit (allocaBase 0 + 208#64) 8) := by
    rw [uninit_off_split (allocaBase 0) 176 4 36, uninit_off_split (allocaBase 0) 180 4 32,
      uninit_off_split (allocaBase 0) 184 8 24, uninit_off_split (allocaBase 0) 192 16 8]
  have hsp224 : ptsToUninit (allocaBase 0 + 224#64) 16 =
      (ptsToUninit (allocaBase 0 + 224#64) 8 ∗ ptsToUninit (allocaBase 0 + 232#64) 8) :=
    uninit_off_split (allocaBase 0) 224 8 8
  have hsp248 : ptsToUninit (allocaBase 0 + 248#64) 1648 =
      (ptsToUninit (allocaBase 0 + 248#64) 328 ∗ ptsToUninit (allocaBase 0 + 576#64) 8 ∗
       ptsToUninit (allocaBase 0 + 584#64) 32 ∗ ptsToUninit (allocaBase 0 + 616#64) 16 ∗
       ptsToUninit (allocaBase 0 + 632#64) 16 ∗ ptsToUninit (allocaBase 0 + 648#64) 16 ∗
       ptsToUninit (allocaBase 0 + 664#64) 16 ∗ ptsToUninit (allocaBase 0 + 680#64) 16 ∗
       ptsToUninit (allocaBase 0 + 696#64) 16 ∗ ptsToUninit (allocaBase 0 + 712#64) 16 ∗
       ptsToUninit (allocaBase 0 + 728#64) 16 ∗ ptsToUninit (allocaBase 0 + 744#64) 16 ∗
       ptsToUninit (allocaBase 0 + 760#64) 16 ∗ ptsToUninit (allocaBase 0 + 776#64) 16 ∗
       ptsToUninit (allocaBase 0 + 792#64) 16 ∗ ptsToUninit (allocaBase 0 + 808#64) 16 ∗
       ptsToUninit (allocaBase 0 + 824#64) 16 ∗ ptsToUninit (allocaBase 0 + 840#64) 8 ∗
       ptsToUninit (allocaBase 0 + 848#64) 8 ∗ ptsToUninit (allocaBase 0 + 856#64) 24 ∗
       ptsToUninit (allocaBase 0 + 880#64) 8 ∗ ptsToUninit (allocaBase 0 + 888#64) 16 ∗
       ptsToUninit (allocaBase 0 + 904#64) 992) := by
    rw [uninit_off_split (allocaBase 0) 248 328 1320, uninit_off_split (allocaBase 0) 576 8 1312,
      uninit_off_split (allocaBase 0) 584 32 1280, uninit_off_split (allocaBase 0) 616 16 1264,
      uninit_off_split (allocaBase 0) 632 16 1248, uninit_off_split (allocaBase 0) 648 16 1232,
      uninit_off_split (allocaBase 0) 664 16 1216, uninit_off_split (allocaBase 0) 680 16 1200,
      uninit_off_split (allocaBase 0) 696 16 1184, uninit_off_split (allocaBase 0) 712 16 1168,
      uninit_off_split (allocaBase 0) 728 16 1152, uninit_off_split (allocaBase 0) 744 16 1136,
      uninit_off_split (allocaBase 0) 760 16 1120, uninit_off_split (allocaBase 0) 776 16 1104,
      uninit_off_split (allocaBase 0) 792 16 1088, uninit_off_split (allocaBase 0) 808 16 1072,
      uninit_off_split (allocaBase 0) 824 16 1056, uninit_off_split (allocaBase 0) 840 8 1048,
      uninit_off_split (allocaBase 0) 848 8 1040, uninit_off_split (allocaBase 0) 856 24 1016,
      uninit_off_split (allocaBase 0) 880 8 1008, uninit_off_split (allocaBase 0) 888 16 992]
  rw [hsp0, hsp176, hsp224, hsp248]
  clear hsp0 hsp176 hsp224 hsp248
  iDestruct ha0_0 as [hg0 [hb94u [hg144 hwa8u]]]
  iDestruct ha0_176 as [hg176 [h180u [h184u [hg192 hwd8u]]]]
  iDestruct ha0_224 as [hg224 h232u]
  iDestruct ha0_248 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u
    [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94⟩
  iMaterialize hwa8u as ⟨%wa8bs, %hwa8bs, hwa8p⟩
  iMaterialize hwd8u as ⟨%wd8bs, %hwd8bs, hwd8p⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250⟩
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360m⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  iCombine hctx hsretU hpb hheap hcrk hcmk hcore hg0 hb94 hg144 hwa8p hg176 hg192 hwd8p hg224 hs100 hg576 hu250 h616u h632u h648u hg848 hu360m hg904 h1896 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_289
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K289 %hK289
  v2_auto_steps
  rw [hK289]; clear hK289; iIntros hKeep
  v2_term spqrStatesFromPb_ir_289
  v2_jump_fast
  -- Assemble s360, s770, and V2OkStageGaps before delegating B290..B429 to arm5_ok_290
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hcrk] hcmk] hcore] hg0] hb94] hg144] hwa8p] hg176] hg192] hwd8p] hg224] hs100] hg576] hu250] h616u] h632u] h648u] hg848] hu360m] hg904] h1896] hg2296]
  iCombine h856 hu360m h888 as hs360_all
  have hs360lo_len : (writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))).length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)) (off := 15) (by rw [hu360lo, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes128_length]; decide)).trans (h1.trans hu360lo)
  have hs360hi_len : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))).length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)) (off := 0) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  set b856 : List (BitVec 8) :=
    writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))
  set b888 : List (BitVec 8) :=
    writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))
  have hs360_ent : ((ptsTo (allocaBase 0 + 856#64) .full b856 ∗ ptsTo (allocaBase 0 + 880#64) .full u360m) ∗
      ptsTo (allocaBase 0 + 888#64) .full b888) ⊢ ptsTo (allocaBase 0 + 856#64) .full (b856 ++ u360m ++ b888) := by
    iStart as [[a b] c]
    iApply (v2_stage_merge_s360 (allocaBase 0) b856 u360m b888 hs360lo_len hu360m hs360hi_len); iFrame!
  iDestruct (hs360_ent) with [hs360_all] as hs360
  iCombine h1896 hmidP h2280 h2288 as hdec400_all
  have hdec400_ent : (((ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full mid376) ∗
      ptsTo (allocaBase 0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))) ∗
      ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 wDone)) ⊢
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) := by
    iStart as [[[a b] c] d]
    have h4 := v2_polyDec_merge_400 (allocaBase 0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h4
    iApply (h4); iFrame!
  iDestruct (hdec400_ent) with [hdec400_all] as hdec400
  iCombine hdec400 hg2296 as hdec416
  iMod (v2_split_400_to_s770 (allocaBase 0)
      (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
      (by simp [hmid])) with [hdec416] as [hs770 hg1936]
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 dstMk)) with [h168] as h168u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 u.epoch)) with [h216] as h216u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) with [h240] as h240u
  iDestruct (uninit_off_merge2 (allocaBase 0) 168 8 4) with [h168u hg176] as hg168
  iDestruct (uninit_off_merge2 (allocaBase 0) 216 8 8) with [h216u hg224] as hg216
  iApply (arm5_ok_290 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a rhdr dec cap0
    dstRk dstMk x27 x22 mid376 b94 wa8bs wd8bs s100 u250 u360lo u360m u360hi wDone pa sa
    hab hsret hpb huc hauth hrhdr hptsN hdec hmid hwDone hb94 hwa8bs hwd8bs hs100 hu250 hu360lo hu360m hu360hi hpa hsa)
  dsimp only [V2OkStageGaps]; iFrame!

private theorem arm5_after_auth_286 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (dstRk dstMk x23 x27 x20 x22 w28 : BitVec 64) (v8 : BitVec 128)
    (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (hpa_dec : optDecPhys deps v.receivingHdr ≤ pa)
    (hsa_dec : optDecSlots deps v.receivingHdr ≤ sa)
    (hpa_rem : physAvail - statesFromPbPhysNeed deps pb ≤ pa - optDecPhys deps v.receivingHdr)
    (hsa_rem : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa - optDecSlots deps v.receivingHdr)
    (hdec_rel : match v.receivingHdr with
      | none => x23 = vecNoneNicheWord
      | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
          capPts < 2 ^ 63 ∧ rhdr.ptsNeeded = 0x30#32 ∧ pad7.length = 7 ∧
          x23 = BitVec.ofNat 64 capPts ∧ x27 = BitVec.ofNat 64 rhdr.pts.length ∧
          v8.truncate 64 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
          w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0) :
    (ctx ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜x23 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts x20) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 168 ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 232#64) 8 ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      ptsToUninit (allocaBase 0 + 248#64) 2064 ∗
      ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 286 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 x23, .i64 sretPtr,
             .i64 (BitVec.ofNat 64 a.macKey.length), .i64 x27, .i64 x20, .v128 v8, .i64 x22] := by
  iStart as [#hctx hcrk hcmk hdec hsretU hpb hheap ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 ha0_248 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_286]
  wp_br_false (addPState_eq_false_of_lt63 hrk63)
  -- B287: check receivingHdr niche (`x23 + 1 == 0`)
  cases hrh : v.receivingHdr with
  | none =>
    simp only [hrh] at hdec_rel hpa_rem hsa_rem ⊢
    subst hdec_rel
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb, hrh,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
        decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
    have hpa' : physAvail - statesFromPbPhysNeed deps pb ≤ pa := by simpa [optDecPhys] using hpa_rem
    have hsa' : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa := by simpa [optDecSlots] using hsa_rem
    wp_steps; dsimp only [spqrStatesFromPb_ir_287]
    wp_br_t
    -- Forget scratch slots outside `a0 + 168`
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 u.epoch)) with [h216] as h216u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) (leBytes64 dstRk)) with [h224] as h224u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) with [h240] as h240u
    iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w28)) with [ha1] as ha1u
    rw [leBytes64_length]
    iDestruct (uninit_off_merge2 (allocaBase 0) 176 40 8) with [ha0_176 h216u] as hm1
    iDestruct (uninit_off_merge2 (allocaBase 0) 176 48 8) with [hm1 h224u] as hm2
    iDestruct (uninit_off_merge2 (allocaBase 0) 176 56 8) with [hm2 ha0_232] as hm3
    iDestruct (uninit_off_merge2 (allocaBase 0) 176 64 8) with [hm3 h240u] as hm4
    iDestruct (uninit_off_merge2 (allocaBase 0) 176 72 2064) with [hm4 ha0_248] as ha0b
    -- B350: dealloc dstRk if rk.length ≠ 0
    by_cases hrk0 : a.rootKey.length = 0
    · dsimp only [ClonedVecBuf]; simp only [hrk0, ↓reduceIte]
      iDestruct hcrk as [%_h hcrkE]
      wp_steps; dsimp only [spqrStatesFromPb_ir_350]
      wp_br_t
      iApply (arm5_err_352 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ dstMk a.macKey pa sa hsret herr hpa' hsa' rfl hmk63)
      dsimp only [ClonedVecBuf]; iFrame!
    · have hne : (BitVec.ofNat 64 a.rootKey.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hrk0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
      dsimp only [ClonedVecBuf]; simp only [hrk0, ↓reduceIte]
      iDestruct hcrk as [%hrk_p [hpts hblk]]
      wp_steps; dsimp only [spqrStatesFromPb_ir_350]
      wp_br_false hne
      wp_steps
      iMod (ptsTo_uninit_of_full dstRk a.rootKey) with [hpts] as hu
      v2_dealloc hctx, deps, dstRk, a.rootKey.length, pa, sa, hu, hblk, hheap, hrk_p.1
      wp_steps; dsimp only [spqrStatesFromPb_ir_351]; wp_jump
      iApply (arm5_err_352 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ dstMk a.macKey pa sa hsret herr hpa' hsa' rfl hmk63)
      dsimp only [ClonedVecBuf]; iFrame!
  | some rhdr =>
    simp only [hrh, optDecPhys, optDecSlots] at hdec_rel hpa_dec hsa_dec hpa_rem hsa_rem ⊢
    rcases hdec_rel with ⟨capPts, pad7, hcap63, hptsN, hpad7, rfl, rfl, hv8, hw28⟩
    iDestruct hdec as ⟨%capPts', %heq, hnv⟩
    dsimp only [NestedVecHeap]
    iDestruct hnv as [%hnv_p hbuf]
    have hc_eq : capPts = capPts' := by
      have h1 : (BitVec.ofNat 64 capPts).toNat = (BitVec.ofNat 64 capPts').toNat := congrArg BitVec.toNat heq
      rcases hnv_p with ⟨_, hc24, _, _, _⟩
      simp only [BitVec.toNat_ofNat] at h1
      omega
    subst hc_eq
    wp_steps; dsimp only [spqrStatesFromPb_ir_287]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    -- B288: assemble ProtoPolyDecoderOwn at a0+1400..1440 and call PolyDecoder::from_pb
    have hsp248 : ptsToUninit (allocaBase 0 + 248#64) 2064 =
        (ptsToUninit (allocaBase 0 + 248#64) 1152 ∗
         ptsToUninit (allocaBase 0 + 1400#64) 8 ∗ ptsToUninit (allocaBase 0 + 1408#64) 8 ∗
         ptsToUninit (allocaBase 0 + 1416#64) 8 ∗ ptsToUninit (allocaBase 0 + 1424#64) 8 ∗
         ptsToUninit (allocaBase 0 + 1432#64) 8 ∗ ptsToUninit (allocaBase 0 + 1440#64) 456 ∗
         ptsToUninit (allocaBase 0 + 1896#64) 400 ∗ ptsToUninit (allocaBase 0 + 2296#64) 16) := by
      rw [uninit_off_split (allocaBase 0) 248 1152 912, uninit_off_split (allocaBase 0) 1400 8 904,
        uninit_off_split (allocaBase 0) 1408 8 896, uninit_off_split (allocaBase 0) 1416 8 888,
        uninit_off_split (allocaBase 0) 1424 8 880, uninit_off_split (allocaBase 0) 1432 8 872,
        uninit_off_split (allocaBase 0) 1440 456 416, uninit_off_split (allocaBase 0) 1896 400 16]
    rw [hsp248]
    iDestruct ha0_248 as [hg248 [h1400u [h1408u [h1416u [h1424u [h1432u [hg1440 [h1896u hg2296]]]]]]]]
    iCombine hcrk hcmk hbuf hsretU hpb ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 hg248 hg1440 h1896u hg2296 hheap as hKeep288
    wp_block
    rw [(List.take_append_drop 16 spqrStatesFromPb_ir_288.ops).symm]
    iApply (wpOpsG_append _ _)
    iApply (wpOps_frame_opaque); iFrame [hKeep288]; iIntros %K288 %hK288
    conv => arg -1; pattern (spqrStatesFromPb_ir_288.ops.take 16); repeat (whnf; congr; · rfl); try whnf
    wp_steps; rw [alloca1_sub8_eq]; wp_steps
    rw [hK288]; iIntros hKeep288
    iDestruct hKeep288 as [[[[[[[[[[[[[[[[hcrk hcmk] hbuf] hsretU] hpb] ha0_0] h168] ha0_176] h216] h224] ha0_232] h240] hg248] hg1440] h1896u] hg2296] hheap]
    -- Pack ProtoPolyDecoderOwn at a0 + 1400#64
    have hab0 : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
    have h1400_bnd : (allocaBase 0 + 1400#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hab0 (by decide)
    have h1896_bnd : (allocaBase 0 + 1896#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hab0 (by decide)
    have h1424_eq : ptsTo (allocaBase 0 + 1424#64) .full (leBytes64 (v8.truncate 64)) =
        (ptsToU32 ((allocaBase 0 + 1400#64) + 0x18#64) .full rhdr.ptsNeeded ∗
         ptsToU32 ((allocaBase 0 + 1400#64) + 0x1c#64) .full rhdr.polys) := by
      rw [hv8]; have h := (u64_pair32_eq (allocaBase 0 + 1424#64) rhdr.ptsNeeded rhdr.polys).symm
      dsimp only [ptsToU64] at h
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
    have h1432_eq : ptsTo (allocaBase 0 + 1432#64) .full (leBytes64 w28) =
        (ptsToU8 ((allocaBase 0 + 1400#64) + 0x20#64) .full (if rhdr.isComplete then 1#8 else 0#8) ∗
         ptsTo ((allocaBase 0 + 1400#64) + 0x21#64) .full pad7) := by
      rw [hw28]; have h := (u64_u8_pad7_eq (allocaBase 0 + 1432#64) (if rhdr.isComplete then 1#8 else 0#8) pad7 hpad7).1.symm
      dsimp only [ptsToU64] at h
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
    rw [h1424_eq, h1432_eq]; clear h1424_eq h1432_eq hsp248
    have hdpb : (ptsTo (allocaBase 0 + 1400#64) .full (leBytes64 (BitVec.ofNat 64 capPts)) ∗
        ptsTo (allocaBase 0 + 1408#64) .full (leBytes64 x20) ∗
        ptsTo (allocaBase 0 + 1416#64) .full (leBytes64 (BitVec.ofNat 64 rhdr.pts.length)) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block x20 .full rhdr.pts ∗
          ptsToUninit (x20 + BitVec.ofNat 64 (rhdr.pts.length * 24)) ((capPts - rhdr.pts.length) * 24) ∗
          m.Block x20 (capPts * 24)) ∗
        (ptsToU32 ((allocaBase 0 + 1400#64) + 0x18#64) .full rhdr.ptsNeeded ∗
         ptsToU32 ((allocaBase 0 + 1400#64) + 0x1c#64) .full rhdr.polys) ∗
        (ptsToU8 ((allocaBase 0 + 1400#64) + 0x20#64) .full (if rhdr.isComplete then 1#8 else 0#8) ∗
         ptsTo ((allocaBase 0 + 1400#64) + 0x21#64) .full pad7)) ⊢
        ProtoPolyDecoderOwn m.Block (allocaBase 0 + 1400#64) .full (pbToProtoPolyDecoder rhdr) := by
      iStart as [hc [hb [hl [hbf [[hp1 hp2] [hc1 hc2]]]]]]
      dsimp only [ProtoPolyDecoderOwn, SpqrNestedByteVecOwn, pbToProtoPolyDecoder]
      iExists pad7; iSplit; · exact ⟨h1400_bnd, hpad7⟩
      iSplitL [hc hb hl hbf]
      · iExists capPts; iExists x20; iSplit
        · exact ⟨by omega, hnv_p.1, hnv_p.2.1, hnv_p.2.2.1, hnv_p.2.2.2.1, hnv_p.2.2.2.2⟩
        · simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; iFrame!
      · iFrame!
    iDestruct (hdpb) with [h1400u h1408u h1416u hbuf h1424u h1432u] as hdpbOwn
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rhdr)
    conv => arg -1; pattern (spqrStatesFromPb_ir_288.ops.drop 16); whnf
    iDestruct (polyDecFromPbV2_fnSpecAt deps (allocaBase 0 + 1896#64) (allocaBase 0 + 1400#64)
      (pbToProtoPolyDecoder rhdr) decRes pa sa) with [#hctx] as #hpdec
    wp_call
    dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    iSplitL [h1896u hdpbOwn hheap]
    · iSplit; · exact ⟨rfl, rfl, hdecRes, h1896_bnd, h1400_bnd, hpa_dec, hsa_dec⟩
      · iFrame!
    iIntros ⟨%pa1, %sa1, %hbud1, hdecOut, h1400u, hheap⟩
    iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w28)) with [ha1] as ha1u
    rw [leBytes64_length]
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) (leBytes64 dstRk)) with [h224] as h224u
    iDestruct (uninit_off_merge2 (allocaBase 0) 248 1152 40) with [hg248 h1400u] as hm1
    iDestruct (uninit_off_merge2 (allocaBase 0) 248 1192 456) with [hm1 hg1440] as hg248_1648
    cases decRes with
    | error derr =>
      dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iDestruct hdecOut as [%hdec_b [htag [htb hrem391]]]
      wp_steps; dsimp only [spqrStatesFromPb_ir_288]
      wp_br_t
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1896#64) (leBytes64 vecNoneNicheWord)) with [htag] as h1896a
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1904#64) [StatesDefs.polyErrTagByte derr]) with [htb] as h1896b
      rw [leBytes64_length]
      have h1896_m : (ptsToUninit (allocaBase 0 + 1896#64) 8 ∗
          ptsToUninit (allocaBase 0 + 1904#64) 1 ∗
          ptsToUninit (allocaBase 0 + 1905#64) 391) ⊢
          ptsToUninit (allocaBase 0 + 1896#64) 400 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split (allocaBase 0) 1896 8 392, uninit_off_split (allocaBase 0) 1904 1 391]
      iDestruct (h1896_m) with [h1896a h1896b hrem391] as h1896u
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 u.epoch)) with [h216] as h216u
      iDestruct (uninit_off_merge2 (allocaBase 0) 1896 400 16) with [h1896u hg2296] as h1896_416
      iDestruct (uninit_off_merge2 (allocaBase 0) 248 1648 416) with [hg248_1648 h1896_416] as ha0_248_all
      iDestruct (uninit_off_merge2 (allocaBase 0) 176 40 8) with [ha0_176 h216u] as hmA
      iDestruct (uninit_off_merge2 (allocaBase 0) 176 48 8) with [hmA h224u] as hmB
      iDestruct (uninit_off_merge2 (allocaBase 0) 176 56 8) with [hmB ha0_232] as hmC
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
          decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      have hpa1 : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := Nat.le_trans hpa_rem hbud1.1
      have hsa1 : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := Nat.le_trans hsa_rem hbud1.2
      wp_steps
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) with [h240] as h240u
      iDestruct (uninit_off_merge2 (allocaBase 0) 176 64 8) with [hmC h240u] as hmD
      iDestruct (uninit_off_merge2 (allocaBase 0) 176 72 2064) with [hmD ha0_248_all] as ha0b
      by_cases hrk0 : a.rootKey.length = 0
      · dsimp only [ClonedVecBuf]; simp only [hrk0, ↓reduceIte]
        iDestruct hcrk as [%_h hcrkE]
        dsimp only [spqrStatesFromPb_ir_451]; wp_br_t
        iApply (arm5_err_453 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ dstMk a.macKey pa1 sa1 hsret herr hpa1 hsa1 rfl hmk63)
        dsimp only [ClonedVecBuf]; iFrame!
      · have hne : (BitVec.ofNat 64 a.rootKey.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          exact hrk0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
        dsimp only [ClonedVecBuf]; simp only [hrk0, ↓reduceIte]
        iDestruct hcrk as [%hrk_p [hpts hblk]]
        dsimp only [spqrStatesFromPb_ir_451]; wp_br_false hne
        wp_steps
        iMod (ptsTo_uninit_of_full dstRk a.rootKey) with [hpts] as hu
        v2_dealloc hctx, deps, dstRk, a.rootKey.length, pa1, sa1, hu, hblk, hheap, hrk_p.1
        wp_steps; dsimp only [spqrStatesFromPb_ir_452]; wp_jump
        iApply (arm5_err_453 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ dstMk a.macKey pa1 sa1 hsret herr hpa1 hsa1 rfl hmk63)
        dsimp only [ClonedVecBuf]; iFrame!
    | ok dec =>
      dsimp only [PolyDecoderFromPbOutOwn]
      iDestruct (unpack_polyDecoderOwn m.Block (allocaBase 0 + 1896#64) dec) with [hdecOut] as
        ⟨%cap0, %mid376, %pad7d, %hpDec, h1896, hmidP, h2280, h2288b, h2289p, hcore⟩
      rcases hpDec with ⟨_, hcap0_63, hmid_len, hpad7d_len⟩
      have h2288_eq : (ptsToU8 ((allocaBase 0 + 1896#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
          ptsTo ((allocaBase 0 + 1896#64) + 0x189#64) .full pad7d) =
          ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: pad7d) 0)) := by
        have h := (u64_u8_pad7_eq (allocaBase 0 + 2288#64) (if dec.isComplete then 1#8 else 0#8) pad7d hpad7d_len).1
        dsimp only [ptsToU64] at h
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
      have h2288_ent : (ptsToU8 ((allocaBase 0 + 1896#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
          ptsTo ((allocaBase 0 + 1896#64) + 0x189#64) .full pad7d) ⊢
          ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: pad7d) 0)) :=
        Entails.of_eq h2288_eq
      iDestruct (h2288_ent) with [h2288b h2289p] as h2288
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      wp_steps; dsimp only [spqrStatesFromPb_ir_288]
      wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      iDestruct (uninit_off_merge2 (allocaBase 0) 224 8 8) with [h224u ha0_232] as ha0_224_16
      have hwDone : (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: pad7d) 0).truncate 8 =
          if dec.isComplete then 1#8 else 0#8 :=
        (u64_u8_pad7_eq (allocaBase 0 + 2288#64) (if dec.isComplete then 1#8 else 0#8) pad7d hpad7d_len).2
      iApply (arm5_ok_289 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a rhdr dec cap0 dstRk dstMk
        (BitVec.ofNat 64 rhdr.pts.length) x22 mid376 _ pa1 sa1 hab hsret hpb huc hauth hrh hptsN hdecRes
        hmid_len hwDone (Nat.le_trans hpa_rem hbud1.1) (Nat.le_trans hsa_rem hbud1.2))
      iFrame!

private theorem arm5_free_auth_282 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w10 w18 w20 w28 w38 w50 dstRk dstMk : BitVec 64) (v8b : BitVec 128)
    (pa2 sa2 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (hcr63 : capRk < 2 ^ 63) (hcm63 : capMk < 2 ^ 63)
    (hleR : a.rootKey.length ≤ capRk) (hleM : a.macKey.length ≤ capMk)
    (hneR : w38 ≠ 0#64) (hneM : w50 ≠ 0#64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hdec_p : match v.receivingHdr with
      | none => w08 = vecNoneNicheWord
      | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
          capPts < 2 ^ 63 ∧ pad7.length = 7 ∧
          w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
          w20 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
          w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 ∧
          word32OfBytesLE (readSlice (leBytes64 w20) 0 4) 0 = rhdr.ptsNeeded)
    (hv8b : v8b.truncate 64 = w20)
    (hpa2d : optDecPhys deps v.receivingHdr ≤ pa2) (hsa2d : optDecSlots deps v.receivingHdr ≤ sa2)
    (hpa2r : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - optDecPhys deps v.receivingHdr)
    (hsa2r : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - optDecSlots deps v.receivingHdr) :
    (ctx ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      (if capRk = 0 then emp else ptsTo w38 .full a.rootKey ∗
        ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block w38 capRk) ∗
      (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
        ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk) ∗
      (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2 ∗
      ptsToUninit (allocaBase 0) 168 ∗ ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗ ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      ptsToUninit (allocaBase 0 + 248#64) 2064 ∗ ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 282 [.i64 (BitVec.ofNat 64 capRk), .i64 (BitVec.ofNat 64 capMk), .i64 w38,
             .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w50, .i64 w08, .i64 sretPtr,
             .i64 (BitVec.ofNat 64 a.macKey.length), .i64 w18, .i64 w10, .v128 v8b] := by
  have hb284 : ∀ (v8c : BitVec 128), v8c.truncate 64 = w20 →
      (ctx ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
          ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk) ∗
        (match v.receivingHdr with
          | none => emp
          | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2 ∗
        ptsToUninit (allocaBase 0) 168 ∗ ptsTo (allocaBase 0 + 168#64) .full (leBytes64 dstMk) ∗
        ptsToUninit (allocaBase 0 + 176#64) 40 ∗ ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
        ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
        ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
        ptsToUninit (allocaBase 0 + 248#64) 2064 ∗ ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 284 [.i64 (BitVec.ofNat 64 capMk), .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w50,
             .i64 w08, .i64 sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length), .i64 w18, .i64 w10, .v128 v8c] := by
    intro v8c hv8c
    have hdec_rel286 : ∀ (v8f : BitVec 128), v8f.truncate 64 = w20 →
        match v.receivingHdr with
        | none => w08 = vecNoneNicheWord
        | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
            capPts < 2 ^ 63 ∧ rhdr.ptsNeeded = 0x30#32 ∧ pad7.length = 7 ∧
            w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
            v8f.truncate 64 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
            w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 := by
      intro v8f hv8f
      cases hrh : v.receivingHdr with
      | none => simpa [hrh] using hdec_p
      | some rhdr =>
        simp only [hrh] at hdec_p hptsN_ok
        rcases hdec_p with ⟨c, p7, hc, hp7, hw08, hw18, hw20, hw28, _⟩
        exact ⟨c, p7, hc, hptsN_ok, hp7, hw08, hw18, hv8f.trans hw20, hw28⟩
    iStart as [#hctx hcrk hcmk hbm hdecH hsretU hpb hheap ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 ha0_248 ha1]
    by_cases hcM0 : capMk = 0
    · subst hcM0
      wp_steps; dsimp only [spqrStatesFromPb_ir_284]; wp_br_t
      iApply (arm5_after_auth_286 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
        dstRk dstMk w08 w18 w10 w50 w28 v8c pa2 sa2 hab hsret hpb huc_c ha_c hrk63 hmk63
        hpa2d hsa2d hpa2r hsa2r (hdec_rel286 v8c hv8c))
      iFrame!
    · have hne : (BitVec.ofNat 64 capMk == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hcM0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
      simp only [hcM0, ↓reduceIte]
      iDestruct hbm as [hptsM [huM hblkM]]
      wp_steps; dsimp only [spqrStatesFromPb_ir_284]; wp_br_false hne
      wp_steps
      iMod (ptsTo_uninit_of_full w50 a.macKey) with [hptsM] as huM1
      have hmM : (ptsToUninit w50 a.macKey.length ∗ ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length)) ⊢
          ptsToUninit w50 capMk := by
        rw [← ptsToUninit_add (addr := w50) (m := a.macKey.length) (n := capMk - a.macKey.length) (by omega),
          Nat.add_sub_cancel' hleM]; exact Entails.rfl
      iDestruct (hmM) with [huM1 huM] as huMall
      v2_dealloc hctx, deps, w50, capMk, pa2, sa2, huMall, hblkM, hheap, hneM
      wp_steps; dsimp only [spqrStatesFromPb_ir_285]; wp_jump
      iApply (arm5_after_auth_286 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
        dstRk dstMk w08 w18 w10 w50 w28 _ pa2 sa2 hab hsret hpb huc_c ha_c hrk63 hmk63
        hpa2d hsa2d hpa2r hsa2r (hdec_rel286 _ (by rw [fmov_roundtrip_trunc64, hv8c])))
      iFrame!
  iStart as [#hctx hcrk hcmk hbr hbm hdecH hsretU hpb hheap ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 ha0_248 ha1]
  by_cases hcR0 : capRk = 0
  · subst hcR0
    wp_steps; dsimp only [spqrStatesFromPb_ir_282]; wp_br_t
    iApply (hb284 v8b hv8b); iFrame!
  · have hne : (BitVec.ofNat 64 capRk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hcR0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
    simp only [hcR0, ↓reduceIte]
    iDestruct hbr as [hptsR [huR hblkR]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_282]; wp_br_false hne
    wp_steps
    iMod (ptsTo_uninit_of_full w38 a.rootKey) with [hptsR] as huR1
    have hmR : (ptsToUninit w38 a.rootKey.length ∗ ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length)) ⊢
        ptsToUninit w38 capRk := by
      rw [← ptsToUninit_add (addr := w38) (m := a.rootKey.length) (n := capRk - a.rootKey.length) (by omega),
        Nat.add_sub_cancel' hleR]; exact Entails.rfl
    iDestruct (hmR) with [huR1 huR] as huRall
    v2_dealloc hctx, deps, w38, capRk, pa2, sa2, huRall, hblkR, hheap, hneR
    wp_steps; dsimp only [spqrStatesFromPb_ir_283]; wp_jump
    iApply (hb284 _ (by rw [fmov_roundtrip_trunc64, hv8b]))
    iFrame!

private theorem arm5_clone_mk_278 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w10 w18 w20 w28 w38 w50 dstRk : BitVec 64) (v8a : BitVec 128) (pa1 sa1 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hcr63 : capRk < 2 ^ 63) (hcm63 : capMk < 2 ^ 63)
    (hleR : a.rootKey.length ≤ capRk) (hleM : a.macKey.length ≤ capMk)
    (hneR : w38 ≠ 0#64) (hneM : w50 ≠ 0#64) (hbM : w50.toNat + capMk ≤ 2 ^ 64)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hdec_p : match v.receivingHdr with
      | none => w08 = vecNoneNicheWord
      | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
          capPts < 2 ^ 63 ∧ pad7.length = 7 ∧
          w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
          w20 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
          w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 ∧
          word32OfBytesLE (readSlice (leBytes64 w20) 0 4) 0 = rhdr.ptsNeeded)
    (hv8a : v8a.truncate 64 = w20)
    (hpa1 : pa1 = physAvail - optAllocPhysCost a.rootKey.length)
    (hsa1 : sa1 = slotsAvail - optAllocSlotsCost a.rootKey.length) :
    (ctx ∗ ClonedVecBuf m dstRk a.rootKey ∗
      (if capRk = 0 then emp else ptsTo w38 .full a.rootKey ∗
        ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block w38 capRk) ∗
      (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
        ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk) ∗
      (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1 ∗
      ptsToUninit (allocaBase 0) 168 ∗ ptsToUninit (allocaBase 0 + 168#64) 8 ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗ ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
      ptsToUninit (allocaBase 0 + 240#64) 8 ∗ ptsToUninit (allocaBase 0 + 248#64) 2064 ∗
      ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 278 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
             .i64 (BitVec.ofNat 64 capRk), .i64 w50, .i64 (BitVec.ofNat 64 capMk), .i64 w38,
             .i64 w08, .i64 sretPtr, .i64 w18, .i64 w10, .v128 v8a] := by
  have hmax_a : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    simpa [V1StateAuthMaxOk, hpb, huc_c, OptAuthMaxOk, ha_c] using hmax
  have hrk63 : a.rootKey.length < 2 ^ 63 := by omega
  have hmk63 : a.macKey.length < 2 ^ 63 := by omega
  have hph_eq : statesFromPbPhysNeed deps pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys deps v.receivingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, optInlineAuthPhys, ha_c, inlineAuthPhysCost]
  have hsl_eq : statesFromPbSlotsNeed deps pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optDecSlots deps v.receivingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, optInlineAuthSlots, ha_c, inlineAuthSlotsCost]
  iStart as [#hctx hcrk hbr hbm hdecH hsretU hpb hheap ha0_0 h168u ha0_176 h216 h224 ha0_232 h240u ha0_248 ha1]
  wp_steps
  by_cases hmk0 : a.macKey.length = 0
  · dsimp only [spqrStatesFromPb_ir_278]
    have hmk_beq : (BitVec.ofNat 64 a.macKey.length == 0#64) = true := by rw [hmk0]; rfl
    wp_br_true hmk_beq
    wp_steps; dsimp only [spqrStatesFromPb_ir_281]; wp_jump
    rw [zext64_1_32]
    have hmk_p0 : optAllocPhysCost a.macKey.length = 0 := by simp [optAllocPhysCost, hmk0]
    have hmk_s0 : optAllocSlotsCost a.macKey.length = 0 := by simp [optAllocSlotsCost, hmk0]
    iApply (arm5_free_auth_282 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
      capRk capMk w08 w10 w18 w20 w28 w38 w50 dstRk 1#64 v8a pa1 sa1
      hab hsret hpb huc_c ha_c hcr63 hcm63 hleR hleM hneR hneM hrk63 hmk63 hptsN_ok hdec_p hv8a
      (by rw [hpa1]; rw [hmk_p0] at hph_eq; omega)
      (by rw [hsa1]; rw [hmk_s0] at hsl_eq; omega)
      (by rw [hpa1, hph_eq, hmk_p0]; omega)
      (by rw [hsa1, hsl_eq, hmk_s0]; omega))
    iFrame!; iApply (clonedVecBuf_empty m a.macKey hmk0); iPureIntro
  · have hne : (BitVec.ofNat 64 a.macKey.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hmk0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
    have hcM_ne : capMk ≠ 0 := by omega
    have hmk_p : optAllocPhysCost a.macKey.length = mallocPhysCost a.macKey.length := by simp [optAllocPhysCost, hmk0]
    have hmk_s : optAllocSlotsCost a.macKey.length = mallocSlotsCost a.macKey.length := by simp [optAllocSlotsCost, hmk0]
    simp only [hcM_ne, ↓reduceIte]
    iDestruct hbm as [hptsM [huM hblkM]]
    dsimp only [spqrStatesFromPb_ir_278]; wp_br_false hne
    wp_steps
    v2_shim hctx, deps
    wp_steps
    have hlen_n : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by
      simp only [BitVec.toNat_ofNat]; omega
    iDestruct (allocV2_fnSpecAt deps pa1 sa1) with [#hctx] as #halloc
    wp_call
    dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    rw [zext64_1_32, hlen_n]
    iSplitL [hheap]
    · iSplitL []
      · iPureIntro
        rw [hmk_p] at hph_eq; rw [hmk_s] at hsl_eq
        exact ⟨by omega, hmax_a.2, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      · iFrame!
    iIntros %dstMk [%hdstMk [hdstU [hdstB hheap]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_279]
    have hdstM_ne : (dstMk == 0#64) = false := beq_eq_false_iff_ne.mpr hdstMk.1
    wp_br_false hdstM_ne
    wp_steps
    iDestruct (memcpyV2_fnSpecAt deps .full a.macKey) with [#hctx] as #hmemcpy
    wp_call
    dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
    rw [hlen_n]
    iSplitL [hdstU hptsM]
    · iSplitL []
      · iPureIntro; exact ⟨rfl, hdstMk.2.2.2, by omega⟩
      · iFrame!
    iIntros %_r1 [hdstP [hptsM %_r2]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_280]; wp_jump
    have hcmk_p := clonedVecBuf_nonempty m dstMk a.macKey hmk0 hdstMk.1 hdstMk.2.2.2 hmk63
    iDestruct (hcmk_p) with [hdstP hdstB] as hcmk
    iApply (arm5_free_auth_282 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
      capRk capMk w08 w10 w18 w20 w28 w38 w50 dstRk dstMk _
      (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
      hab hsret hpb huc_c ha_c hcr63 hcm63 hleR hleM hneR hneM hrk63 hmk63 hptsN_ok hdec_p
      (by rw [fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, hv8a])
      (by rw [hpa1]; rw [hmk_p] at hph_eq; omega)
      (by rw [hsa1]; rw [hmk_s] at hsl_eq; omega)
      (by rw [hpa1, hph_eq, hmk_p]; omega)
      (by rw [hsa1, hsl_eq, hmk_s]; omega))
    simp only [hcM_ne, ↓reduceIte]; iFrame!

private theorem arm5_clone_auth_165 (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w10 w18 w20 w28 w38 w50 : BitVec 64)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hcr63 : capRk < 2 ^ 63) (hcm63 : capMk < 2 ^ 63)
    (hleR : a.rootKey.length ≤ capRk) (hleM : a.macKey.length ≤ capMk)
    (hneR : w38 ≠ 0#64) (hbR : w38.toNat + capRk ≤ 2 ^ 64)
    (hneM : w50 ≠ 0#64) (hbM : w50.toNat + capMk ≤ 2 ^ 64)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hdec_p : match v.receivingHdr with
      | none => w08 = vecNoneNicheWord
      | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
          capPts < 2 ^ 63 ∧ pad7.length = 7 ∧
          w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
          w20 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
          w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 ∧
          word32OfBytesLE (readSlice (leBytes64 w20) 0 4) 0 = rhdr.ptsNeeded) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail ∗
      (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) ∗
      (if capRk = 0 then emp else ptsTo w38 .full a.rootKey ∗
        ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block w38 capRk) ∗
      (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
        ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk) ∗
      ptsToUninit (allocaBase 0) 216 ∗ ptsTo (allocaBase 0 + 216#64) .full (leBytes64 u.epoch) ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 165 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
             .i64 w38, .i64 (BitVec.ofNat 64 capRk), .i64 w50, .i64 (BitVec.ofNat 64 capMk),
             .i64 w08, .i64 sretPtr, .i64 w18, .i64 w10, .v128 (w20.zeroExtend 128)] := by
  have hmax_a : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    simpa [V1StateAuthMaxOk, hpb, huc_c, OptAuthMaxOk, ha_c] using hmax
  have hrk63 : a.rootKey.length < 2 ^ 63 := by omega
  have hph_eq : statesFromPbPhysNeed deps pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys deps v.receivingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, optInlineAuthPhys, ha_c, inlineAuthPhysCost]
  have hsl_eq : statesFromPbSlotsNeed deps pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optDecSlots deps v.receivingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, optInlineAuthSlots, ha_c, inlineAuthSlotsCost]
  iStart as [#hctx hsretU hpb hheap hdecH hbufR hbufM ha0a h216 ha0b ha1]
  have hsp_a0a : ptsToUninit (allocaBase 0) 216 =
      (ptsToUninit (allocaBase 0) 168 ∗ ptsToUninit (allocaBase 0 + 168#64) 8 ∗
        ptsToUninit (allocaBase 0 + 176#64) 40) := by
    rw [uninit_0_split (allocaBase 0) 168 48, uninit_off_split (allocaBase 0) 168 8 40]
  have hsp_a0b : ptsToUninit (allocaBase 0 + 224#64) 2088 =
      (ptsToUninit (allocaBase 0 + 224#64) 8 ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
        ptsToUninit (allocaBase 0 + 240#64) 8 ∗ ptsToUninit (allocaBase 0 + 248#64) 2064) := by
    rw [uninit_off_split (allocaBase 0) 224 8 2080, uninit_off_split (allocaBase 0) 232 8 2072,
      uninit_off_split (allocaBase 0) 240 8 2064]
  rw [hsp_a0a, hsp_a0b]; clear hsp_a0a hsp_a0b
  iDestruct ha0a as [ha0_0 [h168u ha0_176]]
  iDestruct ha0b as [h224u [ha0_232 [h240u ha0_248]]]
  by_cases hrk0 : a.rootKey.length = 0
  · wp_steps; dsimp only [spqrStatesFromPb_ir_165]
    have hrk_beq : (BitVec.ofNat 64 a.rootKey.length == 0#64) = true := by rw [hrk0]; rfl
    wp_br_true hrk_beq
    wp_steps; dsimp only [spqrStatesFromPb_ir_277]; wp_jump
    rw [zext64_1_32]
    iApply (arm5_clone_mk_278 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
      capRk capMk w08 w10 w18 w20 w28 w38 w50 1#64 (w20.zeroExtend 128) physAvail slotsAvail
      hab hsret hpb huc_c ha_c hmax hphys hslots hcr63 hcm63 hleR hleM hneR hneM hbM hptsN_ok hdec_p
      (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
      (by simp [optAllocPhysCost, hrk0]) (by simp [optAllocSlotsCost, hrk0]))
    iFrame!; iApply (clonedVecBuf_empty m a.rootKey hrk0); iPureIntro
  · have hne : (BitVec.ofNat 64 a.rootKey.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hrk0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
    have hcR_ne : capRk ≠ 0 := by omega
    have hrk_p : optAllocPhysCost a.rootKey.length = mallocPhysCost a.rootKey.length := by simp [optAllocPhysCost, hrk0]
    have hrk_s : optAllocSlotsCost a.rootKey.length = mallocSlotsCost a.rootKey.length := by simp [optAllocSlotsCost, hrk0]
    simp only [hcR_ne, ↓reduceIte]
    iDestruct hbufR as [hptsR [huR hblkR]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_165]; wp_br_false hne
    wp_steps
    v2_shim hctx, deps
    wp_steps
    have hlen_n : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by
      simp only [BitVec.toNat_ofNat]; omega
    iDestruct (allocV2_fnSpecAt deps physAvail slotsAvail) with [#hctx] as #halloc
    wp_call
    dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    rw [zext64_1_32, hlen_n]
    iSplitL [hheap]
    · iSplitL []
      · iPureIntro
        rw [hrk_p] at hph_eq; rw [hrk_s] at hsl_eq
        exact ⟨by omega, hmax_a.1, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      · iFrame!
    iIntros %dstRk [%hdstRk [hdstU [hdstB hheap]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_166]
    have hdstR_ne : (dstRk == 0#64) = false := beq_eq_false_iff_ne.mpr hdstRk.1
    wp_br_false hdstR_ne
    wp_steps
    iDestruct (memcpyV2_fnSpecAt deps .full a.rootKey) with [#hctx] as #hmemcpy
    wp_call
    dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
    rw [hlen_n]
    iSplitL [hdstU hptsR]
    · iSplitL []
      · iPureIntro; exact ⟨rfl, hdstRk.2.2.2, by omega⟩
      · iFrame!
    iIntros %_r1 [hdstP [hptsR %_r2]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_167]; wp_jump
    have hcrk_p := clonedVecBuf_nonempty m dstRk a.rootKey hrk0 hdstRk.1 hdstRk.2.2.2 hrk63
    iDestruct (hcrk_p) with [hdstP hdstB] as hcrk
    iApply (arm5_clone_mk_278 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
      capRk capMk w08 w10 w18 w20 w28 w38 w50 dstRk _
      (physAvail - mallocPhysCost a.rootKey.length) (slotsAvail - mallocSlotsCost a.rootKey.length)
      hab hsret hpb huc_c ha_c hmax hphys hslots hcr63 hcm63 hleR hleM hneR hneM hbM hptsN_ok hdec_p
      (by rw [fmov_roundtrip_trunc64, fmov_roundtrip_trunc64, fmov_roundtrip_trunc64]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
      (by simp [optAllocPhysCost, hrk0]) (by simp [optAllocSlotsCost, hrk0]))
    simp only [hcR_ne, ↓reduceIte]; iFrame!

private theorem arm5_auth_128 (w08 w10 w18 w20 w28 w30 w38 w40 w48 w50 w58 w60 : BitVec 64)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hdec_p : match v.receivingHdr with
      | none => w08 = vecNoneNicheWord
      | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
          capPts < 2 ^ 63 ∧ pad7.length = 7 ∧
          w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
          w20 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
          w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 ∧
          word32OfBytesLE (readSlice (leBytes64 w20) 0 4) 0 = rhdr.ptsNeeded)
    (huc_p : match v.uc with
      | none => w30 = nicheMinus2Word
      | some u => match u.auth with
        | none => w30 = vecNoneNicheWord
        | some a => ∃ capRk capMk : Nat,
            capRk < 2 ^ 63 ∧ capMk < 2 ^ 63 ∧
            w30 = BitVec.ofNat 64 capRk ∧ w40 = BitVec.ofNat 64 a.rootKey.length ∧
            w48 = BitVec.ofNat 64 capMk ∧ w58 = BitVec.ofNat 64 a.macKey.length ∧
            w60 = u.epoch ∧ a.rootKey.length ≤ capRk ∧ a.macKey.length ≤ capMk ∧
            w38 ≠ 0#64 ∧ w38.toNat + capRk ≤ 2 ^ 64 ∧ w50 ≠ 0#64 ∧ w50.toNat + capMk ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail ∗
      (match v.receivingHdr with
        | none => emp
        | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) ∗
      (match v.uc with
        | none => emp
        | some u => match u.auth with
          | none => emp
          | some a => ∃ₛ capRk capMk : Nat,
              ⌜capRk < 2 ^ 63 ∧ capMk < 2 ^ 63 ∧ w30 = BitVec.ofNat 64 capRk ∧ w48 = BitVec.ofNat 64 capMk⌝ ∗
              (if capRk = 0 then emp else ptsTo w38 .full a.rootKey ∗
                ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block w38 capRk) ∗
              (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
                ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk)) ∗
      ptsToUninit (allocaBase 0) 216 ∗ ptsTo (allocaBase 0 + 216#64) .full (leBytes64 w60) ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsTo (allocaBase 1) .full (leBytes64 w28)) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 128 [.i64 w30, .i64 w40, .i64 w08, .i64 w58, .i64 w38, .i64 sretPtr,
             .i64 w18, .i64 w10, .i64 w50, .i64 w48, .v128 (w20.zeroExtend 128)] := by
  iStart as [#hctx hsretU hpb hheap hdecH hucH ha0a h216 ha0b ha1]
  have hdec_err_rel : match v.receivingHdr with
      | none => w08 = vecNoneNicheWord
      | some rhdr => ∃ capPts : Nat, capPts < 2 ^ 63 ∧ w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length := by
    cases hrh : v.receivingHdr with
    | none => simpa [hrh] using hdec_p
    | some rhdr =>
      simp only [hrh] at hdec_p
      rcases hdec_p with ⟨c, p7, hc, _, hw08, hw18, _⟩; exact ⟨c, hc, hw08, hw18⟩
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at huc_p ⊢; subst huc_p
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      cases hrh : v.receivingHdr with
      | none =>
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some rhdr =>
        simp only [hrh] at hptsN_ok
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    wp_steps; dsimp only [spqrStatesFromPb_ir_128]
    wp_br_false addPState_ls_false_niche2
    wp_steps; dsimp only [spqrStatesFromPb_ir_129]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 w60)) with [h216] as h216u
    iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w28)) with [ha1] as ha1u
    rw [leBytes64_length]
    iDestruct (uninit_merge2 (allocaBase 0) 216 8) with [ha0a h216u] as hm1
    iDestruct (uninit_merge2 (allocaBase 0) 224 2088) with [hm1 ha0b] as ha0
    iApply (arm5_err_291 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v w58 w08 w18 w10 physAvail slotsAvail
      hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _) hdec_err_rel)
    iFrame!
  | some u =>
    cases ha_c : u.auth with
    | none =>
      simp only [huc_c, ha_c] at huc_p ⊢; subst huc_p
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        cases hrh : v.receivingHdr with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
        | some rhdr =>
          simp only [hrh] at hptsN_ok
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
      wp_steps; dsimp only [spqrStatesFromPb_ir_128]
      wp_br_false addPState_ls_false_niche1
      wp_steps; dsimp only [spqrStatesFromPb_ir_129]; wp_jump
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 w60)) with [h216] as h216u
      iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w28)) with [ha1] as ha1u
      rw [leBytes64_length]
      iDestruct (uninit_merge2 (allocaBase 0) 216 8) with [ha0a h216u] as hm1
      iDestruct (uninit_merge2 (allocaBase 0) 224 2088) with [hm1 ha0b] as ha0
      iApply (arm5_err_291 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v w58 w08 w18 w10 physAvail slotsAvail
        hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _) hdec_err_rel)
      iFrame!
    | some a =>
      simp only [huc_c, ha_c] at huc_p ⊢
      rcases huc_p with ⟨capRk, capMk, hcr63, hcm63, rfl, rfl, rfl, rfl, rfl, hleR, hleM, hneR, hbR, hneM, hbM⟩
      iDestruct hucH as ⟨%capRk', %capMk', %hceq, hbufR, hbufM⟩
      have hcr_eq : capRk = capRk' := by
        have h1 := congrArg BitVec.toNat hceq.2.2.1
        simp only [BitVec.toNat_ofNat] at h1; omega
      have hcm_eq : capMk = capMk' := by
        have h1 := congrArg BitVec.toNat hceq.2.2.2
        simp only [BitVec.toNat_ofNat] at h1; omega
      subst hcr_eq hcm_eq
      wp_steps; dsimp only [spqrStatesFromPb_ir_128]
      wp_br_true (addPState_ls_true_of_lt63 hcr63)
      iApply (arm5_clone_auth_165 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u a
        capRk capMk w08 w10 w18 w20 w28 w38 w50 hab hsret hpb huc_c ha_c hmax hphys hslots
        hcr63 hcm63 hleR hleM hneR hbR hneM hbM hptsN_ok hdec_p)
      iFrame!

/-- Exported V2 Arm 5 (`NoHeaderReceived`, `B56`): 44 blocks on `spqrStatesFromPbIR`. -/
theorem wp_arm5_noHeaderReceived
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedNoHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x68#64) 120 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 56 [.i64 pbPtr, .i64 sretPtr] := by
  iStart as [#hctx hsretU hpb0 hchunk hpbTail hheap ha0 ha1]
  dsimp only [ChunkedNoHeaderReceivedPBOwn]
  iDestruct hchunk as [%hch_bnd [hoptDec hoptUc]]
  -- Uniformly unpack OptPolyDecoderPBOwn at pbPtr+8 (40B) into 5 words + heap
  have hdec_u : OptPolyDecoderPBOwn m.Block (pbPtr + 8#64) .full v.receivingHdr ⊢
      ∃ₛ w08 w10 w18 w20 w28 : BitVec 64,
        ⌜match v.receivingHdr with
          | none => w08 = vecNoneNicheWord
          | some rhdr => ∃ (capPts : Nat) (pad7 : List (BitVec 8)),
              capPts < 2 ^ 63 ∧ pad7.length = 7 ∧
              w08 = BitVec.ofNat 64 capPts ∧ w18 = BitVec.ofNat 64 rhdr.pts.length ∧
              w20 = word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0 ∧
              w28 = word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0 ∧
              word32OfBytesLE (readSlice (leBytes64 w20) 0 4) 0 = rhdr.ptsNeeded⌝ ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 w08) ∗
        ptsTo (pbPtr + 16#64) .full (leBytes64 w10) ∗
        ptsTo (pbPtr + 24#64) .full (leBytes64 w18) ∗
        ptsTo (pbPtr + 32#64) .full (leBytes64 w20) ∗
        ptsTo (pbPtr + 40#64) .full (leBytes64 w28) ∗
        (match v.receivingHdr with
          | none => emp
          | some rhdr => ∃ₛ capPts : Nat, ⌜w08 = BitVec.ofNat 64 capPts⌝ ∗ NestedVecHeap m.Block rhdr.pts capPts w10) := by
    cases hrh : v.receivingHdr with
    | none =>
      dsimp only [OptPolyDecoderPBOwn]
      iStart as ⟨%t32, %ht32, hw08, ht⟩
      have hsp : ptsTo ((pbPtr + 8#64) + 8#64) .full t32 =
          (ptsTo (pbPtr + 16#64) .full (t32.take 8) ∗ ptsTo (pbPtr + 24#64) .full ((t32.drop 8).take 8) ∗
           ptsTo (pbPtr + 32#64) .full ((t32.drop 16).take 8) ∗ ptsTo (pbPtr + 40#64) .full (t32.drop 24)) := by
        have hlen := ht32.2
        conv_lhs => rw [← List.take_append_drop 8 t32, ← List.take_append_drop 8 (t32.drop 8),
          ← List.take_append_drop 8 ((t32.drop 8).drop 8)]
        simp only [List.drop_drop]
        rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
        simp only [List.length_take, List.length_drop, hlen, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      rw [hsp]; iDestruct ht as [h10 [h18 [h20 h28]]]
      rw [leBytes64_word64_exact (t32.take 8) (by simp [ht32.2]),
        leBytes64_word64_exact ((t32.drop 8).take 8) (by simp [ht32.2]),
        leBytes64_word64_exact ((t32.drop 16).take 8) (by simp [ht32.2]),
        leBytes64_word64_exact (t32.drop 24) (by simp [ht32.2])]
      iExists vecNoneNicheWord
      iExists (word64OfBytesLE (t32.take 8) 0)
      iExists (word64OfBytesLE ((t32.drop 8).take 8) 0)
      iExists (word64OfBytesLE ((t32.drop 16).take 8) 0)
      iExists (word64OfBytesLE (t32.drop 24) 0)
      iSplit; · exact rfl
      · iFrame!
    | some rhdr =>
      dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn,
        SpqrNestedByteVecOwn, pbToProtoPolyDecoder]
      iStart as ⟨%pad7, %hp7, ⟨%capPts, %bufPts, %hpv, hcap, hbuf, hlen, hrem⟩, hpn, hpo, hic, hpd⟩
      have h20_eq : (ptsToU32 ((pbPtr + 8#64) + 0x18#64) .full rhdr.ptsNeeded ∗
          ptsToU32 ((pbPtr + 8#64) + 0x1c#64) .full rhdr.polys) =
          ptsTo (pbPtr + 32#64) .full (leBytes64 (word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0)) := by
        have h := u64_pair32_eq (pbPtr + 32#64) rhdr.ptsNeeded rhdr.polys
        dsimp only [ptsToU64] at h
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
      have h28_eq : (ptsToU8 ((pbPtr + 8#64) + 0x20#64) .full (if rhdr.isComplete then 1#8 else 0#8) ∗
          ptsTo ((pbPtr + 8#64) + 0x21#64) .full pad7) =
          ptsTo (pbPtr + 40#64) .full (leBytes64 (word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0)) := by
        have h := (u64_u8_pad7_eq (pbPtr + 40#64) (if rhdr.isComplete then 1#8 else 0#8) pad7 hp7.2).1
        dsimp only [ptsToU64] at h
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
      have h20_ent : (ptsToU32 ((pbPtr + 8#64) + 0x18#64) .full rhdr.ptsNeeded ∗
          ptsToU32 ((pbPtr + 8#64) + 0x1c#64) .full rhdr.polys) ⊢ _ := Entails.of_eq h20_eq
      have h28_ent : (ptsToU8 ((pbPtr + 8#64) + 0x20#64) .full (if rhdr.isComplete then 1#8 else 0#8) ∗
          ptsTo ((pbPtr + 8#64) + 0x21#64) .full pad7) ⊢ _ := Entails.of_eq h28_eq
      iDestruct (h20_ent) with [hpn hpo] as h20
      iDestruct (h28_ent) with [hic hpd] as h28
      have hpn_r : word32OfBytesLE (readSlice (leBytes64 (word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0)) 0 4) 0 = rhdr.ptsNeeded := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp),
          List.drop_zero, List.take_of_length_le (by simp)]
        unfold readSlice
        rw [List.drop_zero, List.take_append_of_le_length (by rw [leBytes32_length]),
          List.take_of_length_le (by rw [leBytes32_length])]
        exact AtomSep.Pure.word32OfBytesLE_leBytes32 _
      iExists (BitVec.ofNat 64 capPts); iExists bufPts; iExists (BitVec.ofNat 64 rhdr.pts.length)
      iExists (word64OfBytesLE (leBytes32 rhdr.ptsNeeded ++ leBytes32 rhdr.polys) 0)
      iExists (word64OfBytesLE ((if rhdr.isComplete then 1#8 else 0#8) :: pad7) 0)
      iSplit
      · exact ⟨capPts, pad7, by omega, hp7.2, rfl, rfl, rfl, rfl, hpn_r⟩
      · dsimp only [ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iFrame!
        iExists capPts; iSplit; · exact rfl
        · dsimp only [NestedVecHeap]; iSplit
          · exact ⟨hpv.2.1, hpv.2.2.1, hpv.2.2.2.1, hpv.2.2.2.2.1, hpv.2.2.2.2.2⟩
          · iFrame!
  -- Uniformly unpack OptUnchunkedNoHeaderReceivedPBOwn at pbPtr+48 (56B) into 7 words + heap
  have huc_u : OptUnchunkedNoHeaderReceivedPBOwn m.Block ((pbPtr + 8#64) + 0x28#64) .full v.uc ⊢
      ∃ₛ w30 w38 w40 w48 w50 w58 w60 : BitVec 64,
        ⌜match v.uc with
          | none => w30 = nicheMinus2Word
          | some u => match u.auth with
            | none => w30 = vecNoneNicheWord
            | some a => ∃ capRk capMk : Nat,
                capRk < 2 ^ 63 ∧ capMk < 2 ^ 63 ∧
                w30 = BitVec.ofNat 64 capRk ∧ w40 = BitVec.ofNat 64 a.rootKey.length ∧
                w48 = BitVec.ofNat 64 capMk ∧ w58 = BitVec.ofNat 64 a.macKey.length ∧
                w60 = u.epoch ∧ a.rootKey.length ≤ capRk ∧ a.macKey.length ≤ capMk ∧
                w38 ≠ 0#64 ∧ w38.toNat + capRk ≤ 2 ^ 64 ∧ w50 ≠ 0#64 ∧ w50.toNat + capMk ≤ 2 ^ 64⌝ ∗
        ptsTo (pbPtr + 48#64) .full (leBytes64 w30) ∗
        ptsTo (pbPtr + 56#64) .full (leBytes64 w38) ∗
        ptsTo (pbPtr + 64#64) .full (leBytes64 w40) ∗
        ptsTo (pbPtr + 72#64) .full (leBytes64 w48) ∗
        ptsTo (pbPtr + 80#64) .full (leBytes64 w50) ∗
        ptsTo (pbPtr + 88#64) .full (leBytes64 w58) ∗
        ptsTo (pbPtr + 96#64) .full (leBytes64 w60) ∗
        (match v.uc with
          | none => emp
          | some u => match u.auth with
            | none => emp
            | some a => ∃ₛ capRk capMk : Nat,
                ⌜capRk < 2 ^ 63 ∧ capMk < 2 ^ 63 ∧ w30 = BitVec.ofNat 64 capRk ∧ w48 = BitVec.ofNat 64 capMk⌝ ∗
                (if capRk = 0 then emp else ptsTo w38 .full a.rootKey ∗
                  ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block w38 capRk) ∗
                (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
                  ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk)) := by
    have h48_a : (pbPtr + 8#64) + 0x28#64 = pbPtr + 48#64 := by bv_omega
    rw [h48_a]
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
      iStart as ⟨%t48, %ht48, hw30, ht⟩
      have hsp : ptsTo ((pbPtr + 48#64) + 8#64) .full t48 =
          (ptsTo (pbPtr + 56#64) .full (t48.take 8) ∗ ptsTo (pbPtr + 64#64) .full ((t48.drop 8).take 8) ∗
           ptsTo (pbPtr + 72#64) .full ((t48.drop 16).take 8) ∗ ptsTo (pbPtr + 80#64) .full ((t48.drop 24).take 8) ∗
           ptsTo (pbPtr + 88#64) .full ((t48.drop 32).take 8) ∗ ptsTo (pbPtr + 96#64) .full (t48.drop 40)) := by
        have hlen := ht48.2
        conv_lhs => rw [← List.take_append_drop 8 t48, ← List.take_append_drop 8 (t48.drop 8),
          ← List.take_append_drop 8 ((t48.drop 8).drop 8), ← List.take_append_drop 8 (((t48.drop 8).drop 8).drop 8),
          ← List.take_append_drop 8 ((((t48.drop 8).drop 8).drop 8).drop 8)]
        simp only [List.drop_drop]
        rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]),
          ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
        simp only [List.length_take, List.length_drop, hlen, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      rw [hsp]; iDestruct ht as [h38 [h40 [h48 [h50 [h58 h60]]]]]
      rw [leBytes64_word64_exact (t48.take 8) (by simp [ht48.2]),
        leBytes64_word64_exact ((t48.drop 8).take 8) (by simp [ht48.2]),
        leBytes64_word64_exact ((t48.drop 16).take 8) (by simp [ht48.2]),
        leBytes64_word64_exact ((t48.drop 24).take 8) (by simp [ht48.2]),
        leBytes64_word64_exact ((t48.drop 32).take 8) (by simp [ht48.2]),
        leBytes64_word64_exact (t48.drop 40) (by simp [ht48.2])]
      iExists nicheMinus2Word
      iExists (word64OfBytesLE (t48.take 8) 0)
      iExists (word64OfBytesLE ((t48.drop 8).take 8) 0)
      iExists (word64OfBytesLE ((t48.drop 16).take 8) 0)
      iExists (word64OfBytesLE ((t48.drop 24).take 8) 0)
      iExists (word64OfBytesLE ((t48.drop 32).take 8) 0)
      iExists (word64OfBytesLE (t48.drop 40) 0)
      iSplit; · exact rfl
      · dsimp only [ptsToU64]; iFrame!
    | some u =>
      dsimp only [UnchunkedNoHeaderReceivedPBOwn, OptUnchunkedNoHeaderReceivedPBOwn]
      iStart as [%hu_b [hauthO hep]]
      cases ha_c : u.auth with
      | none =>
        dsimp only [OptProtoAuthenticatorOwn]
        iDestruct hauthO as ⟨%t40, %ht40, hw30, ht⟩
        have hsp : ptsTo ((pbPtr + 48#64) + 8#64) .full t40 =
            (ptsTo (pbPtr + 56#64) .full (t40.take 8) ∗ ptsTo (pbPtr + 64#64) .full ((t40.drop 8).take 8) ∗
             ptsTo (pbPtr + 72#64) .full ((t40.drop 16).take 8) ∗ ptsTo (pbPtr + 80#64) .full ((t40.drop 24).take 8) ∗
             ptsTo (pbPtr + 88#64) .full (t40.drop 32)) := by
          have hlen := ht40.2
          conv_lhs => rw [← List.take_append_drop 8 t40, ← List.take_append_drop 8 (t40.drop 8),
            ← List.take_append_drop 8 ((t40.drop 8).drop 8), ← List.take_append_drop 8 (((t40.drop 8).drop 8).drop 8)]
          simp only [List.drop_drop]
          rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]),
            ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
          simp only [List.length_take, List.length_drop, hlen, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
        rw [hsp]; iDestruct ht as [h38 [h40 [h48 [h50 h58]]]]
        rw [leBytes64_word64_exact (t40.take 8) (by simp [ht40.2]),
          leBytes64_word64_exact ((t40.drop 8).take 8) (by simp [ht40.2]),
          leBytes64_word64_exact ((t40.drop 16).take 8) (by simp [ht40.2]),
          leBytes64_word64_exact ((t40.drop 24).take 8) (by simp [ht40.2]),
          leBytes64_word64_exact (t40.drop 32) (by simp [ht40.2])]
        dsimp only [ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iExists vecNoneNicheWord
        iExists (word64OfBytesLE (t40.take 8) 0)
        iExists (word64OfBytesLE ((t40.drop 8).take 8) 0)
        iExists (word64OfBytesLE ((t40.drop 16).take 8) 0)
        iExists (word64OfBytesLE ((t40.drop 24).take 8) 0)
        iExists (word64OfBytesLE (t40.drop 32) 0)
        iExists u.epoch
        iSplit; · exact rfl
        · iFrame!
      | some a =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, SpqrByteVecOwn]
        iDestruct hauthO as [%hauth_b [⟨%capRk, %bufRk, %hpRk, hcr, hbr, hlr, hremR⟩
          ⟨%capMk, %bufMk, %hpMk, hcm, hbm, hlm, hremM⟩]]
        dsimp only [ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iExists (BitVec.ofNat 64 capRk); iExists bufRk; iExists (BitVec.ofNat 64 a.rootKey.length)
        iExists (BitVec.ofNat 64 capMk); iExists bufMk; iExists (BitVec.ofNat 64 a.macKey.length); iExists u.epoch
        iSplit
        · exact ⟨capRk, capMk, hpRk.2.2.1, hpMk.2.2.1, rfl, rfl, rfl, rfl, rfl,
            hpRk.2.1, hpMk.2.1, hpRk.2.2.2.1, hpRk.2.2.2.2, hpMk.2.2.2.1, hpMk.2.2.2.2⟩
        · iFrame!
          iExists capRk; iExists capMk; iSplit; · exact ⟨hpRk.2.2.1, hpMk.2.2.1, rfl, rfl⟩
          · iFrame!
  iDestruct (hdec_u) with [hoptDec] as ⟨%w08, %w10, %w18, %w20, %w28, %hdec_p, h08, h10, h18, h20, h28, hdecH⟩
  iDestruct (huc_u) with [hoptUc] as ⟨%w30, %w38, %w40, %w48, %w50, %w58, %w60, %huc_p, h30, h38, h40, h48, h50, h58, h60, hucH⟩
  -- Split a0+216 (8B) for B56 store
  have hsp_a0 : ptsToUninit (allocaBase 0) 2312 =
      (ptsToUninit (allocaBase 0) 216 ∗ ptsToUninit (allocaBase 0 + 216#64) 8 ∗
        ptsToUninit (allocaBase 0 + 224#64) 2088) := by
    rw [uninit_0_split (allocaBase 0) 216 2096, uninit_off_split (allocaBase 0) 216 8 2088]
  rw [hsp_a0]; iDestruct ha0 as [ha0a [ha0_216 ha0b]]
  -- Step B56 (keep |Δs| small via wpOps_frame_opaque!)
  iCombine hsretU hpb0 hpbTail hheap hdecH hucH ha0a ha0b as hK56
  wp_block
  iApply (wpOps_frame_opaque); iFrame [hK56]; iIntros %K56 %hK56
  dsimp only [spqrStatesFromPb_ir_56]
  wp_steps
  iApply (wpOps_loadPair64_pair (pbPtr + 40#64) (pbPtr + 48#64) (leBytes64 w28) (leBytes64 w30)
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iFrame [h28]; iFrame [h30]; iIntros [h28 h30]; wp_steps
  iApply (wpOps_loadPair64_pair (pbPtr + 8#64) (pbPtr + 16#64) (leBytes64 w08) (leBytes64 w10)
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iFrame [h08]; iFrame [h10]; iIntros [h08 h10]; wp_steps
  iApply (wpOps_loadPair64_pair (pbPtr + 56#64) (pbPtr + 64#64) (leBytes64 w38) (leBytes64 w40)
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iFrame [h38]; iFrame [h40]; iIntros [h38 h40]; wp_steps
  rw [alloca1_sub8_eq]; wp_steps
  iApply (wpOps_loadPair64_pair (pbPtr + 72#64) (pbPtr + 80#64) (leBytes64 w48) (leBytes64 w50)
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iFrame [h48]; iFrame [h50]; iIntros [h48 h50]; wp_steps
  iApply (wpOps_loadPair64_pair (pbPtr + 88#64) (pbPtr + 96#64) (leBytes64 w58) (leBytes64 w60)
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iFrame [h58]; iFrame [h60]; iIntros [h58 h60]; wp_steps
  rw [hK56]; iIntros hK56
  iDestruct hK56 as [[[[[[[hsretU hpb0] hpbTail] hheap] hdecH] hucH] ha0a] ha0b]
  -- Forget all pbPtr words EXCEPT h20 (which B57 reads)
  iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 w08)) with [h08] as u08
  iMod (ptsTo_uninit_of_full (pbPtr + 16#64) (leBytes64 w10)) with [h10] as u10
  iMod (ptsTo_uninit_of_full (pbPtr + 24#64) (leBytes64 w18)) with [h18] as u18
  iMod (ptsTo_uninit_of_full (pbPtr + 40#64) (leBytes64 w28)) with [h28] as u28
  iMod (ptsTo_uninit_of_full (pbPtr + 48#64) (leBytes64 w30)) with [h30] as u30
  iMod (ptsTo_uninit_of_full (pbPtr + 56#64) (leBytes64 w38)) with [h38] as u38
  iMod (ptsTo_uninit_of_full (pbPtr + 64#64) (leBytes64 w40)) with [h40] as u40
  iMod (ptsTo_uninit_of_full (pbPtr + 72#64) (leBytes64 w48)) with [h48] as u48
  iMod (ptsTo_uninit_of_full (pbPtr + 80#64) (leBytes64 w50)) with [h50] as u50
  iMod (ptsTo_uninit_of_full (pbPtr + 88#64) (leBytes64 w58)) with [h58] as u58
  iMod (ptsTo_uninit_of_full (pbPtr + 96#64) (leBytes64 w60)) with [h60] as u60
  iDestruct (uninit_merge2 pbPtr 8 8) with [hpb0 u08] as up0
  iDestruct (uninit_merge2 pbPtr 16 8) with [up0 u10] as up1
  iDestruct (uninit_merge2 pbPtr 24 8) with [up1 u18] as up_lo
  iDestruct (uninit_off_merge2 pbPtr 40 8 8) with [u28 u30] as um1
  iDestruct (uninit_off_merge2 pbPtr 40 16 8) with [um1 u38] as um2
  iDestruct (uninit_off_merge2 pbPtr 40 24 8) with [um2 u40] as um3
  iDestruct (uninit_off_merge2 pbPtr 40 32 8) with [um3 u48] as um4
  iDestruct (uninit_off_merge2 pbPtr 40 40 8) with [um4 u50] as um5
  iDestruct (uninit_off_merge2 pbPtr 40 48 8) with [um5 u58] as um6
  iDestruct (uninit_off_merge2 pbPtr 40 56 8) with [um6 u60] as um7
  iDestruct (uninit_off_merge2 pbPtr 40 64 120) with [um7 hpbTail] as up_hi
  -- Branch at B56 terminator (`w08 + 1 == 0`)
  cases hrh : v.receivingHdr with
  | none =>
    simp only [hrh] at hdec_p ⊢; subst hdec_p
    dsimp only [spqrStatesFromPb_ir_56]
    wp_br_t
    iMod (ptsTo_uninit_of_full (pbPtr + 32#64) (leBytes64 w20)) with [h20] as u20
    iDestruct (uninit_merge2 pbPtr 32 8) with [up_lo u20] as up_40
    iDestruct (uninit_merge2 pbPtr 40 184) with [up_40 up_hi] as hpbAll
    iApply (arm5_auth_128 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
      vecNoneNicheWord w10 w18 w20 w28 w30 w38 w40 w48 w50 w58 w60
      hab hsret hpb hmax hphys hslots (by simp [hrh]) (by simp [hrh]) huc_p)
    simp only [hrh]; iFrame!
  | some rhdr =>
    simp only [hrh] at hdec_p ⊢
    rcases hdec_p with ⟨capPts, pad7, hcap63, hpad7, rfl, rfl, hw20, hw28, hpn_r⟩
    dsimp only [spqrStatesFromPb_ir_56]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    -- Step B57: load.W32 (pbPtr + 0x20) = rhdr.ptsNeeded and compare with 0x30#32
    iCombine hsretU up_lo up_hi hheap hdecH hucH ha0a ha0_216 ha0b ha1 as hK57
    wp_block
    iApply (wpOps_frame_opaque); iFrame [hK57]; iIntros %K57 %hK57
    dsimp only [spqrStatesFromPb_ir_57]
    wp_steps
    v2_load_s h20, pbPtr + 32#64, leBytes64 w20, 0
    rw [hK57]; iIntros hK57
    iDestruct hK57 as [[[[[[[[[hsretU up_lo] up_hi] hheap] hdecH] hucH] ha0a] ha0_216] ha0b] ha1]
    iMod (ptsTo_uninit_of_full (pbPtr + 32#64) (leBytes64 w20)) with [h20] as u20
    iDestruct (uninit_merge2 pbPtr 32 8) with [up_lo u20] as up_40
    iDestruct (uninit_merge2 pbPtr 40 184) with [up_40 up_hi] as hpbAll
    rw [hpn_r]
    by_cases hpn : rhdr.ptsNeeded = 0x30#32
    · dsimp only [spqrStatesFromPb_ir_57]
      have hbr_eq : Arm64.ConditionHolds .EQ (AtomSep.subPState rhdr.ptsNeeded 0x30#32) = true := by
        rw [hpn]; decide
      wp_br_true hbr_eq
      iApply (arm5_auth_128 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v
        (BitVec.ofNat 64 capPts) w10 (BitVec.ofNat 64 rhdr.pts.length) w20 w28 w30 w38 w40 w48 w50 w58 w60
        hab hsret hpb hmax hphys hslots (by simp [hrh, hpn])
        (by rw [hrh]; exact ⟨capPts, pad7, hcap63, hpad7, rfl, rfl, hw20, hw28, hpn_r⟩) huc_p)
      simp only [hrh]; iFrame!
    · dsimp only [spqrStatesFromPb_ir_57]
      have hbr_ne : Arm64.ConditionHolds .EQ (AtomSep.subPState rhdr.ptsNeeded 0x30#32) = false := by
        unfold Arm64.ConditionHolds AtomSep.subPState AtomSep.AddWithCarry
        simp only [↓reduceIte, beq_eq_false_iff_ne]
        intro h; exact hpn (by bv_omega)
      wp_br_false hbr_ne
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hpn, HEADER_SIZE, AUTHENTICATOR_MACSIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 w60)) with [ha0_216] as h216u
      iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w28)) with [ha1] as ha1u
      rw [leBytes64_length]
      iDestruct (uninit_merge2 (allocaBase 0) 216 8) with [ha0a h216u] as hm1
      iDestruct (uninit_merge2 (allocaBase 0) 224 2088) with [hm1 ha0b] as ha0_all
      iDestruct hdecH as ⟨%capPts', %heqC, hnv⟩
      dsimp only [NestedVecHeap]
      iDestruct hnv as [%hp hbf]
      have hc_eq : capPts = capPts' := by
        have h1 := congrArg BitVec.toNat heqC
        simp only [BitVec.toNat_ofNat] at h1; omega
      subst hc_eq
      have h163 : (ctx ∗ NestedVecHeap m.Block rhdr.pts capPts w10 ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail ∗
          ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
          SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 163 [.i64 (BitVec.ofNat 64 rhdr.pts.length), .i64 (BitVec.ofNat 64 capPts), .i64 w10, .i64 sretPtr, .i64 w58] := by
        iStart as [#hctx hnv hsretU hpb hheap ha0 ha1]
        wp_steps; dsimp only [spqrStatesFromPb_ir_163]; wp_jump
        iApply (arm5_drop_pts_292 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2#64 w58 .msgDecode rhdr.pts capPts w10
          physAvail slotsAvail hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _))
        iFrame!; iApply (spqrErrWitness_msgDecode _ _); iPureIntro
      have hnv_re : (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block w10 .full rhdr.pts ∗
          ptsToUninit (w10 + BitVec.ofNat 64 (rhdr.pts.length * 24)) ((capPts - rhdr.pts.length) * 24) ∗
          m.Block w10 (capPts * 24)) ⊢ NestedVecHeap m.Block rhdr.pts capPts w10 := by
        iStart as hbf; dsimp only [NestedVecHeap]; iSplitL []
        · iPureIntro; exact hp
        · iFrame!
      iDestruct (hnv_re) with [hbf] as hnv
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at huc_p ⊢; subst huc_p
        wp_steps; dsimp only [spqrStatesFromPb_ir_58]; wp_br_true subPState_cc_true_niche2
        iApply (h163); iFrame!
      | some u =>
        cases ha_c : u.auth with
        | none =>
          simp only [huc_c, ha_c] at huc_p ⊢; subst huc_p
          wp_steps; dsimp only [spqrStatesFromPb_ir_58]; wp_br_true subPState_cc_true_niche1
          iApply (h163); iFrame!
        | some a =>
          simp only [huc_c, ha_c] at huc_p ⊢
          rcases huc_p with ⟨capRk, capMk, hcr63, hcm63, rfl, rfl, rfl, rfl, rfl, hleR, hleM, hneR, hbR, hneM, hbM⟩
          iDestruct hucH as ⟨%capRk', %capMk', %hceq, hbufR, hbufM⟩
          have hcr_eq : capRk = capRk' := by
            have h1 := congrArg BitVec.toNat hceq.2.2.1
            simp only [BitVec.toNat_ofNat] at h1; omega
          have hcm_eq : capMk = capMk' := by
            have h1 := congrArg BitVec.toNat hceq.2.2.2
            simp only [BitVec.toNat_ofNat] at h1; omega
          subst hcr_eq hcm_eq
          wp_steps; dsimp only [spqrStatesFromPb_ir_58]; wp_br_false (subPState_cc_false_of_lt63 hcr63)
          have hb61 : (ctx ∗ NestedVecHeap m.Block rhdr.pts capPts w10 ∗
              (if capMk = 0 then emp else ptsTo w50 .full a.macKey ∗
                ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block w50 capMk) ∗
              ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail ∗
              ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
              SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 61 [.i64 (BitVec.ofNat 64 capMk), .i64 w50, .i64 (BitVec.ofNat 64 rhdr.pts.length),
                    .i64 (BitVec.ofNat 64 capPts), .i64 w10, .i64 sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length)] := by
            iStart as [#hctx hnv hbm hsretU hpb hheap ha0 ha1]
            by_cases hcM0 : capMk = 0
            · subst hcM0
              wp_steps; dsimp only [spqrStatesFromPb_ir_61]; wp_br_t
              iApply (h163); iFrame!
            · have hne : (BitVec.ofNat 64 capMk == 0#64) = false := by
                rw [beq_eq_false_iff_ne]; intro h
                exact hcM0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
              simp only [hcM0, ↓reduceIte]
              iDestruct hbm as [hptsM [huM hblkM]]
              wp_steps; dsimp only [spqrStatesFromPb_ir_61]; wp_br_false hne
              wp_steps
              iMod (ptsTo_uninit_of_full w50 a.macKey) with [hptsM] as huM1
              have hmM : (ptsToUninit w50 a.macKey.length ∗ ptsToUninit (w50 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length)) ⊢
                  ptsToUninit w50 capMk := by
                rw [← ptsToUninit_add (addr := w50) (m := a.macKey.length) (n := capMk - a.macKey.length) (by omega),
                  Nat.add_sub_cancel' hleM]; exact Entails.rfl
              iDestruct (hmM) with [huM1 huM] as huMall
              v2_dealloc hctx, deps, w50, capMk, physAvail, slotsAvail, huMall, hblkM, hheap, hneM
              wp_steps; dsimp only [spqrStatesFromPb_ir_62]; wp_jump
              iApply (arm5_drop_pts_292 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2#64 (BitVec.ofNat 64 a.macKey.length) .msgDecode rhdr.pts capPts w10
                physAvail slotsAvail hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _))
              iFrame!; iApply (spqrErrWitness_msgDecode _ _); iPureIntro
          by_cases hcR0 : capRk = 0
          · subst hcR0
            wp_steps; dsimp only [spqrStatesFromPb_ir_59]; wp_br_t
            iApply (hb61); iFrame!
          · have hne : (BitVec.ofNat 64 capRk == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              exact hcR0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
            simp only [hcR0, ↓reduceIte]
            iDestruct hbufR as [hptsR [huR hblkR]]
            wp_steps; dsimp only [spqrStatesFromPb_ir_59]; wp_br_false hne
            wp_steps
            iMod (ptsTo_uninit_of_full w38 a.rootKey) with [hptsR] as huR1
            have hmR : (ptsToUninit w38 a.rootKey.length ∗ ptsToUninit (w38 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length)) ⊢
                ptsToUninit w38 capRk := by
              rw [← ptsToUninit_add (addr := w38) (m := a.rootKey.length) (n := capRk - a.rootKey.length) (by omega),
                Nat.add_sub_cancel' hleR]; exact Entails.rfl
            iDestruct (hmR) with [huR1 huR] as huRall
            v2_dealloc hctx, deps, w38, capRk, physAvail, slotsAvail, huRall, hblkR, hheap, hneR
            wp_steps; dsimp only [spqrStatesFromPb_ir_60]; wp_jump
            iApply (hb61); iFrame!

end Arm5

/-! ## 2. Arm 9 (`Ct1Acknowledged`, `B21` — 42 Blocks) -/

section Arm9

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64) (pb : V1State)
  (physAvail slotsAvail : Nat) (v : V1State.Chunked.Ct1Acknowledged)

omit [SepPersistent ctx] in
private theorem arm9_err_374 (x24 x27 x26 : BitVec 64) (err : Error) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ptsToUninit sretPtr 0x3a0 ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 374 [.i64 sretPtr, .i64 x24, .i64 x27, .i64 x26] := by
  iStart as [hsretU hwit hpb hheap ha0 ha1]
  have hsp : ptsToUninit sretPtr 0x3a0 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 0x380) := by
    rw [uninit_0_split sretPtr 8 920, uninit_off_split sretPtr 8 8 912,
      uninit_off_split sretPtr 16 16 896]
  rw [hsp]; clear hsp
  iDestruct hsretU as [hs0 [hs8 [hs16 hs32]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_374]; wp_jump
  wp_steps; dsimp only [spqrStatesFromPb_ir_375]; wp_jump
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) x26 x24 x27 err (add_ofNat_bound hsret (by decide))
  have h10' : (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 := by bv_omega
  have h18' : (sretPtr + 8#64) + 16#64 = sretPtr + BitVec.ofNat 64 (16 + 8) := by bv_omega
  rw [h10', h18'] at hpack
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb err physAvail slotsAvail pa sa hsret herr hpa hsa)
  iFrame!
  iApply (hpack); dsimp only [ptsToU64]; iFrame!

private theorem arm9_drop_pts_227 (x26 x24 x27 : BitVec 64) (err : Error)
    (pts : List (List (BitVec 8))) (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ NestedVecHeap m.Block pts capPts bufPts ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 227 [.i64 (BitVec.ofNat 64 pts.length), .i64 (BitVec.ofNat 64 capPts),
             .i64 bufPts, .i64 sretPtr, .i64 x24, .i64 x27, .i64 x26] := by
  iStart as [#hctx hnv hwit hsretU hpb hheap ha0 ha1]
  dsimp only [NestedVecHeap]
  iDestruct hnv as [%hnp hbuf]
  obtain ⟨hle, hcap24, hne, halign, hbnd⟩ := hnp
  have hb232 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ SpqrErrWitness x26 x24 x27 err ∗
        (if capPts = 0 then emp else ptsToUninit bufPts (capPts * 24) ∗ m.Block bufPts (capPts * 24)) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 232 [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x24, .i64 x27, .i64 bufPts, .i64 x26] := by
    intro pa1 hpa1
    iStart as [#hctx hwit hbf hsretU hpb hheap ha0 ha1]
    by_cases hc0 : capPts = 0
    · subst hc0
      wp_steps; dsimp only [spqrStatesFromPb_ir_232]; wp_br_t
      iApply (arm9_err_374 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x24 x27 x26 err pa1 sa
        hsret herr (by omega) hsa)
      iFrame!
    · have hne_c : (BitVec.ofNat 64 capPts == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc0 (nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h))
      simp only [hc0, ↓reduceIte]
      iDestruct hbf as [hu hblk]
      wp_steps; dsimp only [spqrStatesFromPb_ir_232]; wp_br_false hne_c
      wp_steps
      v2_dealloc hctx, deps, bufPts, capPts * 24, pa1, sa, hu, hblk, hheap, hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_233]; wp_jump
      iApply (arm9_err_374 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x24 x27 x26 err pa1 sa
        hsret herr (by omega) hsa)
      iFrame!
  cases hpts : pts with
  | nil =>
    wp_steps; dsimp only [spqrStatesFromPb_ir_227]; wp_br_t
    iApply (hb232 pa (Nat.le_refl _))
    by_cases hc0 : capPts = 0
    · simp only [hc0, ↓reduceIte]; iFrame!
    · simp only [hc0, ↓reduceIte, List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      iDestruct hbuf as [_ [hu hblk]]; iFrame!
  | cons p ps =>
    have hc_ne : capPts ≠ 0 := by simp [hpts] at hle; omega
    simp only [hc_ne, ↓reduceIte, hpts] at *
    have hne_l : (BitVec.ofNat 64 (p :: ps).length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have hz := nat_eq_zero_of_ofNat64_beq (by omega) (beq_iff_eq.mpr h)
      simp at hz
    iDestruct hbuf as [hsl [htail hblk]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_227]; wp_br_false hne_l
    wp_steps; dsimp only [spqrStatesFromPb_ir_228]; wp_jump
    iCombine htail hblk hwit hsretU hpb ha0 ha1 as hR
    have hexit232 : (ctx ∗ ptsToUninit bufPts (24 * (p :: ps).length) ∗ m.Heap pa sa ∗
        ((((((ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ SpqrErrWitness x26 x24 x27 err) ∗
          ptsToUninit sretPtr 0x3a0) ∗ ptsToUninit pbPtr 0xe0) ∗
          ptsToUninit (allocaBase 0) 2312) ∗ ptsToUninit (allocaBase 1) 8)) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 232 [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x24, .i64 x27, .i64 bufPts, .i64 x26] := by
      iStart as [#hctx hu hheap hR]
      iDestruct hR as [[[[[[htail hblk] hwit] hsretU] hpb] ha0] ha1]
      have hmAll : (ptsToUninit bufPts (24 * (p :: ps).length) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24)) ⊢
          ptsToUninit bufPts (capPts * 24) := by
        have hm1 : 24 * (p :: ps).length = (p :: ps).length * 24 := Nat.mul_comm _ _
        have hm2 : (p :: ps).length * 24 + (capPts - (p :: ps).length) * 24 = capPts * 24 := by omega
        rw [hm1, ← ptsToUninit_add (addr := bufPts) (m := (p :: ps).length * 24) (n := (capPts - (p :: ps).length) * 24) (by omega), hm2]
        exact Entails.rfl
      iDestruct (hmAll) with [hu htail] as huAll
      iApply (hb232 pa (Nat.le_refl _)); iFrame!
    iApply (wp_drop_byteVecSlice_body deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
      229 230 231 232
      [.i64 (BitVec.ofNat 64 capPts), .i64 sretPtr, .i64 x24, .i64 x27, .i64 bufPts, .i64 x26]
      _ (by dsimp only [List.length]; decide) (by dsimp only [List.length]; decide)
      (by dsimp only [List.length]; decide) p ps bufPts (by omega) hexit232)
    iFrame!

private theorem arm9_err_226 (w22 x24 x27 x22 x26 x20 : BitVec 64) (src32 : List (BitVec 8))
    (err : Error) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hdec_r : match v.receivingEk with
      | none => w22 = vecNoneNicheWord
      | some _ => ∃ capPts : Nat, capPts < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capPts ∧
          x20 = word64OfBytesLE (readSlice src32 0 8) 0 ∧
          x22 = word64OfBytesLE (readSlice src32 8 8) 0) :
    (ctx ∗ OptDecHeap m.Block v.receivingEk w22 src32 ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 226 [.i64 w22, .i64 sretPtr, .i64 x24, .i64 x27, .i64 x22, .i64 x26, .i64 x20] := by
  iStart as [#hctx hdecH hwit hsretU hpb hheap ha0 ha1]
  cases hrek : v.receivingEk with
  | none =>
    simp only [hrek] at hdec_r ⊢; subst hdec_r
    dsimp only [OptDecHeap]
    iDestruct hdecH as %_hn
    wp_steps; dsimp only [spqrStatesFromPb_ir_226]
    wp_br_t
    iApply (arm9_err_374 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x24 x27 x26 err pa sa hsret herr hpa hsa)
    iFrame!
  | some rek =>
    simp only [hrek] at hdec_r ⊢
    rcases hdec_r with ⟨capPts, hcap63, rfl, rfl, rfl⟩
    dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
    iDestruct hdecH as ⟨%cap0, %hc0, %buf0, %hbuf0, hnv⟩
    obtain ⟨hc0_63, hcap_eq⟩ := hc0
    obtain ⟨_, ht25⟩ := hbuf0
    have hce : capPts = cap0 := by
      have h1 := congrArg BitVec.toNat hcap_eq; simp only [BitVec.toNat_ofNat] at h1; omega
    subst hce
    have ht16 : src32.take 16 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 rek.pts.length) := by
      have h1 : src32.take 16 = (src32.take 25).take 16 := by simp [List.take_take]
      have hrest : src32.take 25 = (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 rek.pts.length)) ++
          (leBytes32 rek.ptsNeeded ++ (leBytes32 rek.polys ++ [if rek.isComplete = true then 1#8 else 0#8])) := by
        simpa [List.append_assoc] using ht25
      rw [h1, hrest, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hx20_eq : word64OfBytesLE (readSlice src32 0 8) 0 = buf0 := by
      have h : readSlice src32 0 8 = leBytes64 buf0 := by
        unfold readSlice; rw [List.drop_zero, show src32.take 8 = (src32.take 16).take 8 by simp [List.take_take],
          ht16, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hx22_eq : word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 rek.pts.length := by
      have h : readSlice src32 8 8 = leBytes64 (BitVec.ofNat 64 rek.pts.length) := by
        unfold readSlice; rw [show (src32.drop 8).take 8 = (src32.take 16).drop 8 by rw [List.drop_take],
          ht16, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
      rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
    rw [hx20_eq, hx22_eq]
    wp_steps; dsimp only [spqrStatesFromPb_ir_226]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    iApply (arm9_drop_pts_227 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x26 x24 x27 err rek.pts capPts buf0 pa sa
      hsret herr hpa hsa)
    iFrame!

private theorem arm9_err_371 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 371 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hct hsretU hpb hheap ha0 ha1]
  by_cases hc : up.capCt1 = 0
  · simp only [hc, ↓reduceIte]
    wp_steps; dsimp only [spqrStatesFromPb_ir_371]; wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_373]; wp_jump
    iApply (arm9_err_374 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x24 up.bufCt1 0#64 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iPureIntro
  · have hne : (BitVec.ofNat 64 up.capCt1 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hc (nat_eq_zero_of_ofNat64_beq up.ct63 (beq_iff_eq.mpr h))
    simp only [hc, ↓reduceIte]
    iDestruct hct as [hu hblk]
    wp_steps; dsimp only [spqrStatesFromPb_ir_371]; wp_br_false hne
    wp_steps
    v2_dealloc hctx, deps, up.bufCt1, up.capCt1, pa, sa, hu, hblk, hheap, up.ct_ne
    wp_steps; dsimp only [spqrStatesFromPb_ir_372]; wp_jump
    wp_steps; dsimp only [spqrStatesFromPb_ir_373]; wp_jump
    iApply (arm9_err_374 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail x24 up.bufCt1 0#64 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode _ _); iPureIntro

private theorem arm9_err_370 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hcEs : up.capEs ≠ 0) :
    (ctx ∗ ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 370 [.i64 up.bufEs, .i64 (BitVec.ofNat 64 up.capEs),
             .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hu hblk hct hsretU hpb hheap ha0 ha1]
  have _ : up.capEs < 2 ^ 63 := up.es63
  have _ : up.capEs ≠ 0 := hcEs
  wp_steps
  v2_dealloc hctx, deps, up.bufEs, up.capEs, pa, sa, hu, hblk, hheap, up.es_ne
  wp_steps; dsimp only [spqrStatesFromPb_ir_370]; wp_jump
  iApply (arm9_err_371 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa)
  iFrame!

private theorem arm9_err_312 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ up.dropHeaps ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 104 ∗ ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 2200 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 312 [.i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 up.capRk),
             .i64 up.bufHdr, .i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capEs),
             .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufMk, .i64 up.bufEs,
             .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hdh hsretU hpb hheap ha0a h104 ha0b ha1]
  dsimp only [Ct1SentUcParts.dropHeaps]
  iDestruct hdh as [hrk [hmk [hhdr [hes hct]]]]
  have hb318 : ∀ (x24' : BitVec 64),
      (ctx ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 318 [.i64 (BitVec.ofNat 64 up.capEs), .i64 (BitVec.ofNat 64 up.capCt1),
             .i64 up.bufEs, .i64 up.bufCt1, .i64 sretPtr, .i64 x24'] := by
    intro x24'
    iStart as [#hctx hes hct hsretU hpb hheap ha0 ha1]
    by_cases hc : up.capEs = 0
    · simp only [hc, ↓reduceIte]
      wp_steps; dsimp only [spqrStatesFromPb_ir_318]; wp_br_t
      iApply (arm9_err_371 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24' pa sa hsret herr hpa hsa)
      iFrame!
    · have hne : (BitVec.ofNat 64 up.capEs == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc (nat_eq_zero_of_ofNat64_beq up.es63 (beq_iff_eq.mpr h))
      simp only [hc, ↓reduceIte]
      iDestruct hes as [hu hblk]
      wp_steps; dsimp only [spqrStatesFromPb_ir_318]; wp_br_false hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_319]; wp_jump
      iApply (arm9_err_370 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24' pa sa hsret herr hpa hsa hc)
      iFrame!
  have hb316 : ∀ (x24' : BitVec 64),
      (ctx ∗
        (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 316 [.i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 up.capEs),
             .i64 up.bufEs, .i64 up.bufHdr, .i64 (BitVec.ofNat 64 up.capCt1),
             .i64 up.bufCt1, .i64 sretPtr, .i64 x24'] := by
    intro x24'
    iStart as [#hctx hhdr hes hct hsretU hpb hheap ha0 ha1]
    by_cases hc : up.capHdr = 0
    · simp only [hc, ↓reduceIte]
      wp_steps; dsimp only [spqrStatesFromPb_ir_316]; wp_br_t
      iApply (hb318 x24'); iFrame!
    · have hne : (BitVec.ofNat 64 up.capHdr == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc (nat_eq_zero_of_ofNat64_beq up.hdr63 (beq_iff_eq.mpr h))
      simp only [hc, ↓reduceIte]
      iDestruct hhdr as [hu hblk]
      wp_steps; dsimp only [spqrStatesFromPb_ir_316]; wp_br_false hne
      wp_steps
      have _ : up.capHdr < 2 ^ 63 := up.hdr63
      v2_dealloc hctx, deps, up.bufHdr, up.capHdr, pa, sa, hu, hblk, hheap, up.hdr_ne
      wp_steps; dsimp only [spqrStatesFromPb_ir_317]; wp_jump
      iApply (hb318 x24'); iFrame!
  have hb314 : ∀ (x24' : BitVec 64),
      (ctx ∗
        (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
        (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
        ptsToUninit (allocaBase 0) 104 ∗ ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsToUninit (allocaBase 0 + 112#64) 2200 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 314 [.i64 (BitVec.ofNat 64 up.capHdr), .i64 up.bufHdr, .i64 up.bufMk,
             .i64 (BitVec.ofNat 64 up.capCt1), .i64 (BitVec.ofNat 64 up.capEs),
             .i64 up.bufEs, .i64 up.bufCt1, .i64 sretPtr, .i64 x24'] := by
    intro x24'
    iStart as [#hctx hmk hhdr hes hct hsretU hpb hheap ha0a h104 ha0b ha1]
    wp_steps
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 104#64) (leBytes64 (BitVec.ofNat 64 up.capMk))) with [h104] as h104u
    rw [leBytes64_length]
    iDestruct (uninit_merge2 (allocaBase 0) 104 8) with [ha0a h104u] as hm1
    iDestruct (uninit_merge2 (allocaBase 0) 112 2200) with [hm1 ha0b] as ha0_all
    by_cases hc : up.capMk = 0
    · simp only [hc, ↓reduceIte]
      dsimp only [spqrStatesFromPb_ir_314]; wp_br_t
      iApply (hb316 x24'); iFrame!
    · have hne : (BitVec.ofNat 64 up.capMk == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc (nat_eq_zero_of_ofNat64_beq up.mk63 (beq_iff_eq.mpr h))
      simp only [hc, ↓reduceIte]
      iDestruct hmk as [hu hblk]
      dsimp only [spqrStatesFromPb_ir_314]; wp_br_false hne
      wp_steps
      have _ : up.capMk < 2 ^ 63 := up.mk63
      v2_dealloc hctx, deps, up.bufMk, up.capMk, pa, sa, hu, hblk, hheap, up.mk_ne
      wp_steps; dsimp only [spqrStatesFromPb_ir_315]; wp_jump
      iApply (hb316 _); iFrame!
  by_cases hc : up.capRk = 0
  · simp only [hc, ↓reduceIte]
    wp_steps; dsimp only [spqrStatesFromPb_ir_312]; wp_br_t
    iApply (hb314 x24); iFrame!
  · have hne : (BitVec.ofNat 64 up.capRk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hc (nat_eq_zero_of_ofNat64_beq up.rk63 (beq_iff_eq.mpr h))
    simp only [hc, ↓reduceIte]
    iDestruct hrk as [hu hblk]
    wp_steps; dsimp only [spqrStatesFromPb_ir_312]; wp_br_false hne
    wp_steps
    have _ : up.capRk < 2 ^ 63 := up.rk63
    v2_dealloc hctx, deps, up.bufRk, up.capRk, pa, sa, hu, hblk, hheap, up.rk_ne
    wp_steps; dsimp only [spqrStatesFromPb_ir_313]; wp_jump
    iApply (hb314 _); iFrame!

private theorem arm9_err_366 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 80 ∗ ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
      ptsToUninit (allocaBase 0 + 88#64) 32 ∗
      ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsToUninit (allocaBase 0 + 128#64) 16 ∗ ptsTo (allocaBase 0 + 144#64) .full (leBytes64 up.bufHdr) ∗
      ptsToUninit (allocaBase 0 + 152#64) 64 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 366 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hhdr hes hct hsretU hpb hheap hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224 ha1]
  have hm_a0 : (ptsToUninit (allocaBase 0) 80 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
      ptsToUninit (allocaBase 0 + 88#64) 32 ∗ ptsToUninit (allocaBase 0 + 120#64) 8 ∗
      ptsToUninit (allocaBase 0 + 128#64) 16 ∗ ptsToUninit (allocaBase 0 + 144#64) 8 ∗
      ptsToUninit (allocaBase 0 + 152#64) 64 ∗ ptsToUninit (allocaBase 0 + 216#64) 8 ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088) ⊢ ptsToUninit (allocaBase 0) 2312 := by
    apply Entails.of_eq; symm
    rw [uninit_0_split (allocaBase 0) 80 2232, uninit_off_split (allocaBase 0) 80 8 2224,
      uninit_off_split (allocaBase 0) 88 32 2192, uninit_off_split (allocaBase 0) 120 8 2184,
      uninit_off_split (allocaBase 0) 128 16 2168, uninit_off_split (allocaBase 0) 144 8 2160,
      uninit_off_split (allocaBase 0) 152 64 2096, uninit_off_split (allocaBase 0) 216 8 2088]
  have hb368 :
      (ctx ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
        ptsToUninit (allocaBase 0) 80 ∗ ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
        ptsToUninit (allocaBase 0 + 88#64) 32 ∗
        ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
        ptsToUninit (allocaBase 0 + 128#64) 16 ∗ ptsToUninit (allocaBase 0 + 144#64) 8 ∗
        ptsToUninit (allocaBase 0 + 152#64) 64 ∗ ptsToUninit (allocaBase 0 + 216#64) 8 ∗
        ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 368 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
    iStart as [#hctx hes hct hsretU hpb hheap hg0 h80 hg88 h120 hg128 h144u hg152 h216u hg224 ha1]
    wp_steps
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 120#64) (leBytes64 (BitVec.ofNat 64 up.capEs))) with [h120] as h120u
    rw [leBytes64_length]
    by_cases hc : up.capEs = 0
    · simp only [hc, ↓reduceIte]
      dsimp only [spqrStatesFromPb_ir_368]; wp_br_t
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 80#64) (leBytes64 up.bufEs)) with [h80] as h80u
      rw [leBytes64_length]
      iDestruct (hm_a0) with [hg0 h80u hg88 h120u hg128 h144u hg152 h216u hg224] as ha0
      iApply (arm9_err_371 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa)
      iFrame!
    · have hne : (BitVec.ofNat 64 up.capEs == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact hc (nat_eq_zero_of_ofNat64_beq up.es63 (beq_iff_eq.mpr h))
      simp only [hc, ↓reduceIte]
      iDestruct hes as [hu hblk]
      dsimp only [spqrStatesFromPb_ir_368]; wp_br_false hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_369]; wp_jump
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 80#64) (leBytes64 up.bufEs)) with [h80] as h80u
      rw [leBytes64_length]
      iDestruct (hm_a0) with [hg0 h80u hg88 h120u hg128 h144u hg152 h216u hg224] as ha0
      iApply (arm9_err_370 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa hc)
      iFrame!
  wp_steps
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 (BitVec.ofNat 64 up.capHdr))) with [h216] as h216u
  rw [leBytes64_length]
  by_cases hc : up.capHdr = 0
  · simp only [hc, ↓reduceIte]
    dsimp only [spqrStatesFromPb_ir_366]; wp_br_t
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 144#64) (leBytes64 up.bufHdr)) with [h144] as h144u
    rw [leBytes64_length]
    iApply (hb368); iFrame!
  · have hne : (BitVec.ofNat 64 up.capHdr == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hc (nat_eq_zero_of_ofNat64_beq up.hdr63 (beq_iff_eq.mpr h))
    simp only [hc, ↓reduceIte]
    iDestruct hhdr as [hu hblk]
    dsimp only [spqrStatesFromPb_ir_366]; wp_br_false hne
    wp_steps
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 144#64) (leBytes64 up.bufHdr)) with [h144] as h144u
    rw [leBytes64_length]
    have _ : up.capHdr < 2 ^ 63 := up.hdr63
    v2_dealloc hctx, deps, up.bufHdr, up.capHdr, pa, sa, hu, hblk, hheap, up.hdr_ne
    wp_steps; dsimp only [spqrStatesFromPb_ir_367]; wp_jump
    iApply (hb368); iFrame!

private theorem arm9_err_364 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 80 ∗ ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
      ptsToUninit (allocaBase 0 + 88#64) 16 ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 8 ∗
      ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsToUninit (allocaBase 0 + 128#64) 16 ∗ ptsTo (allocaBase 0 + 144#64) .full (leBytes64 up.bufHdr) ∗
      ptsToUninit (allocaBase 0 + 152#64) 16 ∗ ptsTo (allocaBase 0 + 168#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 364 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hmk hhdr hes hct hsretU hpb hheap hg0 h80 hg88 h104 hg112 h120 hg128 h144 hg152 h168 hg176 h216 hg224 ha1]
  wp_steps
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 104#64) (leBytes64 (BitVec.ofNat 64 up.capMk))) with [h104] as h104u
  rw [leBytes64_length]
  iDestruct (uninit_off_merge2 (allocaBase 0) 88 16 8) with [hg88 h104u] as hm88a
  iDestruct (uninit_off_merge2 (allocaBase 0) 88 24 8) with [hm88a hg112] as hg88_32
  by_cases hc : up.capMk = 0
  · simp only [hc, ↓reduceIte]
    dsimp only [spqrStatesFromPb_ir_364]; wp_br_t
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 up.bufMk)) with [h168] as h168u
    rw [leBytes64_length]
    iDestruct (uninit_off_merge2 (allocaBase 0) 152 16 8) with [hg152 h168u] as hm152
    iDestruct (uninit_off_merge2 (allocaBase 0) 152 24 40) with [hm152 hg176] as hg152_64
    iApply (arm9_err_366 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa); iFrame!
  · have hne : (BitVec.ofNat 64 up.capMk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hc (nat_eq_zero_of_ofNat64_beq up.mk63 (beq_iff_eq.mpr h))
    simp only [hc, ↓reduceIte]
    iDestruct hmk as [hu hblk]
    dsimp only [spqrStatesFromPb_ir_364]; wp_br_false hne
    wp_steps
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 up.bufMk)) with [h168] as h168u
    rw [leBytes64_length]
    iDestruct (uninit_off_merge2 (allocaBase 0) 152 16 8) with [hg152 h168u] as hm152
    iDestruct (uninit_off_merge2 (allocaBase 0) 152 24 40) with [hm152 hg176] as hg152_64
    have _ : up.capMk < 2 ^ 63 := up.mk63
    v2_dealloc hctx, deps, up.bufMk, up.capMk, pa, sa, hu, hblk, hheap, up.mk_ne
    wp_steps; dsimp only [spqrStatesFromPb_ir_365]; wp_jump
    iApply (arm9_err_366 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa); iFrame!

private theorem arm9_err_362 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ up.dropHeaps ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 80 ∗
      ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
      ptsToUninit (allocaBase 0 + 88#64) 8 ∗
      ptsTo (allocaBase 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 8 ∗
      ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsToUninit (allocaBase 0 + 128#64) 16 ∗
      ptsTo (allocaBase 0 + 144#64) .full (leBytes64 up.bufHdr) ∗
      ptsToUninit (allocaBase 0 + 152#64) 16 ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
      ptsToUninit (allocaBase 0 + 224#64) 2088 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 362 [.i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 sretPtr, .i64 x24] := by
  iStart as [#hctx hdh hsretU hpb hheap hg0 h80 hg88 h96 h104 hg112 h120 hg128 h144 hg152 h168 hg176 h216 hg224 ha1]
  dsimp only [Ct1SentUcParts.dropHeaps]
  iDestruct hdh as [hrk [hmk [hhdr [hes hct]]]]
  wp_steps
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 96#64) (leBytes64 (BitVec.ofNat 64 up.capRk))) with [h96] as h96u
  rw [leBytes64_length]
  iDestruct (uninit_off_merge2 (allocaBase 0) 88 8 8) with [hg88 h96u] as hg88_16
  rw [show (8 : Nat) + 8 = 16 from rfl]
  iCombine hmk hhdr hes hct hsretU hpb hg0 h80 hg88_16 h104 hg112 h120 hg128 h144 hg152 h168 hg176 h216 hg224 ha1 as hKeep
  by_cases hc : up.capRk = 0
  · simp only [hc, ↓reduceIte]
    dsimp only [spqrStatesFromPb_ir_362]; wp_br_t
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[hmk hhdr] hes] hct] hsretU] hpb] hg0] h80] hg88_16] h104] hg112] h120] hg128] h144] hg152] h168] hg176] h216] hg224] ha1]
    iApply (arm9_err_364 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa); iFrame!
  · have hne : (BitVec.ofNat 64 up.capRk == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact hc (nat_eq_zero_of_ofNat64_beq up.rk63 (beq_iff_eq.mpr h))
    simp only [hc, ↓reduceIte]
    iDestruct hrk as [hu hblk]
    dsimp only [spqrStatesFromPb_ir_362]; wp_br_false hne
    wp_block; dsimp only [spqrStatesFromPb_ir_363]; wp_steps
    have _ : up.capRk < 2 ^ 63 := up.rk63
    v2_dealloc hctx, deps, up.bufRk, up.capRk, pa, sa, hu, hblk, hheap, up.rk_ne
    wp_steps; wp_jump
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[hmk hhdr] hes] hct] hsretU] hpb] hg0] h80] hg88_16] h104] hg112] h120] hg128] h144] hg152] h168] hg176] h216] hg224] ha1]
    iApply (arm9_err_364 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up x24 pa sa hsret herr hpa hsa); iFrame!

private theorem arm9_pack_ok_v2 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmid : mid376.length = 376)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hx20 : rb.x20 = 11#64) (hx18 : rb.x18 = BitVec.ofNat 64 up.capRk) (hx9 : rb.x9 = up.bufRk)
    (hx12 : rb.x12 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx30 : rb.x30 = BitVec.ofNat 64 up.capMk) (hx16 : rb.x16 = up.bufMk)
    (hx7 : rb.x7 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hx13 : rb.x13 = BitVec.ofNat 64 up.capHdr) (hx15 : rb.x15 = up.bufHdr)
    (hx1 : rb.x1 = BitVec.ofNat 64 uc.hdr.length) (hx0 : rb.x0 = BitVec.ofNat 64 up.capEs)
    (hx3 : rb.x3 = up.bufEs) (hx6 : rb.x6 = BitVec.ofNat 64 uc.es.length) (hx28 : rb.x28 = rb.x6 >>> 8)
    (hv3 : leBytes128 rb.simd.v3 = leBytes64 (BitVec.ofNat 64 up.capCt1) ++ leBytes64 up.bufCt1)
    (hx21 : rb.x21.truncate 8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8)
    (hs360_hi : readSlice s360 0x20 15 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch)
    (hx4 : rb.x4 = BitVec.ofNat 64 cap0) (hbbc0 : bbc.getD 0 0#8 = mid376.getD 0 0#8)
    (hs360_lo : s360.take 23 = readSlice mid376 1 23) (hs250_hi : s250.drop 0x20 = readSlice mid376 24 232)
    (hx5 : leBytes64 rb.x5 = readSlice mid376 256 8) (hx11 : leBytes64 rb.x11 = readSlice mid376 264 8)
    (hwf0 : leBytes64 wf0 = readSlice mid376 272 8) (hx24 : leBytes64 rb.x24 = readSlice mid376 280 8)
    (hw918 : leBytes64 w918 = readSlice mid376 288 8) (hx10 : leBytes64 rb.x10 = readSlice mid376 296 8)
    (hwc0 : leBytes64 wc0 = readSlice mid376 304 8) (hx26 : leBytes64 rb.x26 = readSlice mid376 312 8)
    (hx22 : leBytes64 rb.x22 = readSlice mid376 320 8) (hx2 : leBytes64 rb.x2 = readSlice mid376 328 8)
    (hx27 : leBytes64 rb.x27 = readSlice mid376 336 8) (hx14 : leBytes64 rb.x14 = readSlice mid376 344 8)
    (hwd8 : leBytes64 wd8 = readSlice mid376 352 8) (hx17 : leBytes64 rb.x17 = readSlice mid376 360 8)
    (hv4 : leBytes128 rb.simd.v4 = readSlice mid376 368 8 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))
    (hwa8 : wa8.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  rw [hres]
  have htail := pack_tail_218 sretPtr b94 s100 s250 s770 hs100 (by omega) hs770
  have hes_len : [rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7 = leBytes64 (BitVec.ofNat 64 uc.es.length) := by
    rw [hx28, hx6, lsr8_reconstruct_u64]
  have hct1_ep : [rb.x21.truncate 8] ++ readSlice s360 0x20 15 =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch := by
    rw [hx21, hs360_hi, ← List.append_assoc, byte0_append_drop1_u64]
  have hmid0 : [bbc.getD 0 0#8] = readSlice mid376 0 1 := by
    rw [hbbc0]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
  have hs090_eq : sretBytes090_190 bbc s250 s360 = readSlice mid376 0 256 := by
    unfold sretBytes090_190
    rw [hmid0, hs360_lo, hs250_hi, readSlice_adj_append mid376 0 1 23 (by omega),
      readSlice_adj_append mid376 0 24 232 (by omega)]
  have hm090 := merge_sret_090_190 sretPtr bbc s250 s360 hs250 hs360; rw [hs090_eq] at hm090
  have hm60 : ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) =
      ptsToU64 (sretPtr + 0x60#64) .full (BitVec.ofNat 64 uc.es.length) := by rw [hes_len]; rfl
  have hm68 : ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) =
      (ptsToU64 (sretPtr + 0x68#64) .full (BitVec.ofNat 64 up.capCt1) ∗ ptsToU64 (sretPtr + 0x70#64) .full up.bufCt1) := by
    rw [hv3, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm78 : ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) =
      (ptsToU64 (sretPtr + 0x78#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗ ptsToU64 (sretPtr + 0x80#64) .full uc.epoch) := by
    rw [hct1_ep, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm200 : ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsTo (sretPtr + 0x200#64) .full (readSlice mid376 368 8) ∗
        ptsToU64 (sretPtr + 0x208#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) := by
    dsimp only [ptsToU64]
    rw [hv4, ptsTo_append (by rw [readSlice_length (show 368 + 8 ≤ mid376.length by omega), leBytes64_length]; decide),
      readSlice_length (show 368 + 8 ≤ mid376.length by omega), BitVec.add_assoc]; rfl
  have hm_mid : (ptsTo (sretPtr + 0x90#64) .full (readSlice mid376 0 256) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
      ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
      ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗ ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
      ptsTo (sretPtr + 0x200#64) .full (readSlice mid376 368 8)) = ptsTo ((sretPtr + 0x88#64) + 8#64) .full mid376 := by
    dsimp only [ptsToU64]
    rw [hx5, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17]
    have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 376 := by decide) :
        (ptsTo (sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 n1) ∗
          ptsTo (sretPtr + BitVec.ofNat 64 o2) .full (readSlice mid376 (a1 + n1) n2)) =
          ptsTo (sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append mid376 a1 n1 n2 (by omega)]
    rw [mstep 0x1f8 0x200 360 8 8, mstep 0x1f0 0x1f8 352 8 16, mstep 0x1e8 0x1f0 344 8 24,
      mstep 0x1e0 0x1e8 336 8 32, mstep 0x1d8 0x1e0 328 8 40, mstep 0x1d0 0x1d8 320 8 48,
      mstep 0x1c8 0x1d0 312 8 56, mstep 0x1c0 0x1c8 304 8 64, mstep 0x1b8 0x1c0 296 8 72,
      mstep 0x1b0 0x1b8 288 8 80, mstep 0x1a8 0x1b0 280 8 88, mstep 0x1a0 0x1a8 272 8 96,
      mstep 0x198 0x1a0 264 8 104, mstep 0x190 0x198 256 8 112, mstep 0x90 0x190 0 256 120,
      show readSlice mid376 0 376 = mid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)],
      BitVec.add_assoc]; rfl
  have hp_rk := pack_byteVec_hdr m (sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have hp_mk := pack_byteVec_hdr m (sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have hp_hdr := pack_byteVec_hdr m (sretPtr + 0x38#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
  have hp_es := pack_byteVec_hdr m (sretPtr + 0x50#64) uc.es up.capEs up.bufEs (add_ofNat_bound hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
  have hp_ct1 := pack_byteVec_hdr m (sretPtr + 0x68#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  have hp_dec := pack_polyDecoder_u64Done m.Block (sretPtr + 0x88#64) dec cap0 mid376 rb.x4 (BitVec.ofNat 64 dec.ptsNeeded) wa8
    (add_ofNat_bound hsret (by decide)) hmid hx4 rfl hwa8
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm090 hm60 hm68 hm78 hm200 hm_mid hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn, Ct1SentUcParts.liveHeaps, spqrAuthApi]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8 [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [[hrk [hmk [hhdr [hes hct]]]] hcore]]
  iDestruct (htail) with [hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  rw [hm60, hm68, hm78, hm200]
  iDestruct hw68 as [hw68a hw70a]
  iDestruct hw78 as [hw78a hw80a]
  iDestruct hw200 as [hw200a hw208a]
  iCombine hw90 hwa8 as h090all
  have h090_ent : (ptsTo (sretPtr + 144#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 168#64) .full (s250.drop 32)) ⊢ ptsTo (sretPtr + 144#64) .full (readSlice mid376 0 256) := by
    iStart as [a b]; rw [← hm090]; iFrame!
  iDestruct (h090_ent) with [h090all] as h090
  iCombine h090 hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 hw1c0 hw1c8 hw1d0 hw1d8 hw1e0 hw1e8 hw1f0 hw1f8 hw200a as hmidall
  have hmid_ent : (((((((((((((((ptsTo (sretPtr + 144#64) .full (readSlice mid376 0 256) ∗
      ptsToU64 (sretPtr + 400#64) .full rb.x5) ∗ ptsToU64 (sretPtr + 408#64) .full rb.x11) ∗
      ptsToU64 (sretPtr + 416#64) .full wf0) ∗ ptsToU64 (sretPtr + 424#64) .full rb.x24) ∗
      ptsToU64 (sretPtr + 432#64) .full w918) ∗ ptsToU64 (sretPtr + 440#64) .full rb.x10) ∗
      ptsToU64 (sretPtr + 448#64) .full wc0) ∗ ptsToU64 (sretPtr + 456#64) .full rb.x26) ∗
      ptsToU64 (sretPtr + 464#64) .full rb.x22) ∗ ptsToU64 (sretPtr + 472#64) .full rb.x2) ∗
      ptsToU64 (sretPtr + 480#64) .full rb.x27) ∗ ptsToU64 (sretPtr + 488#64) .full rb.x14) ∗
      ptsToU64 (sretPtr + 496#64) .full wd8) ∗ ptsToU64 (sretPtr + 504#64) .full rb.x17) ∗
      ptsTo (sretPtr + 512#64) .full (readSlice mid376 368 8)) ⊢ ptsTo (sretPtr + 144#64) .full mid376 := by
    iStart as [[[[[[[[[[[[[[[a b] c] d] e] f] g] h] i] j] k] l] m1] n] o] p]
    rw [← hm_mid]; iFrame!
  iDestruct (hmid_ent) with [hmidall] as hmidP
  iDestruct (hp_rk) with [hw8 hw10 hw18 hrk] as hRkOwn
  iDestruct (hp_mk) with [hw20 hw28 hw30 hmk] as hMkOwn
  iDestruct (hp_hdr) with [hw38 hw40 hw48 hhdr] as hHdrOwn
  iDestruct (hp_es) with [hw50 hw58 hw60 hes] as hEsOwn
  iDestruct (hp_ct1) with [hw68a hw70a hw78a hct] as hCt1Own
  iDestruct (hp_dec) with [hw88 hmidP hw208a hw210 hcore] as hDecOwn
  iExists tail
  iSplitL []
  · iPureIntro; exact ⟨hsret, htl⟩
  · iSplitR [hRkOwn hMkOwn hHdrOwn hEsOwn hCt1Own hw80a hDecOwn htlP]
    · iExact hw0
    · iSplitR [hDecOwn htlP]
      · iSplitL []
        · iPureIntro; exact add_ofNat_bound hsret (by decide)
        · iSplitR [hHdrOwn hEsOwn hCt1Own hw80a]
          · iSplitL []
            · iPureIntro; exact add_ofNat_bound hsret (by decide)
            · iFrame!
          · iFrame!
      · iFrame!

private theorem arm9_ok_115 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 b94 s100 u250 u360lo u360m u360hi : List (BitVec 8))
    (wDone : BitVec 64) (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hb94 : b94.length = 4) (hs100 : s100.length = 328) (hu250 : u250.length = 32)
    (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8) (hu360hi : u360hi.length = 16)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let mid384 := mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)
    let x8hi := word64OfBytesLE ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1) 0
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit (allocaBase 0) 64 ∗
      ptsTo (allocaBase 0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsTo (allocaBase 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
      ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
      ptsToUninit (allocaBase 0 + 88#64) 8 ∗
      ptsTo (allocaBase 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 8 ∗
      ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsTo (allocaBase 0 + 128#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
      ptsToUninit (allocaBase 0 + 136#64) 4 ∗
      ptsTo (allocaBase 0 + 140#64) .full b94 ∗
      ptsTo (allocaBase 0 + 144#64) .full (leBytes64 up.bufHdr) ∗
      ptsToUninit (allocaBase 0 + 152#64) 8 ∗
      ptsTo (allocaBase 0 + 160#64) .full (leBytes64 wDone) ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 4 ∗
      ptsTo (allocaBase 0 + 180#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).headD 0#8))) ∗
      ptsTo (allocaBase 0 + 184#64) .full (leBytes64 (word64OfBytesLE (readSlice mid384 304 8) 0)) ∗
      ptsToUninit (allocaBase 0 + 192#64) 16 ∗
      ptsTo (allocaBase 0 + 208#64) .full (leBytes64 (word64OfBytesLE (readSlice mid384 352 8) 0)) ∗
      ptsToUninit (allocaBase 0 + 216#64) 8 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 (word64OfBytesLE (readSlice mid384 272 8) 0)) ∗
      ptsToUninit (allocaBase 0 + 240#64) 8 ∗
      ptsTo (allocaBase 0 + 248#64) .full s100 ∗
      ptsToUninit (allocaBase 0 + 576#64) 8 ∗
      ptsTo (allocaBase 0 + 584#64) .full u250 ∗
      ptsToUninit (allocaBase 0 + 616#64) 16 ∗ ptsToUninit (allocaBase 0 + 632#64) 16 ∗
      ptsToUninit (allocaBase 0 + 648#64) 16 ∗
      ptsTo (allocaBase 0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 72 16) 0)) ∗
      ptsTo (allocaBase 0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 88 16) 0)) ∗
      ptsTo (allocaBase 0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 104 16) 0)) ∗
      ptsTo (allocaBase 0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 120 16) 0)) ∗
      ptsTo (allocaBase 0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 136 16) 0)) ∗
      ptsTo (allocaBase 0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 152 16) 0)) ∗
      ptsTo (allocaBase 0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 168 16) 0)) ∗
      ptsTo (allocaBase 0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 184 16) 0)) ∗
      ptsTo (allocaBase 0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 200 16) 0)) ∗
      ptsTo (allocaBase 0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 216 16) 0)) ∗
      ptsTo (allocaBase 0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 232 16) 0)) ∗
      ptsTo (allocaBase 0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice mid384 248 8) 0)) ∗
      ptsToUninit (allocaBase 0 + 848#64) 8 ∗
      ptsTo (allocaBase 0 + 856#64) .full
        (writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)))
          15 (leBytes64 (word64OfBytesLE (readSlice mid384 16 8) 0))) ∗
      ptsTo (allocaBase 0 + 880#64) .full u360m ∗
      ptsTo (allocaBase 0 + 888#64) .full (writeSlice u360hi 7 (leBytes64 uc.epoch)) ∗
      ptsToUninit (allocaBase 0 + 904#64) 992 ∗
      ptsTo (allocaBase 0 + 1896#64) .full ((leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone).take 40) ∗
      ptsToUninit (allocaBase 0 + 1936#64) 376 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice mid384 288 8) 0))) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 115 [.v128 (word128OfBytesLE (readSlice mid384 24 16) 0),
         .v128 (word128OfBytesLE (readSlice mid384 40 16) 0),
         .v128 (word128OfBytesLE (readSlice mid384 56 16) 0),
         .i64 x8hi, .i64 sretPtr, .i64 up.bufRk,
         .i64 (word64OfBytesLE (readSlice mid384 328 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 336 8) 0),
         .i64 (BitVec.zeroExtend 64 11#32),
         .v128 (VDec.IR.evalSimdInsDupVecVal true false 24#5 3#4 (up.bufCt1.zeroExtend 128) ((BitVec.ofNat 64 up.capCt1).zeroExtend 128)),
         .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capHdr),
         .i64 (BitVec.ofNat 64 cap0),
         .i64 (word64OfBytesLE (readSlice mid384 256 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 264 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 280 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 296 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 344 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 312 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 320 8) 0),
         .i64 (word64OfBytesLE (readSlice mid384 360 8) 0),
         .v128 (word128OfBytesLE (readSlice mid384 368 16) 0)] := by
  intro mid384 x8hi
  have hmid384 : mid384.length = 384 := by simp [mid384, hmid]
  have hrmid : ∀ (o n : Nat), o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
    dsimp only [mid384]; exact readSlice_append_left (by omega)
  iStart as [hctx hsretU hpb hheap hucH hcore hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128 hg136 hb94 h144 hg152
    h160 h168 hg176 h180 h184 hg192 h208 hg216 h224 hg228 h232 hg240 hs100 hg576 hu250 h616u h632u h648u
    h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 hg848 h856 hu360m h888 hg904 hs770 hg1936 ha1]
  have h888_len : (writeSlice u360hi 7 (leBytes64 uc.epoch)).length = 16 :=
    (writeSlice_length_eq (by rw [hu360hi, leBytes64_length]; decide)).trans hu360hi
  iCombine hctx hsretU hpb hheap hucH hcore hg0 hg88 hg112 hg136 hb94 hg152 h160 hg176 h180 h184 hg192 h208
    hg216 hg228 h232 hg240 hs100 hg576 hu250 h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840
    hg848 h856 hu360m hg904 hs770 hg1936 ha1 as hB115Keep
  v2_block spqrStatesFromPb_ir_115
  iApply (wpOps_frame_opaque); iFrame [hB115Keep]; iIntros %K115 %hK115
  v2_auto_steps
  rw [hK115]; clear hK115; iIntros hB115Keep
  v2_term spqrStatesFromPb_ir_115
  v2_jump_fast
  iDestruct hB115Keep as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hucH] hcore] hg0] hg88] hg112] hg136] hb94] hg152] h160] hg176] h180] h184] hg192] h208] hg216] hg228] h232] hg240] hs100] hg576] hu250] h664] h680] h696] h712] h728] h744] h760] h776] h792] h808] h824] h840] hg848] h856] hu360m] hg904] hs770] hg1936] ha1]
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 64#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [h64] as h64u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 72#64) (leBytes64 (BitVec.ofNat 64 uc.es.length))) with [h72] as h72u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 80#64) (leBytes64 up.bufEs)) with [h80] as h80u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 96#64) (leBytes64 (BitVec.ofNat 64 up.capRk))) with [h96] as h96u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 104#64) (leBytes64 (BitVec.ofNat 64 up.capMk))) with [h104] as h104u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 120#64) (leBytes64 (BitVec.ofNat 64 up.capEs))) with [h120] as h120u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 128#64) (leBytes64 (BitVec.ofNat 64 uc.hdr.length))) with [h128] as h128u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 144#64) (leBytes64 up.bufHdr)) with [h144] as h144u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 168#64) (leBytes64 up.bufMk)) with [h168] as h168u
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) _) with [h224] as h224u
  simp only [leBytes64_length, leBytes32_length]
  have hmg0 : (ptsToUninit (allocaBase 0) 64 ∗ ptsToUninit (allocaBase 0 + 64#64) 8 ∗
      ptsToUninit (allocaBase 0 + 72#64) 8 ∗ ptsToUninit (allocaBase 0 + 80#64) 8 ∗
      ptsToUninit (allocaBase 0 + 88#64) 8 ∗ ptsToUninit (allocaBase 0 + 96#64) 8 ∗
      ptsToUninit (allocaBase 0 + 104#64) 8 ∗ ptsToUninit (allocaBase 0 + 112#64) 8 ∗
      ptsToUninit (allocaBase 0 + 120#64) 8 ∗ ptsToUninit (allocaBase 0 + 128#64) 8 ∗
      ptsToUninit (allocaBase 0 + 136#64) 4) ⊢ ptsToUninit (allocaBase 0) 140 := by
    apply Entails.of_eq; symm
    rw [uninit_0_split (allocaBase 0) 64 76, uninit_off_split (allocaBase 0) 64 8 68,
      uninit_off_split (allocaBase 0) 72 8 60, uninit_off_split (allocaBase 0) 80 8 52,
      uninit_off_split (allocaBase 0) 88 8 44, uninit_off_split (allocaBase 0) 96 8 36,
      uninit_off_split (allocaBase 0) 104 8 28, uninit_off_split (allocaBase 0) 112 8 20,
      uninit_off_split (allocaBase 0) 120 8 12, uninit_off_split (allocaBase 0) 128 8 4]
  iDestruct (hmg0) with [hg0 h64u h72u h80u hg88 h96u h104u hg112 h120u h128u hg136] as hg0_140
  iDestruct (uninit_off_merge2 (allocaBase 0) 144 8 8) with [h144u hg152] as hg144_16
  iDestruct (uninit_off_merge2 (allocaBase 0) 168 8 4) with [h168u hg176] as hg168_12
  iDestruct (uninit_off_merge2 (allocaBase 0) 224 4 4) with [h224u hg228] as hg224_8
  iDestruct (uninit_off_merge2 (allocaBase 0) 216 8 8) with [hg216 hg224_8] as hg216_16
  iCombine hu250 h616u h632u h648u h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 as hs250_all
  iDestruct (v2_stage_merge_s250_L (allocaBase 0) u250 mid384 24 hu250 (by omega)) with [hs250_all] as hs250
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice mid384 16 8) 0))
  set b888 := writeSlice (writeSlice u360hi 7 (leBytes64 uc.epoch)) 0 (leBytes64 x8hi)
  have hb856_len : b856.length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)) (off := 0) (by rw [hu360lo, leBytes128_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes64_length]; decide)).trans (h1.trans hu360lo)
  have hb888_len : b888.length = 16 := (writeSlice_length_eq (by rw [h888_len, leBytes64_length]; decide)).trans h888_len
  iCombine h856 hu360m h888 as hs360_all
  have hs360_ent : ((ptsTo (allocaBase 0 + 856#64) .full b856 ∗ ptsTo (allocaBase 0 + 880#64) .full u360m) ∗
      ptsTo (allocaBase 0 + 888#64) .full b888) ⊢ ptsTo (allocaBase 0 + 856#64) .full (b856 ++ u360m ++ b888) := by
    iStart as [[a b] c]; iApply (v2_stage_merge_s360 (allocaBase 0) b856 u360m b888 hb856_len hu360m hb888_len); iFrame!
  iDestruct (hs360_ent) with [hs360_all] as hs360
  set s250 := u250 ++ readSlice mid384 24 232
  set s360 := b856 ++ u360m ++ b888
  set s770 := (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone).take 40
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (show 24 + 232 ≤ mid384.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hb856_len, hu360m, hb888_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid384]
  have hs360_lo : s360.take 23 = readSlice mid376 1 23 := by
    dsimp only [s360]
    rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    dsimp only [b856]
    rw [hrmid 1 16 (by decide), hrmid 16 8 (by decide),
      leBytes128_word128_readSlice16 mid376 1 (by omega), leBytes64_word64_readSlice8 mid376 16 (by omega)]
    exact (ws_s360_lo_take23 u360lo mid376 1 hu360lo (by omega)).2
  have hs360_hi : readSlice s360 0x20 15 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch := by
    rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]
    dsimp only [s360]
    rw [List.drop_append, show (b856 ++ u360m).length = 32 by simp [hb856_len, hu360m],
      List.drop_of_length_le (by simp [hb856_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero]
    exact ws_s360_hi_arm9 u360hi (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu360hi
  have hs250_hi : s250.drop 0x20 = readSlice mid376 24 232 := by
    dsimp only [s250]
    rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero,
      hrmid 24 232 (by decide)]
  have hv4_eq : leBytes128 (word128OfBytesLE (readSlice mid384 368 16) 0) =
      readSlice mid376 368 8 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [leBytes128_word128_readSlice16 mid384 368 (by omega)]
    unfold readSlice; dsimp only [mid384]
    rw [List.drop_append_of_le_length (by omega), List.take_append,
      show (mid376.drop 368).length = 8 by simp [hmid],
      List.take_of_length_le (show (mid376.drop 368).length ≤ 16 by simp [hmid]),
      List.take_of_length_le (show (mid376.drop 368).length ≤ 8 by simp [hmid]),
      show 16 - 8 = 8 by decide, List.take_of_length_le (by simp)]
  have hbbc0 : (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).headD 0#8))).getD 0 0#8 = mid376.getD 0 0#8 := by
    rw [hrmid 0 1 (by decide), list_headD_eq_getD0]
    have : (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0 1).getD 0 0#8))).getD 0 0#8 =
        (readSlice mid376 0 1).getD 0 0#8 := by
      unfold leBytes32; simp only [List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
    rw [this]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
  have hx21_t8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))).truncate 8 =
      (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
    have hb : (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [hb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, show i < 32 by omega,
      show i < 64 by omega, decide_true, Bool.true_and]
  have hl8 (o : Nat) (ho : o + 8 ≤ 376) : leBytes64 (word64OfBytesLE (readSlice mid384 o 8) 0) = readSlice mid376 o 8 := by
    rw [hrmid o 8 ho]; exact leBytes64_word64_readSlice8 mid376 o (by omega)
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 wDone (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).headD 0#8)))
    (word64OfBytesLE (readSlice mid384 304 8) 0) (word64OfBytesLE (readSlice mid384 352 8) 0)
    (word64OfBytesLE (readSlice mid384 272 8) 0) s100 s250 s360 s770
    (word64OfBytesLE (readSlice mid384 288 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len hs770_len hpa hsa
    (arm9_pack_ok_v2 sretPtr pb uc up dec cap0 mid376 _ b94 wDone _ _ _ _ s100 s250 s360 s770 _
      hsret hmid hs100 hs250_len hs360_len hs770_len hres
      (by dsimp only [mkOk429Regs]; decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (leBytes128_simdIns64_hi _ _) hx21_t8 hs360_hi rfl hbbc0 hs360_lo hs250_hi
      (hl8 256 (by decide)) (hl8 264 (by decide)) (hl8 272 (by decide)) (hl8 280 (by decide))
      (hl8 288 (by decide)) (hl8 296 (by decide)) (hl8 304 (by decide)) (hl8 312 (by decide))
      (hl8 320 (by decide)) (hl8 328 (by decide)) (hl8 336 (by decide)) (hl8 344 (by decide))
      (hl8 352 (by decide)) (hl8 360 (by decide)) hv4_eq hwDone))
  dsimp only [V2OkStageGaps, V2OkStageOwn]; iFrame!

private theorem arm9_ok_114 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (b248 : List (BitVec 8)) (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hb248_len : b248.length = 16)
    (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit (allocaBase 0) 64 ∗
      ptsTo (allocaBase 0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsTo (allocaBase 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
      ptsTo (allocaBase 0 + 80#64) .full (leBytes64 up.bufEs) ∗
      ptsToUninit (allocaBase 0 + 88#64) 8 ∗
      ptsTo (allocaBase 0 + 96#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 8 ∗
      ptsTo (allocaBase 0 + 120#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsTo (allocaBase 0 + 128#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
      ptsToUninit (allocaBase 0 + 136#64) 8 ∗
      ptsTo (allocaBase 0 + 144#64) .full (leBytes64 up.bufHdr) ∗
      ptsToUninit (allocaBase 0 + 152#64) 16 ∗
      ptsTo (allocaBase 0 + 168#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 176#64) 40 ∗
      ptsTo (allocaBase 0 + 216#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 12 ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (allocaBase 0 + 248#64) .full b248 ∗
      ptsToUninit (allocaBase 0 + 264#64) 1632 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full mid376 ∗
      ptsTo (allocaBase 0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
      ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 wDone) ∗
      ptsToUninit (allocaBase 0 + 2296#64) 16 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 114 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufRk, .i64 up.bufCt1, .i64 sretPtr, .i64 (BitVec.ofNat 64 cap0)] := by
  iStart as [hctx hsretU hpb hheap hucH hcore hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128 hg136 h144 hg152
    h168 hg176 h216 h224 hg228 h240 h248 hg264 h1896 hmidP h2280 h2288 hg2296 ha1]
  -- Split staging regions out of hg136, hg152, hg176, hg228, hg264
  have hsp136 : ptsToUninit (allocaBase 0 + 136#64) 8 =
      (ptsToUninit (allocaBase 0 + 136#64) 4 ∗ ptsToUninit (allocaBase 0 + 140#64) 4) := by
    rw [uninit_off_split (allocaBase 0) 136 4 4]
  have hsp152 : ptsToUninit (allocaBase 0 + 152#64) 16 =
      (ptsToUninit (allocaBase 0 + 152#64) 8 ∗ ptsToUninit (allocaBase 0 + 160#64) 8) := by
    rw [uninit_off_split (allocaBase 0) 152 8 8]
  have hsp176 : ptsToUninit (allocaBase 0 + 176#64) 40 =
      (ptsToUninit (allocaBase 0 + 176#64) 4 ∗ ptsToUninit (allocaBase 0 + 180#64) 4 ∗
        ptsToUninit (allocaBase 0 + 184#64) 8 ∗ ptsToUninit (allocaBase 0 + 192#64) 16 ∗
        ptsToUninit (allocaBase 0 + 208#64) 8) := by
    rw [uninit_off_split (allocaBase 0) 176 4 36, uninit_off_split (allocaBase 0) 180 4 32,
      uninit_off_split (allocaBase 0) 184 8 24, uninit_off_split (allocaBase 0) 192 16 8]
  have hsp228 : ptsToUninit (allocaBase 0 + 228#64) 12 =
      (ptsToUninit (allocaBase 0 + 228#64) 4 ∗ ptsToUninit (allocaBase 0 + 232#64) 8) := by
    rw [uninit_off_split (allocaBase 0) 228 4 8]
  have hsp264 : ptsToUninit (allocaBase 0 + 264#64) 1632 =
      (ptsToUninit (allocaBase 0 + 264#64) 312 ∗ ptsToUninit (allocaBase 0 + 576#64) 8 ∗
        ptsToUninit (allocaBase 0 + 584#64) 32 ∗ ptsToUninit (allocaBase 0 + 616#64) 16 ∗
        ptsToUninit (allocaBase 0 + 632#64) 16 ∗ ptsToUninit (allocaBase 0 + 648#64) 16 ∗
        ptsToUninit (allocaBase 0 + 664#64) 16 ∗ ptsToUninit (allocaBase 0 + 680#64) 16 ∗
        ptsToUninit (allocaBase 0 + 696#64) 16 ∗ ptsToUninit (allocaBase 0 + 712#64) 16 ∗
        ptsToUninit (allocaBase 0 + 728#64) 16 ∗ ptsToUninit (allocaBase 0 + 744#64) 16 ∗
        ptsToUninit (allocaBase 0 + 760#64) 16 ∗ ptsToUninit (allocaBase 0 + 776#64) 16 ∗
        ptsToUninit (allocaBase 0 + 792#64) 16 ∗ ptsToUninit (allocaBase 0 + 808#64) 16 ∗
        ptsToUninit (allocaBase 0 + 824#64) 16 ∗ ptsToUninit (allocaBase 0 + 840#64) 8 ∗
        ptsToUninit (allocaBase 0 + 848#64) 8 ∗ ptsToUninit (allocaBase 0 + 856#64) 24 ∗
        ptsToUninit (allocaBase 0 + 880#64) 8 ∗ ptsToUninit (allocaBase 0 + 888#64) 16 ∗
        ptsToUninit (allocaBase 0 + 904#64) 992) := by
    rw [uninit_off_split (allocaBase 0) 264 312 1320, uninit_off_split (allocaBase 0) 576 8 1312,
      uninit_off_split (allocaBase 0) 584 32 1280, uninit_off_split (allocaBase 0) 616 16 1264,
      uninit_off_split (allocaBase 0) 632 16 1248, uninit_off_split (allocaBase 0) 648 16 1232,
      uninit_off_split (allocaBase 0) 664 16 1216, uninit_off_split (allocaBase 0) 680 16 1200,
      uninit_off_split (allocaBase 0) 696 16 1184, uninit_off_split (allocaBase 0) 712 16 1168,
      uninit_off_split (allocaBase 0) 728 16 1152, uninit_off_split (allocaBase 0) 744 16 1136,
      uninit_off_split (allocaBase 0) 760 16 1120, uninit_off_split (allocaBase 0) 776 16 1104,
      uninit_off_split (allocaBase 0) 792 16 1088, uninit_off_split (allocaBase 0) 808 16 1072,
      uninit_off_split (allocaBase 0) 824 16 1056, uninit_off_split (allocaBase 0) 840 8 1048,
      uninit_off_split (allocaBase 0) 848 8 1040, uninit_off_split (allocaBase 0) 856 24 1016,
      uninit_off_split (allocaBase 0) 880 8 1008, uninit_off_split (allocaBase 0) 888 16 992]
  rw [hsp136, hsp152, hsp176, hsp228, hsp264]; clear hsp136 hsp152 hsp176 hsp228 hsp264
  iDestruct hg136 as [hg136a hb94u]
  iDestruct hg152 as [hg152a h160u]
  iDestruct hg176 as [hg176a [h180u [h184u [hg192 h208u]]]]
  iDestruct hg228 as [hg228a h232u]
  iDestruct hg264 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u
    [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [hu360lo [hu360m [hu360hi hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94⟩
  iMaterialize hs100u as ⟨%s100tail, %hs100t, hs100t⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250⟩
  iMaterialize hu360lo as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize hu360m as ⟨%u360m, %hu360m, hu360m⟩
  iMaterialize hu360hi as ⟨%u360hi, %hu360hi, h888⟩
  -- Merge mid376 ++ ptsNeeded (384B at a0+1904) and lenRk ++ b248 (24B at a0+240)
  set mid384 := mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)
  have hmid384 : mid384.length = 384 := by simp [mid384, hmid]
  have hm_mid384 : (ptsTo (allocaBase 0 + 1904#64) .full mid376 ∗
      ptsTo (allocaBase 0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))) =
      ptsTo (allocaBase 0 + 1904#64) .full mid384 := by
    symm; rw [ptsTo_append (by simp [hmid]), hmid, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine hmidP h2280 as hmid384P; rw [hm_mid384]
  set b240 := leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++ b248
  have hb240_len : b240.length = 24 := by simp [b240, hb248_len]
  have hm_b240 : (ptsTo (allocaBase 0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (allocaBase 0 + 248#64) .full b248) = ptsTo (allocaBase 0 + 240#64) .full b240 := by
    symm; rw [ptsTo_append (by simp [hb248_len]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h240 h248 as hb240P; rw [hm_b240]
  -- Frame untouched state and split B114 (128 ops) at k = 75
  iCombine hctx hsretU hpb hheap hucH hcore hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128 hg136a hb94
    h144 hg152a h168 hg176a hg192 h224 hg228a hs100t hg576 hu250 h616u h632u h648u hg848 hu360m hg904
    h1896 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_114
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K114 %hK114
  v2_auto_steps
  rw [hK114]; clear hK114; iIntros hKeep
  v2_term spqrStatesFromPb_ir_114
  v2_jump_fast
  -- Reassemble and normalize b240 slices before calling arm9_ok_115
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hctx hsretU] hpb] hheap] hucH] hcore] hg0] h64] h72] h80] hg88] h96] h104] hg112] h120] h128] hg136a] hb94] h144] hg152a] h168] hg176a] hg192] h224] hg228a] hs100t] hg576] hu250] h616u] h632u] h648u] hg848] hu360m] hg904] h1896] hg2296]
  have hr15 : word64OfBytesLE (readSlice b240 15 8) 0 = uc.epoch := by
    have h : readSlice b240 15 8 = leBytes64 uc.epoch := by
      unfold readSlice; dsimp only [b240]
      rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append]
      exact hb248_r7
    rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr0 : word64OfBytesLE (readSlice b240 0 8) 0 = BitVec.ofNat 64 uc.auth.rootKey.length := by
    rw [readSlice_append_left (by simp), show readSlice (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) 0 8 =
      leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) by unfold readSlice; simp, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr8 : readSlice b240 8 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1 := by
    unfold readSlice; dsimp only [b240]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]), leBytes64_length, List.nil_append, Nat.sub_self, List.drop_zero]
    exact hb248_t8
  rw [hr15, hr0, hr8]
  -- Split b240 back to uninit a0+240 (8B) and b248 ++ s100tail (328B at a0+248)
  rw [← hm_b240]; iDestruct hb240P as [h240 h248]
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length))) with [h240] as hg240
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 216#64) (leBytes64 (BitVec.ofNat 64 up.capHdr))) with [h216] as hg216
  rw [leBytes64_length]
  have hm_s100 : (ptsTo (allocaBase 0 + 248#64) .full b248 ∗ ptsTo (allocaBase 0 + 264#64) .full s100tail) =
      ptsTo (allocaBase 0 + 248#64) .full (b248 ++ s100tail) := by
    symm; rw [ptsTo_append (by simp [hb248_len, hs100t]), hb248_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h248 hs100t as hs100; rw [hm_s100]
  -- Merge a0+1896 (8B) + mid384 (384B) + wDone (8B) into 400B -> split to s770 (40B) + uninit 376B
  have hm400 : (ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full mid384 ∗
      ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 wDone)) ⊢
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone) := by
    have h1 : (ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
        ptsTo (allocaBase 0 + 1904#64) .full mid384) =
        ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384) := by
      symm; rw [ptsTo_append (by simp [hmid384]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h2 : (ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384) ∗
        ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 wDone)) =
        ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone) := by
      symm; rw [ptsTo_append (by simp [hmid384]), List.length_append, leBytes64_length, hmid384, BitVec.add_assoc, ← BitVec.ofNat_add]
    iStart as [a [b c]]; iCombine a b as ab; rw [h1]; iCombine ab c as abc; rw [h2]; iExact abc
  iDestruct (hm400) with [h1896 hmid384P h2288] as hdec400
  iCombine hdec400 hg2296 as hdec416
  iMod (v2_split_400_to_s770 (allocaBase 0) (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone)
    (by simp [hmid384])) with [hdec416] as [hs770 hg1936]
  iApply (arm9_ok_115 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up dec cap0 mid376
    b94 (b248 ++ s100tail) u250 u360lo u360m u360hi wDone pa sa
    hab hsret hres hmid hwDone hb94 (by simp [hb248_len, hs100t]) hu250 hu360lo hu360m hu360hi hpa hsa)
  iFrame!

private theorem arm9_b113_call (u : V1State.Unchunked.Ct1Sent) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (rek : PolynomialDecoder) (capDec : Nat)
    (src32 b248 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hrek_pb : v.receivingEk = some rek)
    (hpts576 : rek.ptsNeeded = 0x240#32)
    (hct1_ok : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (h32 : src32.length = 32) (_hcap63 : capDec < 2 ^ 63)
    (hb248_len : b248.length = 16)
    (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder rek) ≤ pa1)
    (hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder rek) ≤ sa1)
    (hpa_rem : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.decPhysNeed (pbToProtoPolyDecoder rek))
    (hsa_rem : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder rek)) :
    let w20 := word64OfBytesLE (readSlice src32 0 8) 0
    let w23 := word64OfBytesLE (readSlice src32 24 8) 0
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x88 ∗
      ptsTo (pbPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 capDec) ++ src32) ∗
      ptsToUninit (pbPtr + 0xb0#64) 48 ∗
      OptDecHeap m.Block (some rek) (BitVec.ofNat 64 capDec) src32 ∗
      up.liveHeaps ∗ m.Heap pa1 sa1 ∗
      ptsToUninit (allocaBase 0) 104 ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 136 ∗
      ptsTo (allocaBase 0 + 248#64) .full b248 ∗
      ptsToUninit (allocaBase 0 + 264#64) 2048 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 113 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))),
         .i64 pbPtr, .i64 (BitVec.ofNat 64 up.capRk), .i64 up.bufHdr, .i64 w20,
         .i64 (BitVec.ofNat 64 uc.auth.macKey.length), .i64 (BitVec.ofNat 64 uc.es.length),
         .i64 up.bufEs, .i64 (BitVec.ofNat 64 up.capEs), .i64 (BitVec.ofNat 64 uc.hdr.length),
         .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
         .i64 (BitVec.ofNat 64 capDec), .i64 w23, .i64 (BitVec.ofNat 64 up.capCt1),
         .i64 up.bufRk, .i64 up.bufCt1, .i64 sretPtr] := by
  intro w20 w23
  have hab0 : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  iStart as [#hctx hsretU hpbLo hpbDec hpbHi hdecH hucH hheap ha0_0 h104 ha0_112 h248 ha0_264 ha1]
  have hsp0 : ptsToUninit (allocaBase 0) 104 =
      (ptsToUninit (allocaBase 0) 64 ∗
        ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit ((allocaBase 0 + 64#64) + 8#64) 8 ∗
        ptsToUninit (allocaBase 0 + 80#64) 8 ∗ ptsToUninit (allocaBase 0 + 88#64) 8 ∗
        ptsToUninit (allocaBase 0 + 96#64) 8) := by
    rw [uninit_0_split (allocaBase 0) 64 40, uninit_off_split (allocaBase 0) 64 16 24,
      ptsToUninit_add (addr := allocaBase 0 + 64#64) (m := 8) (n := 8) (by decide),
      uninit_off_split (allocaBase 0) 80 8 16, uninit_off_split (allocaBase 0) 88 8 8, sepConj_assoc]
  have hsp112 : ptsToUninit (allocaBase 0 + 112#64) 136 =
      (ptsToUninit (allocaBase 0 + 112#64) 8 ∗
        ptsToUninit (allocaBase 0 + 120#64) 8 ∗ ptsToUninit ((allocaBase 0 + 120#64) + 8#64) 8 ∗
        ptsToUninit (allocaBase 0 + 136#64) 8 ∗ ptsToUninit (allocaBase 0 + 144#64) 8 ∗
        ptsToUninit (allocaBase 0 + 152#64) 16 ∗ ptsToUninit (allocaBase 0 + 168#64) 8 ∗
        ptsToUninit (allocaBase 0 + 176#64) 40 ∗ ptsToUninit (allocaBase 0 + 216#64) 8 ∗
        ptsToUninit (allocaBase 0 + 224#64) 4 ∗ ptsToUninit (allocaBase 0 + 228#64) 12 ∗
        ptsToUninit (allocaBase 0 + 240#64) 8) := by
    rw [uninit_off_split (allocaBase 0) 112 8 128, uninit_off_split (allocaBase 0) 120 16 112,
      ptsToUninit_add (addr := allocaBase 0 + 120#64) (m := 8) (n := 8) (by decide),
      uninit_off_split (allocaBase 0) 136 8 104, uninit_off_split (allocaBase 0) 144 8 96,
      uninit_off_split (allocaBase 0) 152 16 80, uninit_off_split (allocaBase 0) 168 8 72,
      uninit_off_split (allocaBase 0) 176 40 32, uninit_off_split (allocaBase 0) 216 8 24,
      uninit_off_split (allocaBase 0) 224 4 20, uninit_off_split (allocaBase 0) 228 12 8, sepConj_assoc]
  have hsp264 : ptsToUninit (allocaBase 0 + 264#64) 2048 =
      (ptsToUninit (allocaBase 0 + 264#64) 640 ∗
        ptsToUninit (allocaBase 0 + 904#64) 8 ∗ ptsToUninit (allocaBase 0 + 912#64) 24 ∗
        ptsToUninit (allocaBase 0 + 936#64) 8 ∗ ptsToUninit (allocaBase 0 + 944#64) 952 ∗
        ptsToUninit (allocaBase 0 + 1896#64) 400 ∗ ptsToUninit (allocaBase 0 + 2296#64) 16) := by
    rw [uninit_off_split (allocaBase 0) 264 640 1408, uninit_off_split (allocaBase 0) 904 8 1400,
      uninit_off_split (allocaBase 0) 912 24 1376, uninit_off_split (allocaBase 0) 936 8 1368,
      uninit_off_split (allocaBase 0) 944 952 416, uninit_off_split (allocaBase 0) 1896 400 16]
  rw [hsp0, hsp112, hsp264]; clear hsp0 hsp112 hsp264
  iDestruct ha0_0 as [hg0 [h64 [h72 [h80 [hg88 h96]]]]]
  iDestruct ha0_112 as [hg112 [h120 [h128 [hg136 [h144 [hg152 [h168 [hg176 [h216 [h224 [hg228 h240]]]]]]]]]]]
  iDestruct ha0_264 as [hg264 [h904 [h912u [h936 [hg944 [h1896u hg2296]]]]]]
  iMaterialize h912u as ⟨%d24, %hd24, h912⟩
  set pb40 := leBytes64 (BitVec.ofNat 64 capDec) ++ src32
  have hpb40 : pb40.length = 40 := by simp [pb40, h32]
  -- Step ops 0..39 of B113 (stores + copy 40B to a0+904)
  iCombine hsretU hpbLo hpbHi hdecH hucH hheap hg0 hg88 h104 hg112 hg136 hg152 hg176 hg228 h248 hg264 hg944 h1896u hg2296 ha1 as hK113
  wp_block
  have hsp113 : spqrStatesFromPb_ir_113.ops = spqrStatesFromPb_ir_113.ops.take 40 ++ spqrStatesFromPb_ir_113.ops.drop 40 :=
    (List.take_append_drop 40 _).symm
  rw [hsp113]; clear hsp113
  iApply (wpOpsG_append _ _)
  iApply (wpOps_frame_opaque); iFrame [hK113]; iIntros %K113 %hK113
  conv => arg -1; pattern (List.take 40 spqrStatesFromPb_ir_113.ops); dsimp only [spqrStatesFromPb_ir_113, List.take]
  wp_steps
  v2_loadQ_s hpbDec, pbPtr + 0x88#64, pb40, 9
  v2_load_s hpbDec, pbPtr + 0x88#64, pb40, 24
  v2_store_s h912, allocaBase 0 + 912#64, d24, 0
  iDestruct (show (ptsToUninit (allocaBase 0 + 64#64) 8 ∗ ptsToUninit (allocaBase 0 + BitVec.ofNat 64 (64 + 8)) 8) ⊢ ptsToUninit (allocaBase 0 + 64#64) 16 by simpa using uninit_off_merge2 (allocaBase 0) 64 8 8) with [h64 h72] as h64_16
  iApply (VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; iFrame [h64_16]; iIntros [h64 h72]; wp_steps
  iDestruct (show (ptsToUninit (allocaBase 0 + 120#64) 8 ∗ ptsToUninit (allocaBase 0 + BitVec.ofNat 64 (120 + 8)) 8) ⊢ ptsToUninit (allocaBase 0 + 120#64) 16 by simpa using uninit_off_merge2 (allocaBase 0) 120 8 8) with [h120 h128] as h120_16
  iApply (VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch))
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; iFrame [h120_16]; iIntros [h120 h128]; wp_steps
  v2_storeQ_s h912, allocaBase 0 + 912#64, writeSlice d24 0 _, 1
  v2_store_s h912, allocaBase 0 + 912#64, writeSlice (writeSlice d24 0 _) 1 _, 16
  rw [hK113]; clear hK113; iIntros hK113
  iDestruct hK113 as [[[[[[[[[[[[[[[[[[[hsretU hpbLo] hpbHi] hdecH] hucH] hheap] hg0] hg88] h104] hg112] hg136] hg152] hg176] hg228] h248] hg264] hg944] h1896u] hg2296] ha1]
  -- Reconstruct ProtoPolyDecoderOwn at a0+904
  have hpbDec_u : ptsTo (pbPtr + 0x88#64) .full pb40 ⊢ |==> ptsToUninit (pbPtr + 0x88#64) 40 := by
    simpa [hpb40] using ptsTo_uninit_of_full (pbPtr + 0x88#64) pb40
  iMod (hpbDec_u) with [hpbDec] as hpbDecU
  iDestruct (uninit_merge2 pbPtr 0x88 40) with [hpbLo hpbDecU] as hpb176
  iDestruct (uninit_merge2 pbPtr 0xb0 48) with [hpb176 hpbHi] as hpbAll
  have hr_pb40_9 : readSlice pb40 9 16 = readSlice (src32.take 24) 1 16 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append,
      List.drop_take, List.take_take]; rfl
  have hr_pb40_24 : readSlice pb40 24 8 = readSlice (src32.take 24) 16 8 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append,
      List.drop_take, List.take_take]; rfl
  have hw20_eq : BitVec.truncate 8 w20 =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (src32.take 24) 0 1) 0) := by
    have hhd := congrArg (fun l => l.headD 0#8) (leBytes64_word64_readSlice8 src32 0 (by omega))
    have hlb : (leBytes64 w20).headD 0#8 = w20.truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [← hlb, show w20 = word64OfBytesLE (readSlice src32 0 8) 0 from rfl, hhd]
    cases src32 with
    | nil => simp at h32
    | cons b bs => rw [show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]; rfl
  have h912_eq : writeSlice (writeSlice (writeSlice d24 0 [BitVec.truncate 8 w20]) 1
      (leBytes128 (word128OfBytesLE (readSlice pb40 9 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice pb40 24 8) 0)) = src32.take 24 := by
    rw [hw20_eq, hr_pb40_9, hr_pb40_24, copy24_b1_q16_u8 d24 (src32.take 24) hd24 (by simp [List.length_take, h32]),
      List.take_take]
    rfl
  have h936_eq : leBytes64 w23 = src32.drop 24 := by
    dsimp only [w23]; rw [leBytes64_word64_readSlice8 src32 24 (by omega)]
    unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h32])]
  rw [h912_eq, h936_eq]; simp only [Nat.reduceAdd]
  have hm_src32 : (ptsTo (allocaBase 0 + 912#64) .full (src32.take 24) ∗
      ptsTo (allocaBase 0 + 936#64) .full (src32.drop 24)) = ptsTo (allocaBase 0 + 912#64) .full src32 := by
    symm; conv_lhs => rw [← List.take_append_drop 24 src32]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop, h32]),
      show (src32.take 24).length = 24 by simp [h32], BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h912 h936 as h912_32; rw [hm_src32]
  have hrepack : (ptsTo (allocaBase 0 + 904#64) .full (leBytes64 (BitVec.ofNat 64 capDec)) ∗
      ptsTo (allocaBase 0 + 912#64) .full src32 ∗
      OptDecHeap m.Block (some rek) (BitVec.ofNat 64 capDec) src32) ⊢
      ProtoPolyDecoderOwn m.Block (allocaBase 0 + 904#64) .full (pbToProtoPolyDecoder rek) := by
    have hr := repack_optPolyDec_some m.Block (allocaBase 0 + 904#64) rek (BitVec.ofNat 64 capDec) src32
      (add_ofNat_bound hab0 (by decide)) h32
    dsimp only [ptsToU64] at hr
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iStart as [a [b c]]; iApply (hr); iFrame!
  iDestruct (hrepack) with [h904 h912_32 hdecH] as hdec904
  -- Call #12: PolyDecoder::from_pb(a0+1896, a0+904)
  conv => arg -1; pattern (List.drop 40 spqrStatesFromPb_ir_113.ops); dsimp only [spqrStatesFromPb_ir_113, List.drop]
  obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rek)
  iDestruct (polyDecFromPbV2_fnSpecAt deps (allocaBase 0 + 1896#64) (allocaBase 0 + 904#64) (pbToProtoPolyDecoder rek) decRes pa1 sa1) with [#hctx] as #hcallDec
  wp_call
  dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [h1896u hdec904 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hdecRes, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpa_dec, hsa_dec⟩
    · iFrame!
  iIntros ⟨%pa2, %sa2, %hbud2, hdecOut, h904u, hheap⟩
  iDestruct (uninit_off_merge2 (allocaBase 0) 264 640 40) with [hg264 h904u] as hmA
  iDestruct (uninit_off_merge2 (allocaBase 0) 264 680 952) with [hmA hg944] as hg264_1632
  cases decRes with
  | error derr =>
    dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iDestruct hdecOut as [%_hb [htag [htb hrem391]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_113]
    wp_br_t
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 1896#64) (leBytes64 vecNoneNicheWord)) with [htag] as h1896a
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 1904#64) [StatesDefs.polyErrTagByte derr]) with [htb] as h1896b
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 64#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [h64] as h64u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 72#64) (leBytes64 (BitVec.ofNat 64 uc.es.length))) with [h72] as h72u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 128#64) (leBytes64 (BitVec.ofNat 64 uc.hdr.length))) with [h128] as h128u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) _) with [h224] as h224u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length))) with [h240] as h240u
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 248#64) b248) with [h248] as h248u
    simp only [leBytes64_length, leBytes32_length, hb248_len]
    have hmg0 : (ptsToUninit (allocaBase 0) 64 ∗ ptsToUninit (allocaBase 0 + 64#64) 8 ∗
        ptsToUninit (allocaBase 0 + 72#64) 8) ⊢ ptsToUninit (allocaBase 0) 80 := by
      apply Entails.of_eq; symm; rw [uninit_0_split (allocaBase 0) 64 16, uninit_off_split (allocaBase 0) 64 8 8]
    have hmg128 : (ptsToUninit (allocaBase 0 + 128#64) 8 ∗ ptsToUninit (allocaBase 0 + 136#64) 8) ⊢
        ptsToUninit (allocaBase 0 + 128#64) 16 := by
      apply Entails.of_eq; symm; rw [uninit_off_split (allocaBase 0) 128 8 8]
    have hmg224 : (ptsToUninit (allocaBase 0 + 224#64) 4 ∗ ptsToUninit (allocaBase 0 + 228#64) 12 ∗
        ptsToUninit (allocaBase 0 + 240#64) 8 ∗ ptsToUninit (allocaBase 0 + 248#64) 16 ∗
        ptsToUninit (allocaBase 0 + 264#64) 1632 ∗ ptsToUninit (allocaBase 0 + 1896#64) 8 ∗
        ptsToUninit (allocaBase 0 + 1904#64) 1 ∗ ptsToUninit (allocaBase 0 + 1905#64) 391 ∗
        ptsToUninit (allocaBase 0 + 2296#64) 16) ⊢ ptsToUninit (allocaBase 0 + 224#64) 2088 := by
      apply Entails.of_eq; symm
      rw [uninit_off_split (allocaBase 0) 224 4 2084, uninit_off_split (allocaBase 0) 228 12 2072,
        uninit_off_split (allocaBase 0) 240 8 2064, uninit_off_split (allocaBase 0) 248 16 2048,
        uninit_off_split (allocaBase 0) 264 1632 416, uninit_off_split (allocaBase 0) 1896 8 408,
        uninit_off_split (allocaBase 0) 1904 1 407, uninit_off_split (allocaBase 0) 1905 391 16]
    iDestruct (hmg0) with [hg0 h64u h72u] as hg0_80
    iDestruct (hmg128) with [h128u hg136] as hg128_16
    iDestruct (hmg224) with [h224u hg228 h240u h248u hg264_1632 h1896a h1896b hrem391 hg2296] as hg224_2088
    iMod (up.reclaimHeaps) with [hucH] as hdropH
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm9_err_362 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up _ pa2 sa2
      hsret herr (Nat.le_trans hpa_rem hbud2.1) (Nat.le_trans hsa_rem hbud2.2))
    iFrame!
  | ok dec =>
    dsimp only [PolyDecoderFromPbOutOwn]
    iDestruct (unpack_polyDecoderOwn m.Block (allocaBase 0 + 1896#64) dec) with [hdecOut] as
      ⟨%cap0, %mid376, %pad7d, %hdec_p, h1896, hmidP, h2280, h2288b, h2289p, hcore⟩
    obtain ⟨_, hcap0_63, hmid_len, hpad7d_len⟩ := hdec_p
    have h2288_eq : (ptsToU8 ((allocaBase 0 + 1896#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo ((allocaBase 0 + 1896#64) + 0x189#64) .full pad7d) =
        ptsTo (allocaBase 0 + 2288#64) .full (leBytes64 (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: pad7d) 0)) := by
      have h := (u64_u8_pad7_eq (allocaBase 0 + 2288#64) (if dec.isComplete then 1#8 else 0#8) pad7d hpad7d_len).1
      dsimp only [ptsToU64] at h
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h ⊢; exact h
    iCombine h2288b h2289p as h2288; rw [h2288_eq]
    dsimp only [ptsToU64]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    wp_steps; dsimp only [spqrStatesFromPb_ir_113]
    wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
    have hwDone : (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: pad7d) 0).truncate 8 =
        if dec.isComplete then 1#8 else 0#8 :=
      (u64_u8_pad7_eq (allocaBase 0 + 2288#64) (if dec.isComplete then 1#8 else 0#8) pad7d hpad7d_len).2
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm9_ok_114 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up dec cap0 mid376 _ b248 pa2 sa2
      hab hsret hres hmid_len hwDone hb248_len hb248_r7 hb248_t8
      (Nat.le_trans hpa_rem hbud2.1) (Nat.le_trans hsa_rem hbud2.2))
    iFrame!

private theorem arm9_b112_uc (u : V1State.Unchunked.Ct1Sent) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (w22 x20 x23 : BitVec 64) (src32 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hct1_ok : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (h32 : src32.length = 32)
    (hpts576 : match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32)
    (hdec_r : match v.receivingEk with
      | none => w22 = vecNoneNicheWord
      | some _ => ∃ capDec : Nat, capDec < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capDec ∧
          x20 = word64OfBytesLE (readSlice src32 0 8) 0 ∧
          x23 = word64OfBytesLE (readSlice src32 24 8) 0)
    (hpa_dec : optDecPhys deps v.receivingEk ≤ pa1)
    (hsa_dec : optDecSlots deps v.receivingEk ≤ sa1)
    (hpa_rem : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - optDecPhys deps v.receivingEk)
    (hsa_rem : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - optDecSlots deps v.receivingEk) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x88 ∗
      ptsTo (pbPtr + 0x88#64) .full (leBytes64 w22 ++ src32) ∗
      ptsToUninit (pbPtr + 0xb0#64) 48 ∗
      OptDecHeap m.Block v.receivingEk w22 src32 ∗
      up.liveHeaps ∗ m.Heap pa1 sa1 ∗
      ptsToUninit (allocaBase 0) 104 ∗
      ptsTo (allocaBase 0 + 104#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsToUninit (allocaBase 0 + 112#64) 1784 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full (leBytes64 up.bufRk) ∗
      ptsTo (allocaBase 0 + 1912#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (allocaBase 0 + 1920#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsTo (allocaBase 0 + 1928#64) .full (leBytes64 up.bufMk) ∗
      ptsTo (allocaBase 0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsTo (allocaBase 0 + 1944#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
      ptsTo (allocaBase 0 + 1952#64) .full (leBytes64 up.bufHdr) ∗
      ptsTo (allocaBase 0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
      ptsTo (allocaBase 0 + 1968#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
      ptsTo (allocaBase 0 + 1976#64) .full (leBytes64 up.bufEs) ∗
      ptsTo (allocaBase 0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
      ptsTo (allocaBase 0 + 1992#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
      ptsTo (allocaBase 0 + 2000#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 2008#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
      ptsTo (allocaBase 0 + 2016#64) .full (leBytes64 uc.epoch) ∗
      ptsToUninit (allocaBase 0 + 2024#64) 288 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 112 [.i64 w22, .i64 (BitVec.ofNat 64 up.capRk), .i64 pbPtr, .i64 x20,
             .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 x23, .i64 up.bufRk, .i64 sretPtr] := by
  iStart as [#hctx hsretU hpbLo hpbDec hpbHi hdecH hucH hheap ha0_0 h104 ha0_112
    h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 h2000 h2008 h2016 ha0_2024 ha1]
  -- Split a0+112 (1784B) into 136B + 16B (u248) + 1632B
  have hsp112 : ptsToUninit (allocaBase 0 + 112#64) 1784 =
      (ptsToUninit (allocaBase 0 + 112#64) 136 ∗ ptsToUninit (allocaBase 0 + 248#64) 16 ∗
        ptsToUninit (allocaBase 0 + 264#64) 1632) := by
    rw [uninit_off_split (allocaBase 0) 112 136 1648, uninit_off_split (allocaBase 0) 248 16 1632]
  rw [hsp112]; clear hsp112
  iDestruct ha0_112 as [ha0_112a [h248u ha0_264]]
  iMaterialize h248u as ⟨%u248, %hu248, h248⟩
  -- Merge h2008 + h2016 into 16B slice at a0+2008 for unaligned load at a0+2009 and byte load at a0+2008
  set ctEp16 := leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch
  have hctEp_len : ctEp16.length = 16 := by simp [ctEp16]
  have hm_ctEp : (ptsTo (allocaBase 0 + 2008#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
      ptsTo (allocaBase 0 + 2016#64) .full (leBytes64 uc.epoch)) =
      ptsTo (allocaBase 0 + 2008#64) .full ctEp16 := by
    symm; rw [ptsTo_append (by simp), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h2008 h2016 as hctEp; rw [hm_ctEp]
  -- Frame untouched state while stepping B112
  iCombine hsretU hpbLo hpbDec hpbHi hdecH hucH hheap ha0_0 h104 ha0_112a ha0_264
    h1896 h1904 h1912 h1920 ha0_2024 ha1 as hK112
  wp_block
  iApply (wpOps_frame_opaque); iFrame [hK112]; iIntros %K112 %hK112
  dsimp only [spqrStatesFromPb_ir_112]
  wp_steps
  v2_load_s hctEp, allocaBase 0 + 2008#64, ctEp16, 1
  v2_load_s hctEp, allocaBase 0 + 2008#64, ctEp16, 8
  v2_store_s h248, allocaBase 0 + 248#64, u248, 0
  v2_load_s hctEp, allocaBase 0 + 2008#64, ctEp16, 0
  have h248_1_len : (writeSlice u248 0 (leBytes64 (word64OfBytesLE (readSlice ctEp16 1 8) 0))).length = 16 :=
    (writeSlice_length_eq (by rw [hu248, leBytes64_length]; decide)).trans hu248
  v2_store_s h248, allocaBase 0 + 248#64,
    writeSlice u248 0 (leBytes64 (word64OfBytesLE (readSlice ctEp16 1 8) 0)), 7
  rw [hK112]; clear hK112; iIntros hK112
  iDestruct hK112 as [[[[[[[[[[[[[[[[hsretU hpbLo] hpbDec] hpbHi] hdecH] hucH] hheap] ha0_0] h104] ha0_112a] ha0_264] h1896] h1904] h1912] h1920] ha0_2024] ha1]
  -- Reclaim a0+1896..2024 (128B) back into a0+264..2312 (2048B)
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1896#64) (leBytes64 (BitVec.ofNat 64 up.capRk))) with [h1896] as u1896
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1904#64) (leBytes64 up.bufRk)) with [h1904] as u1904
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1912#64) (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length))) with [h1912] as u1912
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1920#64) (leBytes64 (BitVec.ofNat 64 up.capMk))) with [h1920] as u1920
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1928#64) (leBytes64 up.bufMk)) with [h1928] as u1928
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1936#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [h1936] as u1936
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1944#64) (leBytes64 (BitVec.ofNat 64 up.capHdr))) with [h1944] as u1944
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1952#64) (leBytes64 up.bufHdr)) with [h1952] as u1952
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1960#64) (leBytes64 (BitVec.ofNat 64 uc.hdr.length))) with [h1960] as u1960
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1968#64) (leBytes64 (BitVec.ofNat 64 up.capEs))) with [h1968] as u1968
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1976#64) (leBytes64 up.bufEs)) with [h1976] as u1976
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1984#64) (leBytes64 (BitVec.ofNat 64 uc.es.length))) with [h1984] as u1984
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1992#64) (leBytes64 (BitVec.ofNat 64 up.capCt1))) with [h1992] as u1992
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 2000#64) (leBytes64 up.bufCt1)) with [h2000] as u2000
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 2008#64) ctEp16) with [hctEp] as u2008
  simp only [leBytes64_length, hctEp_len]
  have hm264 : (ptsToUninit (allocaBase 0 + 264#64) 1632 ∗
      ptsToUninit (allocaBase 0 + 1896#64) 8 ∗ ptsToUninit (allocaBase 0 + 1904#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1912#64) 8 ∗ ptsToUninit (allocaBase 0 + 1920#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1928#64) 8 ∗ ptsToUninit (allocaBase 0 + 1936#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1944#64) 8 ∗ ptsToUninit (allocaBase 0 + 1952#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1960#64) 8 ∗ ptsToUninit (allocaBase 0 + 1968#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1976#64) 8 ∗ ptsToUninit (allocaBase 0 + 1984#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1992#64) 8 ∗ ptsToUninit (allocaBase 0 + 2000#64) 8 ∗
      ptsToUninit (allocaBase 0 + 2008#64) 16 ∗ ptsToUninit (allocaBase 0 + 2024#64) 288) ⊢
      ptsToUninit (allocaBase 0 + 264#64) 2048 := by
    apply Entails.of_eq; symm
    rw [uninit_off_split (allocaBase 0) 264 1632 416, uninit_off_split (allocaBase 0) 1896 8 408,
      uninit_off_split (allocaBase 0) 1904 8 400, uninit_off_split (allocaBase 0) 1912 8 392,
      uninit_off_split (allocaBase 0) 1920 8 384, uninit_off_split (allocaBase 0) 1928 8 376,
      uninit_off_split (allocaBase 0) 1936 8 368, uninit_off_split (allocaBase 0) 1944 8 360,
      uninit_off_split (allocaBase 0) 1952 8 352, uninit_off_split (allocaBase 0) 1960 8 344,
      uninit_off_split (allocaBase 0) 1968 8 336, uninit_off_split (allocaBase 0) 1976 8 328,
      uninit_off_split (allocaBase 0) 1984 8 320, uninit_off_split (allocaBase 0) 1992 8 312,
      uninit_off_split (allocaBase 0) 2000 8 304, uninit_off_split (allocaBase 0) 2008 16 288]
  iDestruct (hm264) with [ha0_264 u1896 u1904 u1912 u1920 u1928 u1936 u1944 u1952 u1960 u1968 u1976 u1984 u1992 u2000 u2008 ha0_2024] as ha0_264_all
  have hct_ep8 : leBytes64 (word64OfBytesLE (readSlice ctEp16 8 8) 0) = leBytes64 uc.epoch := by
    have h : readSlice ctEp16 8 8 = leBytes64 uc.epoch := by
      unfold readSlice; dsimp only [ctEp16]
      rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]), leBytes64_length, List.nil_append, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by simp)]
    rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hct_b0 : (readSlice ctEp16 0 1).headD 0#8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 := by
    rw [readSlice_append_left (by simp)]
    unfold readSlice; rw [List.drop_zero]; unfold leBytes64; rfl
  have hb248_p := ws_b248_15 u248 (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu248
  cases hrek : v.receivingEk with
  | none =>
    simp only [hrek] at hdec_r hpa_rem hsa_rem ⊢; subst hdec_r
    dsimp only [OptDecHeap]; iDestruct hdecH as %_hn
    dsimp only [spqrStatesFromPb_ir_112]; wp_br_t
    iMod (ptsTo_uninit_of_full (pbPtr + 0x88#64) (leBytes64 vecNoneNicheWord ++ src32)) with [hpbDec] as hpbDecU
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 248#64) _) with [h248] as h248u
    rw [hct_ep8, hb248_p.1, show (leBytes64 vecNoneNicheWord ++ src32).length = 40 by simp [h32]]
    iDestruct (uninit_merge2 pbPtr 0x88 40) with [hpbLo hpbDecU] as hpb176
    iDestruct (uninit_merge2 pbPtr 0xb0 48) with [hpb176 hpbHi] as hpbAll
    iDestruct (uninit_off_merge2 (allocaBase 0) 112 136 16) with [ha0_112a h248u] as hmA
    iDestruct (uninit_off_merge2 (allocaBase 0) 112 152 2048) with [hmA ha0_264_all] as ha0_112_all
    iMod (up.reclaimHeaps) with [hucH] as hdropH
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        huc_pb, hrek, hct1_ok, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [optDecPhys, optDecSlots, Nat.sub_zero] at hpa_rem hsa_rem
    iApply (arm9_err_312 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up _ pa1 sa1 hsret herr hpa_rem hsa_rem)
    iFrame!
  | some rek =>
    simp only [hrek] at hdec_r hpts576 hpa_dec hsa_dec hpa_rem hsa_rem ⊢
    rcases hdec_r with ⟨capDec, hcap63, rfl, rfl, rfl⟩
    dsimp only [spqrStatesFromPb_ir_112]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    rw [hct_b0, hct_ep8]
    iApply (arm9_b113_call deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u uc up rek capDec src32 _ pa1 sa1
      hab hsret hpb huc_pb hrek hpts576 hct1_ok h32 hcap63 hb248_p.1 hb248_p.2.1 hb248_p.2.2
      hpa_dec hsa_dec hpa_rem hsa_rem)
    iFrame!

private theorem arm9_b111_ct1 (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (w22 x20 x22 x23 : BitVec 64) (src32 : List (BitVec 8))
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (_hcapHdr63 : capHdr < 2 ^ 63) (hmid120 : mid120.length = 120) (h32 : src32.length = 32)
    (hpts576 : match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32)
    (hdec_r : match v.receivingEk with
      | none => w22 = vecNoneNicheWord
      | some _ => ∃ capDec : Nat, capDec < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capDec ∧
          x20 = word64OfBytesLE (readSlice src32 0 8) 0 ∧
          x22 = word64OfBytesLE (readSlice src32 8 8) 0 ∧
          x23 = word64OfBytesLE (readSlice src32 24 8) 0) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗
      ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      ptsTo (pbPtr + 16#64) .full mid120 ∗
      Ct1SentPBHeap m.Block u capHdr mid120 ∗
      ptsTo (pbPtr + 0x88#64) .full (leBytes64 w22 ++ src32) ∗
      ptsToUninit (pbPtr + 0xb0#64) 48 ∗
      OptDecHeap m.Block v.receivingEk w22 src32 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 111 [.i64 pbPtr, .i64 (BitVec.ofNat 64 capHdr),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))),
         .i64 w22, .i64 x20, .i64 x23, .i64 sretPtr, .i64 x22] := by
  have hab0 : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  have hmax_u : OptAuthMaxOk u.auth := by simpa [V1StateAuthMaxOk, hpb, huc_pb] using hmax
  have hph_eq : statesFromPbPhysNeed deps pb = ct1SentFromPbPhysNeed deps u + optDecPhys deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc_pb, optCallAuthPhys, ct1SentFromPbPhysNeed]; cases u.auth <;> rfl
  have hsl_eq : statesFromPbSlotsNeed deps pb = ct1SentFromPbSlotsNeed deps u + optDecSlots deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc_pb, optCallAuthSlots, ct1SentFromPbSlotsNeed]; cases u.auth <;> rfl
  iStart as [#hctx hsretU hpb0 huc0 hmid120P hucPBH hpbDec hpbHi hdecH hheap ha0 ha1]
  have hsp_a0 : ptsToUninit (allocaBase 0) 2312 =
      (ptsToUninit (allocaBase 0) 104 ∗ ptsToUninit (allocaBase 0 + 104#64) 8 ∗
        ptsToUninit (allocaBase 0 + 112#64) 1288 ∗
        ptsToUninit (allocaBase 0 + 1400#64) 8 ∗ ptsToUninit (allocaBase 0 + 1408#64) 24 ∗
        ptsToUninit (allocaBase 0 + 1432#64) 16 ∗ ptsToUninit (allocaBase 0 + 1448#64) 16 ∗
        ptsToUninit (allocaBase 0 + 1464#64) 16 ∗ ptsToUninit (allocaBase 0 + 1480#64) 16 ∗
        ptsToUninit (allocaBase 0 + 1496#64) 16 ∗ ptsToUninit (allocaBase 0 + 1512#64) 16 ∗
        ptsToUninit (allocaBase 0 + 1528#64) 368 ∗ ptsToUninit (allocaBase 0 + 1896#64) 128 ∗
        ptsToUninit (allocaBase 0 + 2024#64) 288) := by
    rw [uninit_0_split (allocaBase 0) 104 2208, uninit_off_split (allocaBase 0) 104 8 2200,
      uninit_off_split (allocaBase 0) 112 1288 912, uninit_off_split (allocaBase 0) 1400 8 904,
      uninit_off_split (allocaBase 0) 1408 24 880, uninit_off_split (allocaBase 0) 1432 16 864,
      uninit_off_split (allocaBase 0) 1448 16 848, uninit_off_split (allocaBase 0) 1464 16 832,
      uninit_off_split (allocaBase 0) 1480 16 816, uninit_off_split (allocaBase 0) 1496 16 800,
      uninit_off_split (allocaBase 0) 1512 16 784, uninit_off_split (allocaBase 0) 1528 368 416,
      uninit_off_split (allocaBase 0) 1896 128 288]
  rw [hsp_a0]; clear hsp_a0
  iDestruct ha0 as [ha0_0 [h104u [ha0_112 [h1400 [h1408u [h1432 [h1448 [h1464 [h1480 [h1496 [h1512 [ha0_1528 [h1896u ha0_2024]]]]]]]]]]]]]
  iMaterialize h1408u as ⟨%d24, %hd24, h1408⟩
  -- Step ops 0..46 (128B copy pbPtr+8..136 -> a0+1400..1528)
  iCombine hsretU hpb0 huc0 hucPBH hpbDec hpbHi hdecH hheap ha0_0 h104u ha0_112 ha0_1528 h1896u ha0_2024 ha1 as hK111
  wp_block
  have hsp111 : spqrStatesFromPb_ir_111.ops = spqrStatesFromPb_ir_111.ops.take 47 ++ spqrStatesFromPb_ir_111.ops.drop 47 :=
    (List.take_append_drop 47 _).symm
  rw [hsp111]; clear hsp111
  iApply (wpOpsG_append _ _)
  iApply (wpOps_frame_opaque); iFrame [hK111]; iIntros %K111 %hK111
  conv => arg -1; pattern (List.take 47 spqrStatesFromPb_ir_111.ops); dsimp only [spqrStatesFromPb_ir_111, List.take]
  wp_steps
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 56
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 72
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 88
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 104
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 24
  v2_load_s hmid120P, pbPtr + 16#64, mid120, 16
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 40
  v2_loadQ_s hmid120P, pbPtr + 16#64, mid120, 1
  v2_store_s h1408, allocaBase 0 + 1408#64, d24, 0
  v2_storeQ_s h1408, allocaBase 0 + 1408#64, writeSlice d24 0 _, 1
  v2_store_s h1408, allocaBase 0 + 1408#64, writeSlice (writeSlice d24 0 _) 1 _, 16
  rw [hK111]; clear hK111; iIntros hK111
  iDestruct hK111 as [[[[[[[[[[[[[[hsretU hpb0] huc0] hucPBH] hpbDec] hpbHi] hdecH] hheap] ha0_0] h104u] ha0_112] ha0_1528] h1896u] ha0_2024] ha1]
  -- Free source pbPtr+8..136 and repack UnchunkedCt1SentPBOwn at a0+1400
  iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 (BitVec.ofNat 64 capHdr))) with [huc0] as huc0u
  iMod (ptsTo_uninit_of_full (pbPtr + 16#64) mid120) with [hmid120P] as hmid120u
  rw [leBytes64_length, hmid120]
  iDestruct (uninit_merge2 pbPtr 8 8) with [hpb0 huc0u] as hpb16
  iDestruct (uninit_merge2 pbPtr 16 120) with [hpb16 hmid120u] as hpbLo
  have hb0_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))) =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (mid120.take 24) 0 1) 0) := by
    cases mid120 with
    | nil => simp at hmid120
    | cons b bs =>
      rw [show (readSlice (b :: bs) 0 1).headD 0#8 = b from rfl,
        show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, show i < 32 by omega,
        show i < 64 by omega, decide_true, Bool.true_and]
  have h1408_eq : writeSlice (writeSlice (writeSlice d24 0
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8)))]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    have hr1 : readSlice mid120 1 16 = readSlice (mid120.take 24) 1 16 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    have hr16 : readSlice mid120 16 8 = readSlice (mid120.take 24) 16 8 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    rw [hb0_eq, hr1, hr16, copy24_b1_q16_u8 d24 (mid120.take 24) hd24 (by simp [List.length_take, hmid120]),
      List.take_take]
    rfl
  rw [h1408_eq, leBytes128_word128_readSlice16 mid120 24 (by omega), leBytes128_word128_readSlice16 mid120 40 (by omega),
    leBytes128_word128_readSlice16 mid120 56 (by omega), leBytes128_word128_readSlice16 mid120 72 (by omega),
    leBytes128_word128_readSlice16 mid120 88 (by omega), leBytes128_word128_readSlice16 mid120 104 (by omega)]
  have hm_mid120 : (ptsTo (allocaBase 0 + 1408#64) .full (readSlice mid120 0 24) ∗
      ptsTo (allocaBase 0 + 1432#64) .full (readSlice mid120 24 16) ∗
      ptsTo (allocaBase 0 + 1448#64) .full (readSlice mid120 40 16) ∗
      ptsTo (allocaBase 0 + 1464#64) .full (readSlice mid120 56 16) ∗
      ptsTo (allocaBase 0 + 1480#64) .full (readSlice mid120 72 16) ∗
      ptsTo (allocaBase 0 + 1496#64) .full (readSlice mid120 88 16) ∗
      ptsTo (allocaBase 0 + 1512#64) .full (readSlice mid120 104 16)) ⊢
      ptsTo (allocaBase 0 + 1408#64) .full mid120 := by
    apply Entails.of_eq
    have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 120 := by decide) :
        (ptsTo (allocaBase 0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
          ptsTo (allocaBase 0 + BitVec.ofNat 64 o2) .full (readSlice mid120 (a1 + n1) n2)) =
          ptsTo (allocaBase 0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append mid120 a1 n1 n2 (by omega)]
    rw [mstep 1496 1512 88 16 16, mstep 1480 1496 72 16 32, mstep 1464 1480 56 16 48,
      mstep 1448 1464 40 16 64, mstep 1432 1448 24 16 80, mstep 1408 1432 0 24 96,
      show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid120)]]
  iDestruct (hm_mid120) with [h1408 h1432 h1448 h1464 h1480 h1496 h1512] as h1408_all
  have hrepack_uc : (ptsTo (allocaBase 0 + 1400#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      ptsTo (allocaBase 0 + 1408#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120) ⊢
      UnchunkedCt1SentPBOwn m.Block (allocaBase 0 + 1400#64) .full u := by
    have hr := repack_unchunkedCt1SentPB m.Block (allocaBase 0 + 1400#64) u capHdr mid120 (add_ofNat_bound hab0 (by decide))
    dsimp only [ptsToU64] at hr
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iStart as [a [b c]]; iApply (hr); iFrame!
  iDestruct (hrepack_uc) with [h1400 h1408_all hucPBH] as huc1400
  -- Call #9: Ct1Sent::from_pb(a0+1896, a0+1400)
  conv => arg -1; pattern (List.drop 47 spqrStatesFromPb_ir_111.ops); dsimp only [spqrStatesFromPb_ir_111, List.drop]
  wp_steps
  iDestruct (ct1SentFromPbV2_fnSpecAt deps hpl hct1 (allocaBase 0 + 1896#64) (allocaBase 0 + 1400#64) u physAvail slotsAvail (Or.inl hmax_u)) with [#hctx] as #hcallCt1
  wp_call
  dsimp only [ct1SentFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [h1896u huc1400 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), by omega, by omega⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hbud1, hct1Out, h1400u, hheap⟩
  iDestruct (uninit_off_merge2 (allocaBase 0) 112 1288 128) with [ha0_112 h1400u] as hmA
  iDestruct (uninit_off_merge2 (allocaBase 0) 112 1416 368) with [hmA ha0_1528] as ha0_112_1784
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic msg =>
      dsimp only [Ct1SentResultOwn]
      iDestruct hct1Out as %hfalse; exact False.elim hfalse
    | err cerr =>
      dsimp only [Ct1SentResultOwn]
      iDestruct hct1Out as ⟨%tail96, %ht96, htag, herrOwn, htailP⟩
      iDestruct (unpack_spqrErr_3u64_v2 (allocaBase 0 + 1896#64 + 8#64) cerr) with [herrOwn] as
        ⟨%w0e, %w1e, %w2e, he0, he1, he2, hwit⟩
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      wp_steps; dsimp only [spqrStatesFromPb_ir_111]
      wp_br_t
      wp_steps; dsimp only [spqrStatesFromPb_ir_225]; wp_jump
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 104#64) (leBytes64 w2e)) with [h104u] as h104u'
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1896#64) (leBytes64 vecNoneNicheWord)) with [htag] as u1896
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1904#64) (leBytes64 w0e)) with [he0] as u1904
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1912#64) (leBytes64 w1e)) with [he1] as u1912
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1920#64) (leBytes64 w2e)) with [he2] as u1920
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1928#64) tail96) with [htailP] as u1928
      iMod (ptsTo_uninit_of_full (pbPtr + 0x88#64) (leBytes64 w22 ++ src32)) with [hpbDec] as hpbDecU
      simp only [leBytes64_length, ht96.2, show (leBytes64 w22 ++ src32).length = 40 by simp [h32]]
      iDestruct (uninit_merge2 pbPtr 0x88 40) with [hpbLo hpbDecU] as hpb176
      iDestruct (uninit_merge2 pbPtr 0xb0 48) with [hpb176 hpbHi] as hpbAll
      have hm_all : (ptsToUninit (allocaBase 0) 104 ∗ ptsToUninit (allocaBase 0 + 104#64) 8 ∗
          ptsToUninit (allocaBase 0 + 112#64) 1784 ∗ ptsToUninit (allocaBase 0 + 1896#64) 8 ∗
          ptsToUninit (allocaBase 0 + 1904#64) 8 ∗ ptsToUninit (allocaBase 0 + 1912#64) 8 ∗
          ptsToUninit (allocaBase 0 + 1920#64) 8 ∗ ptsToUninit (allocaBase 0 + 1928#64) 96 ∗
          ptsToUninit (allocaBase 0 + 2024#64) 288) ⊢ ptsToUninit (allocaBase 0) 2312 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split (allocaBase 0) 104 2208, uninit_off_split (allocaBase 0) 104 8 2200,
          uninit_off_split (allocaBase 0) 112 1784 416, uninit_off_split (allocaBase 0) 1896 8 408,
          uninit_off_split (allocaBase 0) 1904 8 400, uninit_off_split (allocaBase 0) 1912 8 392,
          uninit_off_split (allocaBase 0) 1920 8 384, uninit_off_split (allocaBase 0) 1928 96 288]
      iDestruct (hm_all) with [ha0_0 h104u' ha0_112_1784 u1896 u1904 u1912 u1920 u1928 ha0_2024] as ha0_all
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err cerr) := by
        cases hrek : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_pb, hrek, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
        | some rek =>
          simp only [hrek] at hpts576
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek, hpts576, hct1_res,
            Bind.bind, Except.bind, Functor.map, Except.map]
      have hdec_err : match v.receivingEk with
          | none => w22 = vecNoneNicheWord
          | some _ => ∃ capPts : Nat, capPts < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capPts ∧
              x20 = word64OfBytesLE (readSlice src32 0 8) 0 ∧ x22 = word64OfBytesLE (readSlice src32 8 8) 0 := by
        cases hrek : v.receivingEk with
        | none => simpa [hrek] using hdec_r
        | some rek =>
          simp only [hrek] at hdec_r
          rcases hdec_r with ⟨c, hc, h1, h2, h3, _⟩; exact ⟨c, hc, h1, h2, h3⟩
      iApply (arm9_err_226 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v w22 w1e w2e x22 w0e x20 src32
        cerr pa1 sa1 hsret herr (by omega) (by omega) hdec_err)
      iFrame!
  | ok uc =>
    dsimp only [Ct1SentResultOwn]
    iDestruct (unpack_ct1SentUcOwn_v2 m (allocaBase 0 + 1896#64) uc) with [hct1Out] as
      ⟨%up, h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, h2000, h2008, h2016, hucH⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    wp_steps; dsimp only [spqrStatesFromPb_ir_111]
    wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    have hdec_b112 : match v.receivingEk with
        | none => w22 = vecNoneNicheWord
        | some rek => ∃ capDec : Nat, capDec < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capDec ∧
            x20 = word64OfBytesLE (readSlice src32 0 8) 0 ∧ x23 = word64OfBytesLE (readSlice src32 24 8) 0 := by
      cases hrek : v.receivingEk with
      | none => simpa [hrek] using hdec_r
      | some rek =>
        simp only [hrek] at hdec_r
        rcases hdec_r with ⟨c, hc, h1, h2, _, h4⟩; exact ⟨c, hc, h1, h2, h4⟩
    iApply (arm9_b112_uc deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v u uc up w22 x20 x23 src32 pa1 sa1
      hab hsret hpb huc_pb hct1_res h32 hpts576 hdec_b112 (by omega) (by omega) (by omega) (by omega))
    iFrame!

/-- Exported V2 Arm 9 (`Ct1Acknowledged`, `B21`): 42 blocks on `spqrStatesFromPbIR`. -/
theorem wp_arm9_ct1Acknowledged (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt1AcknowledgedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xb0#64) 48 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 21 [.i64 pbPtr, .i64 sretPtr] := by
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  iDestruct hchunk as [%hch_bnd [hucPB hdecPB]]
  -- Unpack OptPolyDecoderPBOwn at pbPtr + 0x88 (40B)
  have hdec_u : OptPolyDecoderPBOwn m.Block (pbPtr + 8#64 + 0x80#64) .full v.receivingEk ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src32 : List (BitVec 8),
        ⌜(pbPtr + 0x88#64).toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗
        ptsTo (pbPtr + 0x88#64) .full (leBytes64 w22) ∗ ptsTo (pbPtr + 0x90#64) .full src32 ∗
        OptDecHeap m.Block v.receivingEk w22 src32 := by
    have h := unpack_optPolyDecPB m.Block (pbPtr + 8#64 + 0x80#64) v.receivingEk
    dsimp only [ptsToU64] at h
    rw [show pbPtr + 8#64 + 0x80#64 = pbPtr + 0x88#64 by rw [BitVec.add_assoc]; rfl] at *
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  iDestruct (hdec_u) with [hdecPB] as ⟨%w22, %src32, %hdec_p, hdec0, hdec32, hdecH⟩
  obtain ⟨_, h32⟩ := hdec_p
  set pb40 := leBytes64 w22 ++ src32
  have hpb40_len : pb40.length = 40 := by simp [pb40, h32]
  have hm_pb40 : (ptsTo (pbPtr + 0x88#64) .full (leBytes64 w22) ∗ ptsTo (pbPtr + 0x90#64) .full src32) =
      ptsTo (pbPtr + 0x88#64) .full pb40 := by
    symm; rw [ptsTo_append (by simp [h32]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine hdec0 hdec32 as hpbDec; rw [hm_pb40]
  -- Unpack OptUnchunkedCt1SentPBOwn at pbPtr + 8 (128B) uniformly for none/some
  have huc_u : OptUnchunkedCt1SentPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ ucW0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜mid120.length = 120 ∧ match v.uc with
          | none => ucW0 = vecNoneNicheWord
          | some u => ∃ capHdr : Nat, capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) := by
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentPBOwn, ptsToU64]
      iStart as ⟨%tail, %ht, h0, htP⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      iExists vecNoneNicheWord; iExists tail
      iSplitL []
      · iPureIntro; exact ⟨ht.2, rfl⟩
      · iFrame!
    | some u =>
      dsimp only [OptUnchunkedCt1SentPBOwn]
      have hu := unpack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u
      dsimp only [ptsToU64] at hu
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu
      iStart as h; iDestruct (hu) with [h] as ⟨%capHdr, %mid120, %hp, h0, hm, hh⟩
      iExists (BitVec.ofNat 64 capHdr); iExists mid120
      iSplitL []
      · iPureIntro; exact ⟨hp.2.2, capHdr, hp.2.1, rfl⟩
      · iFrame!
        iExists capHdr
        iSplitL []
        · iPureIntro; exact ⟨hp.2.1, rfl⟩
        · iExact hh
  iDestruct (huc_u) with [hucPB] as ⟨%ucW0, %mid120, %huc_p, huc0, hmid120P, hucH⟩
  obtain ⟨hmid120_len, huc_r⟩ := huc_p
  -- Step B21
  iCombine hsretU hpb0 hpbHi hdecH hucH hheap ha0 ha1 as hK21
  wp_block
  iApply (wpOps_frame_opaque); iFrame [hK21]; iIntros %K21 %hK21
  dsimp only [spqrStatesFromPb_ir_21]
  wp_steps
  v2_load_s hmid120P, pbPtr + 16#64, mid120, 0
  iApply (wpOps_loadPair64_slice (dq := .full) (pbPtr + 0x88#64) pb40 0 (by omega))
  iSplit
  · v2_addr_eq
  iFrame [hpbDec]; iIntros hpbDec; wp_steps
  v2_load_s hpbDec, pbPtr + 0x88#64, pb40, 16
  v2_load_s hpbDec, pbPtr + 0x88#64, pb40, 32
  rw [hK21]; clear hK21; iIntros hK21
  iDestruct hK21 as [[[[[[[hsretU hpb0] hpbHi] hdecH] hucH] hheap] ha0] ha1]
  -- Normalize pb40 slices
  have hr_w22 : word64OfBytesLE (readSlice pb40 0 8) 0 = w22 := by
    rw [readSlice_append_left (by simp), show readSlice (leBytes64 w22) 0 8 = leBytes64 w22 by unfold readSlice; simp,
      AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr_off (k n : Nat) (hk : k + n ≤ 32) : readSlice pb40 (8 + k) n = readSlice src32 k n := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; omega), List.nil_append,
      leBytes64_length, show 8 + k - 8 = k by omega]
  rw [hr_w22, hr_off 0 8 (by decide), hr_off 8 8 (by decide), hr_off 24 8 (by decide)]
  -- Shared B110 handler (receivingEk = none OR receivingEk = some rek with ptsNeeded = 0x240)
  have hb110 : (match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32) →
      (match v.receivingEk with
        | none => w22 = vecNoneNicheWord
        | some _ => ∃ capDec : Nat, capDec < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capDec) →
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) ∗
        ptsTo (pbPtr + 0x88#64) .full pb40 ∗ ptsToUninit (pbPtr + 0xb0#64) 48 ∗
        OptDecHeap m.Block v.receivingEk w22 src32 ∗ m.Heap physAvail slotsAvail ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 110 [.i64 ucW0, .i64 pbPtr,
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))),
         .i64 w22, .i64 sretPtr,
         .i64 (word64OfBytesLE (readSlice src32 8 8) 0),
         .i64 (word64OfBytesLE (readSlice src32 0 8) 0),
         .i64 (word64OfBytesLE (readSlice src32 24 8) 0)] := by
    intro hpts576 hdec_w22
    iStart as [#hctx hsretU hpb0 huc0 hmid120P hucH hpbDec hpbHi hdecH hheap ha0 ha1]
    cases huc_c : v.uc with
    | none =>
      simp only [huc_c] at huc_r ⊢; subst huc_r
      wp_steps; dsimp only [spqrStatesFromPb_ir_110]; wp_br_t
      wp_steps; dsimp only [spqrStatesFromPb_ir_182]; wp_jump
      iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 vecNoneNicheWord)) with [huc0] as huc0u
      iMod (ptsTo_uninit_of_full (pbPtr + 16#64) mid120) with [hmid120P] as hmid120u
      iMod (ptsTo_uninit_of_full (pbPtr + 0x88#64) pb40) with [hpbDec] as hpbDecU
      rw [leBytes64_length, hmid120_len, hpb40_len]
      iDestruct (uninit_merge2 pbPtr 8 8) with [hpb0 huc0u] as h16
      iDestruct (uninit_merge2 pbPtr 16 120) with [h16 hmid120u] as h136
      iDestruct (uninit_merge2 pbPtr 0x88 40) with [h136 hpbDecU] as h176
      iDestruct (uninit_merge2 pbPtr 0xb0 48) with [h176 hpbHi] as hpbAll
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        cases hrek : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_c, hrek, Bind.bind, Except.bind, Functor.map, Except.map]
        | some rek =>
          simp only [hrek] at hpts576
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_c, hrek, hpts576,
            Bind.bind, Except.bind, Functor.map, Except.map]
      have hdec_err : match v.receivingEk with
          | none => w22 = vecNoneNicheWord
          | some _ => ∃ capPts : Nat, capPts < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capPts ∧
              word64OfBytesLE (readSlice src32 0 8) 0 = word64OfBytesLE (readSlice src32 0 8) 0 ∧
              word64OfBytesLE (readSlice src32 8 8) 0 = word64OfBytesLE (readSlice src32 8 8) 0 := by
        cases hrek : v.receivingEk with
        | none => simpa [hrek] using hdec_w22
        | some rek =>
          simp only [hrek] at hdec_w22
          rcases hdec_w22 with ⟨c, hc, hw⟩; exact ⟨c, hc, hw, rfl, rfl⟩
      iApply (arm9_err_226 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v w22 _ _ _ 0#64 _ src32
        .stateDecode physAvail slotsAvail hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _) hdec_err)
      iFrame!; iApply (spqrErrWitness_stateDecode _ _); iPureIntro
    | some u =>
      simp only [huc_c] at huc_r ⊢
      rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
      iDestruct hucH as ⟨%capHdr', %heqC, hucPBH⟩
      have hceq : capHdr = capHdr' := by
        have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq
      wp_steps; dsimp only [spqrStatesFromPb_ir_110]
      wp_br_false (addPState_eq_false_of_lt63 hcapHdr63)
      have hdec_r : match v.receivingEk with
          | none => w22 = vecNoneNicheWord
          | some rek => ∃ capDec : Nat, capDec < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 capDec ∧
              word64OfBytesLE (readSlice src32 0 8) 0 = word64OfBytesLE (readSlice src32 0 8) 0 ∧
              word64OfBytesLE (readSlice src32 8 8) 0 = word64OfBytesLE (readSlice src32 8 8) 0 ∧
              word64OfBytesLE (readSlice src32 24 8) 0 = word64OfBytesLE (readSlice src32 24 8) 0 := by
        cases hrek : v.receivingEk with
        | none => simpa [hrek] using hdec_w22
        | some rek =>
          simp only [hrek] at hdec_w22
          rcases hdec_w22 with ⟨c, hc, hw⟩; exact ⟨c, hc, hw, rfl, rfl, rfl⟩
      iApply (arm9_b111_ct1 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail v hpl hct1 u capHdr mid120
        w22 _ _ _ src32 hab hsret hpb huc_c hmax hphys hslots hcapHdr63 hmid120_len h32 hpts576 hdec_r)
      iFrame!
  -- Branch on v.receivingEk at end of B21
  cases hrek : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hw22_none; subst hw22_none
    dsimp only [spqrStatesFromPb_ir_21]; wp_br_t
    iApply (hb110 (by simp [hrek]) (by simp [hrek]))
    simp only [hrek, OptDecHeap]; iFrame!
  | some rek =>
    iDestruct (optDec_some_pure m.Block rek w22 src32) with [hdecH] as [%hpure hdecH]
    rcases hpure with ⟨capDec, hcap63, rfl, hpn_eq⟩
    dsimp only [spqrStatesFromPb_ir_21]
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    -- Step B22: load.W32 (pbPtr + 8 + 0x98 = pbPtr + 0xa0) = rek.ptsNeeded
    iCombine hsretU hpb0 huc0 hmid120P hucH hpbHi hdecH hheap ha0 ha1 as hK22
    wp_block
    iApply (wpOps_frame_opaque); iFrame [hK22]; iIntros %K22 %hK22
    dsimp only [spqrStatesFromPb_ir_22]
    wp_steps
    v2_load_s hpbDec, pbPtr + 0x88#64, pb40, 24
    rw [hK22]; clear hK22; iIntros hK22
    iDestruct hK22 as [[[[[[[[[hsretU hpb0] huc0] hmid120P] hucH] hpbHi] hdecH] hheap] ha0] ha1]
    rw [hr_off 16 4 (by decide), hpn_eq]
    by_cases h576 : rek.ptsNeeded = 0x240#32
    · have hbr_eq : Arm64.ConditionHolds .EQ (AtomSep.subPState rek.ptsNeeded 0x240#32) = true := by
        rw [h576]; decide
      dsimp only [spqrStatesFromPb_ir_22]; wp_br_true hbr_eq
      iApply (hb110 (by simp [hrek, h576]) (by simp only [hrek]; exact ⟨capDec, hcap63, rfl⟩))
      simp only [hrek]; iFrame!
    · dsimp only [spqrStatesFromPb_ir_22]
      wp_br_false (subPState32_eq_false h576)
      have h576_nat : rek.ptsNeeded.toNat ≠ 576 := by
        intro h; exact h576 (by apply BitVec.eq_of_toNat_eq; exact h)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
          CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hrek, h576_nat,
          Bind.bind, Except.bind, Functor.map, Except.map]
      -- Unpack OptDecHeap for B227 drop and release pbPtr+0x88..0xb0 (40B)
      dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
      iDestruct hdecH as ⟨%cap0, %hc0, %buf0, %hbuf0, hnv⟩
      obtain ⟨_, hcap_eq⟩ := hc0
      obtain ⟨_, ht25⟩ := hbuf0
      have hceq : capDec = cap0 := by
        have h1 := congrArg BitVec.toNat hcap_eq; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq
      have hsrc32_parts : src32.take 16 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 rek.pts.length) := by
        have h1 : src32.take 16 = (src32.take 25).take 16 := by simp [List.take_take]
        have hrest : src32.take 25 = (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 rek.pts.length)) ++
            (leBytes32 rek.ptsNeeded ++ (leBytes32 rek.polys ++ [if rek.isComplete = true then 1#8 else 0#8])) := by
          simpa [List.append_assoc] using ht25
        rw [h1, hrest, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      iMod (ptsTo_uninit_of_full (pbPtr + 0x88#64) pb40) with [hpbDec] as hpbDecU
      rw [hpb40_len]
      iDestruct (uninit_off_merge2 pbPtr 0x88 40 48) with [hpbDecU hpbHi] as hpbHi88
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at huc_r ⊢; subst huc_r
        wp_steps; dsimp only [spqrStatesFromPb_ir_23]; wp_br_t
        wp_steps; dsimp only [spqrStatesFromPb_ir_195]; wp_jump
        iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 vecNoneNicheWord)) with [huc0] as huc0u
        iMod (ptsTo_uninit_of_full (pbPtr + 16#64) mid120) with [hmid120P] as hmid120u
        rw [leBytes64_length, hmid120_len]
        iDestruct (uninit_merge2 pbPtr 8 8) with [hpb0 huc0u] as h16
        iDestruct (uninit_merge2 pbPtr 16 120) with [h16 hmid120u] as h136
        iDestruct (uninit_merge2 pbPtr 0x88 88) with [h136 hpbHi88] as hpbAll
        have hx20_eq : word64OfBytesLE (readSlice src32 0 8) 0 = buf0 := by
          have h : readSlice src32 0 8 = leBytes64 buf0 := by
            unfold readSlice; rw [List.drop_zero, show src32.take 8 = (src32.take 16).take 8 by simp [List.take_take],
              hsrc32_parts, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
        have hx22_eq : word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 rek.pts.length := by
          have h : readSlice src32 8 8 = leBytes64 (BitVec.ofNat 64 rek.pts.length) := by
            unfold readSlice; rw [show (src32.drop 8).take 8 = (src32.take 16).drop 8 by rw [List.drop_take],
              hsrc32_parts, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
          rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
        rw [hx20_eq, hx22_eq, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm9_drop_pts_227 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2#64 _ _ .msgDecode
          rek.pts capDec buf0 physAvail slotsAvail hsret herr (Nat.sub_le _ _) (Nat.sub_le _ _))
        iFrame!; iApply (spqrErrWitness_msgDecode _ _); iPureIntro
      | some u =>
        simp only [huc_c] at huc_r ⊢
        rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
        iDestruct hucH as ⟨%capHdr', %heqC, hucPBH⟩
        have hceq : capHdr = capHdr' := by
          have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
        subst hceq
        wp_steps; dsimp only [spqrStatesFromPb_ir_23]
        wp_br_false (addPState_eq_false_of_lt63 hcapHdr63)
        -- Repack UnchunkedCt1SentPBOwn -> UnchunkedCt1SentEkReceivedPBOwn for call #8 (dropPbCt1Ek)
        have hrepack_pb : (ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
            ptsTo (pbPtr + 16#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120) ⊢
            ProtoPBDefs.UnchunkedCt1SentEkReceivedPBOwn m.Block (pbPtr + 8#64) .full
              { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } := by
          rw [← unchunkedCt1SentPB_eq_ct1SentEkRecvPB]
          have hr := repack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u capHdr mid120 (by omega)
          dsimp only [ptsToU64] at hr
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
          iStart as [a [b c]]; iApply (hr); iFrame!
        iDestruct (hrepack_pb) with [huc0 hmid120P hucPBH] as hdropPB
        wp_steps
        iDestruct (dropPbCt1EkV2_fnSpecAt deps (pbPtr + 8#64)
          { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } physAvail slotsAvail) with [#hctx] as #hdropCall
        wp_call
        dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, AbiVal.as64]
        iSplitL [hdropPB hheap]
        · iSplitL []
          · iPureIntro; exact ⟨rfl, by omega⟩
          · iFrame!
        iIntros ⟨%pa1, %hpa1, hucU, hheap⟩
        wp_steps; dsimp only [spqrStatesFromPb_ir_24]; wp_jump
        iDestruct (uninit_merge2 pbPtr 8 128) with [hpb0 hucU] as h136
        iDestruct (uninit_merge2 pbPtr 0x88 88) with [h136 hpbHi88] as hpbAll
        have hx20_eq : word64OfBytesLE (readSlice src32 0 8) 0 = buf0 := by
          have h : readSlice src32 0 8 = leBytes64 buf0 := by
            unfold readSlice; rw [List.drop_zero, show src32.take 8 = (src32.take 16).take 8 by simp [List.take_take],
              hsrc32_parts, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
        have hx22_eq : word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 rek.pts.length := by
          have h : readSlice src32 8 8 = leBytes64 (BitVec.ofNat 64 rek.pts.length) := by
            unfold readSlice; rw [show (src32.drop 8).take 8 = (src32.take 16).drop 8 by rw [List.drop_take],
              hsrc32_parts, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
          rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
        rw [hx20_eq, hx22_eq, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm9_drop_pts_227 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2#64 _ _ .msgDecode
          rek.pts capDec buf0 pa1 slotsAvail hsret herr (by omega) (Nat.sub_le _ _))
        iFrame!; iApply (spqrErrWitness_msgDecode _ _); iPureIntro

end Arm9

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2
