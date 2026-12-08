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
# SPQR v1.6.0 `States::from_pb` V2 Entry Dispatch & Group 1 Arms (`Arm 0`, `Arm 3`, `Arm 10`)

Proves the V2 entry dispatch (`B0`, `B1`, `B2` jump-table `.switch`), Arm 0 (`KeysUnsampled`, `B3`),
Arm 3 (`Ct1Received`, `B36`), and Arm 10 (`Ct2Sampled`, `B73`) on `spqrStatesFromPbIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1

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
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (Val AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolynomialEncoder ProtoAuthenticator Authenticator
  V1State States spqrPolyApi spqrAuthApi encoderFromPbStateDecode pbToProtoPolyEncoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Generated.Spqr (
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn ProtoAuthenticatorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  ChunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  ChunkedCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  ChunkedCt2SampledPBOwn OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
  polyEncoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt1ReceivedOwn ChunkedCt2SampledOwn EkSentCt1ReceivedResultOwn PolyEncoderFromPbOutOwn
  StatesOwn StatesResultOwn UnchunkedCt2SentOwn UnchunkedEkSentCt1ReceivedOwn
  UnchunkedKeysUnsampledOwn polyErrTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap ProtoPolyEncHeap polyEncTag32 polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbJtAtom ekSentCt1RecvFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx
  SpqrStatesFromPbDeps V1StateAuthMaxOk OptAuthMaxOk
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots optInlineAuthPhys
  optInlineAuthSlots pack_spqrErr_3u64 spqrErrWitness_stateDecode statesFromPbPhysNeed
  statesFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_040 pack_tail_1d0 pack_tail_200 pack_polyEncoder_at_008
  sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec
  reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reclaim_ite_buf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  polyEncTag64_ne_two polyEncTag64_trunc32 ofNat64_ne_nicheMinus2
  enc392_sretBytes_eq leBytes32_zext8_slice1 leBytes32_zext32_getD0 byte_getD_readSlice1
  u64_reassemble_0680 OptEncHeap ByteVecHeap OptProtoAuthHeap
  unpack_optPolyEncPB repack_optPolyEnc_some repack_optPolyEnc_some_of_cap
  unpack_byteVecOwn unpack_byteVecOwn24 repack_byteVecOwn
  unpack_optProtoAuth repack_optProtoAuth polyEncOut_err_to_uninit
  split_s770_enc392 bupd_sep bupd_uninit_pts merge_pts_off
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  ofNat64_xor_msb_ge_11
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  EkSentUcParts SWP V2OkStageGaps V2OkStageOwn V2SretWritten addPState_eq_iff addPState_ne_iff
  allocV2Spec allocV2_fnSpecAt alloca1_sub8_eq bv64_add_eq_of_eq deallocV2Spec deallocV2_fnSpecAt
  dropGlueV2Spec dropProtoPolyEncV2_fnSpecAt ekSentCt1RecvFromPbV2Spec
  ekSentCt1RecvFromPbV2_fnSpecAt leBytes128_length leBytes32_length list_headD_eq_getD0
  memcpyV2Spec memcpyV2_fnSpecAt mkOk429Regs nat_eq_zero_of_ofNat64_beq pack_ek48_copy_v2
  pack_stateDecode_1byte pack_stateDecode_3u64 polyEncFromPbV2Spec polyEncFromPbV2_fnSpecAt
  ptsTo_bytes8_eq_u64 shimV2Spec shimV2_fnSpecAt split_1400_copy_v2 split_a0_240_stage
  split_alloca0_okStage statesFromPbJt_entry statesFromPbV2Cfg statesFromPbV2Post
  statesFromPbV2TailPost subPState_ne_iff uninit_0_split uninit_merge2 uninit_off_merge2
  uninit_off_split unpack_ekSentUcOwn_v2 unpack_spqrErr_3u64_v2 v2_enc392_stage_finish
  v2_enc392_stage_finish_L v2_x28_eq_v1_x28 wpOps_frame_opaque wpOps_loadPair64_pair
  wpOps_loadQ_slice wpOps_load_slice wpOps_run_opaque wpOps_storeQ_slice wpOps_store_slice
  wp_err_443 wp_ok_429 writeSlice_length_eq ws_copy24_overlap zext32_trunc8 zext64_1_32
  zext64_zext32_8
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPbMachCFG
  spqrStatesFromPb_ir_0 spqrStatesFromPb_ir_1 spqrStatesFromPb_ir_2
  spqrStatesFromPb_ir_3 spqrStatesFromPb_ir_4 spqrStatesFromPb_ir_5
  spqrStatesFromPb_ir_6 spqrStatesFromPb_ir_7 spqrStatesFromPb_ir_86
  spqrStatesFromPb_ir_87 spqrStatesFromPb_ir_236 spqrStatesFromPb_ir_237
  spqrStatesFromPb_ir_238 spqrStatesFromPb_ir_239 spqrStatesFromPb_ir_244
  spqrStatesFromPb_ir_245 spqrStatesFromPb_ir_246 spqrStatesFromPb_ir_247
  spqrStatesFromPb_ir_248 spqrStatesFromPb_ir_249 spqrStatesFromPb_ir_250
  spqrStatesFromPb_ir_36 spqrStatesFromPb_ir_37 spqrStatesFromPb_ir_38
  spqrStatesFromPb_ir_39 spqrStatesFromPb_ir_40 spqrStatesFromPb_ir_41
  spqrStatesFromPb_ir_42 spqrStatesFromPb_ir_43
  spqrStatesFromPb_ir_155 spqrStatesFromPb_ir_156 spqrStatesFromPb_ir_157
  spqrStatesFromPb_ir_214 spqrStatesFromPb_ir_215 spqrStatesFromPb_ir_216
  spqrStatesFromPb_ir_217 spqrStatesFromPb_ir_218 spqrStatesFromPb_ir_219
  spqrStatesFromPb_ir_220 spqrStatesFromPb_ir_221 spqrStatesFromPb_ir_222
  spqrStatesFromPb_ir_223 spqrStatesFromPb_ir_224
  spqrStatesFromPb_ir_73 spqrStatesFromPb_ir_74 spqrStatesFromPb_ir_75
  spqrStatesFromPb_ir_76 spqrStatesFromPb_ir_77 spqrStatesFromPb_ir_88
  spqrStatesFromPb_ir_89 spqrStatesFromPb_ir_90 spqrStatesFromPb_ir_240
  spqrStatesFromPb_ir_241 spqrStatesFromPb_ir_242 spqrStatesFromPb_ir_243
  spqrStatesFromPb_ir_251 spqrStatesFromPb_ir_252 spqrStatesFromPb_ir_253
  spqrStatesFromPb_ir_254 spqrStatesFromPb_ir_255 spqrStatesFromPb_ir_256
  spqrStatesFromPb_ir_257 spqrStatesFromPb_ir_258 spqrStatesFromPb_ir_259
  spqrStatesFromPb_ir_260 spqrStatesFromPb_ir_261 spqrStatesFromPb_ir_262
  spqrStatesFromPb_ir_340 spqrStatesFromPb_ir_341 spqrStatesFromPb_ir_342
  spqrStatesFromPb_ir_343 spqrStatesFromPb_ir_348 spqrStatesFromPb_ir_349
)

/-! ### Local V2 Slice-Step Macros -/

/-- Local V2 tactic macro loading a `64`-bit scalar slice via `wpOps_load_slice`. -/
local macro "v2_load_d " h:ident "," base:term "," bs:term "," off:term "," hlen:ident : tactic =>
  `(tactic| (
    iApply (wpOps_load_slice (dq := .full) ($base) ($bs) ($off) (by rw [$hlen:ident]; try decide))
    iSplit
    focus v2_addr_eq
    iFrame [$h:ident]
    iIntros $h:ident
    wp_steps))

local macro "v2_loadQ_d " h:ident "," base:term "," bs:term "," off:term "," hlen:ident : tactic =>
  `(tactic| (
    iApply (wpOps_loadQ_slice (dq := .full) ($base) ($bs) ($off) (by rw [$hlen:ident]; try decide))
    iSplit
    focus v2_addr_eq
    iFrame [$h:ident]
    iIntros $h:ident
    wp_steps))

local macro "v2_store_d " h:ident "," base:term "," bs:term "," off:term "," hlen:ident : tactic =>
  `(tactic| (
    iApply (wpOps_store_slice ($base) ($bs) ($off) (by rw [$hlen:ident]; try decide))
    iSplit
    focus v2_addr_eq
    iFrame [$h:ident]
    iIntros $h:ident
    wp_steps))

local macro "v2_storeQ_d " h:ident "," base:term "," bs:term "," off:term "," hlen:ident : tactic =>
  `(tactic| (
    iApply (wpOps_storeQ_slice ($base) ($bs) ($off) (by rw [$hlen:ident]; try decide))
    iSplit
    focus v2_addr_eq
    iFrame [$h:ident]
    iIntros $h:ident
    wp_steps))

/-! ## 1. Entry Dispatch (`B0`, `B1`, `B2`) -/

private theorem csel_cc_ge11 (w : BitVec 64) (hge : 11 ≤ w.toNat) :
    Arm64.ConditionHolds .CC (AtomSep.subPState w 11#64) = false := by
  rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not]
  exact Nat.not_lt.mpr hge

private theorem statesFromPbV2Cfg_symAddr_14 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) :
    (statesFromPbV2Cfg deps).symAddr 14 =
      pl.atomAddr spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId := by
  dsimp only [statesFromPbV2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrStatesFromPbMachCFG]
  simp

/-- Entry `pb.innerState = none` branch: `B0 -> B1 -> B443 -> B444`. -/
theorem wp_entry_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = none)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
    simp [States.from_pb, hpb]
  dsimp only [V1StatePBOwn]
  rw [hpb]
  dsimp only [ptsToU64]
  iStart as [#hctx hsretU hpbOwn hheap ha0 ha1]
  iDestruct hpbOwn as ⟨%tail216, %hpbP, hpb0, hpb8⟩
  obtain ⟨_, htl216⟩ := hpbP
  wp_steps
  dsimp only [spqrStatesFromPb_ir_0]
  wp_branch hbr
  · exfalso
    revert hbr; decide
  · clear hbr
    have hsplit : ptsToUninit sretPtr 0x3a0 ⊢
        ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
        ptsToUninit (sretPtr + 9#64) 23 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380 := by
      rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 0x397) (by decide),
        show (sretPtr + 8#64) + 1#64 = sretPtr + 9#64 by bv_omega,
        ptsToUninit_add (addr := sretPtr + 9#64) (m := 23) (n := 0x380) (by decide),
        show (sretPtr + 9#64) + 23#64 = sretPtr + 0x20#64 by bv_omega]
      exact Entails.rfl
    iDestruct (hsplit) with [hsretU] as [hs0 [hs8 [hs9 hsTail]]]
    iMaterialize hs9 as ⟨%tail23, %ht23, hs9⟩
    wp_steps
    dsimp only [spqrStatesFromPb_ir_1]
    wp_jump
    have hpack := pack_stateDecode_1byte (sretPtr + 8#64) tail23
      (add_ofNat_bound hsret (by decide)) ht23
    rw [show (sretPtr + 8#64) + 1#64 = sretPtr + 9#64 by bv_omega] at hpack
    iDestruct (hpack) with [hs8 hs9] as herrOwn
    iMod (ptsTo_uninit_of_full pbPtr (leBytes64 nicheMinus2Word)) with [hpb0] as hpb0u
    iMod (by simpa [htl216] using ptsTo_uninit_of_full (pbPtr + 8#64) tail216) with [hpb8] as hpb8u
    have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 216) ⊢ ptsToUninit pbPtr 0xe0 := by
      rw [← ptsToUninit_add (addr := pbPtr) (m := 8) (n := 216) (by decide)]
      exact Entails.rfl
    iDestruct (hmpb) with [hpb0u hpb8u] as hpbU
    iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb .stateDecode physAvail slotsAvail
      physAvail slotsAvail hsret herr (by omega) (by omega))
    iFrame!

/-- Step `B0 -> B2` whenever `tagW ≠ nicheMinus2Word`, preserving `ptsToU64 pbPtr .full tagW`. -/
private theorem wp_entry_b0_to_b2 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr tagW : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hne2 : tagW ≠ nicheMinus2Word)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full tagW ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2 [.i64 tagW, .i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 x2, .v128 v3,
           .i64 x4, .i64 x5, .i64 x3, .i64 x6, .v128 v4]) :
    (ctx ∗ ptsToU64 pbPtr .full tagW ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  dsimp only [ptsToU64]
  iStart as [#hctx hpb0 hR]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_0]
  wp_branch hbr
  · clear hbr
    iApply (hnext)
    dsimp only [ptsToU64]
    iFrame!
  · exfalso
    have hadd : tagW + 2#64 = 0#64 := by
      have hne : ¬ (Arm64.ConditionHolds .NE (AtomSep.addPState tagW 2#64) = true) := by
        simpa using hbr
      rw [addPState_ne_iff] at hne
      exact Classical.not_not.mp hne
    apply hne2
    have : tagW = -2#64 := by bv_omega
    exact this

/-- Target block ID for each of the 9 two-argument tagged arms (`k ∈ {1,2,3,4,5,6,8,9,10}`). -/
@[expose] def tagged2ArgBlock : Nat → Nat
  | 1 => 49
  | 2 => 25
  | 3 => 36
  | 4 => 8
  | 5 => 56
  | 6 => 63
  | 8 => 78
  | 9 => 21
  | 10 => 73
  | _ => 3

/-- Dispatch `B0 -> B2 -> B3` for Arm 0 (`KeysUnsampled`, `tagW = 0x8000000000000000#64`). -/
theorem wp_entry_arm0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hnext : ∀ u1 u2 : BitVec 64,
      (ctx ∗ ptsToU64 pbPtr .full 0x8000000000000000#64 ∗ R) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 3 [.i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 pbPtr, .i64 x2, .v128 v3,
             .i64 x4, .i64 x5, .i64 u1, .i64 u2, .i64 x3, .i64 x6, .v128 v4]) :
    (ctx ∗ ptsToU64 pbPtr .full 0x8000000000000000#64 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr 0x8000000000000000#64
    x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail (by decide) ?_
  iStart as [#hctx hpb0 hR]
  have hjt0 := statesFromPbJt_entry hro 0 (by decide)
  rw [show BitVec.ofNat 64 (2 * 0) = 0#64 by rfl, BitVec.add_zero] at hjt0
  iDestruct (hjt0) with [#hctx] as #hjt
  wp_steps
  have hidx0 : (if Arm64.ConditionHolds .CC (AtomSep.subPState (0x8000000000000000#64 ^^^ 0x8000000000000000#64) 11#64) = true then
      0x8000000000000000#64 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) <<< 1 = 0#64 := by decide
  simp only [hidx0, BitVec.add_zero, statesFromPbV2Cfg_symAddr_14 deps]
  wp_steps
  have hjv0 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * 0) 2) 0)) = 0#64 := by decide
  rw [hjv0]
  dsimp only [spqrStatesFromPb_ir_2]
  wp_switch
  · intros; dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext _ _); iFrame!
  all_goals (intros; exfalso; simp_all)

/-- Dispatch `B0 -> B2 -> tagged2ArgBlock k` for any 2-argument tagged arm `k ∈ {1,2,3,4,5,6,8,9,10}`. -/
theorem wp_entry_tagged_2arg {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ R) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        (tagged2ArgBlock k) [.i64 pbPtr, .i64 sretPtr]
        (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
    (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  have go (k' : Nat) (v : BitVec 64)
      (hbl : 2 * k' + 2 ≤ statesFromPbJtAtom.bytes.length)
      (hne : 0x8000000000000000#64 + BitVec.ofNat 64 k' ≠ nicheMinus2Word)
      (hidx : (if Arm64.ConditionHolds .CC (AtomSep.subPState ((0x8000000000000000#64 + BitVec.ofNat 64 k') ^^^ 0x8000000000000000#64) 11#64) = true then
          (0x8000000000000000#64 + BitVec.ofNat 64 k') ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) <<< 1 = BitVec.ofNat 64 (2 * k'))
      (hjv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * k') 2) 0)) = v)
      (hcase : (k' = 1 ∧ v = 0xed#64) ∨ (k' = 2 ∧ v = 0x57#64) ∨ (k' = 3 ∧ v = 0x85#64) ∨
        (k' = 4 ∧ v = 0x1a#64) ∨ (k' = 5 ∧ v = 0x128#64) ∨ (k' = 6 ∧ v = 0x145#64) ∨
        (k' = 8 ∧ v = 0x18f#64) ∨ (k' = 9 ∧ v = 0x47#64) ∨ (k' = 10 ∧ v = 0x16e#64))
      (hnext' : (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k') ∗ R) ⊢
        wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
          (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
          (tagged2ArgBlock k') [.i64 pbPtr, .i64 sretPtr]
          (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
      (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k') ∗ R) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
             .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
    refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr _
      x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail hne ?_
    iStart as [#hctx hpb0 hR]
    iDestruct (statesFromPbJt_entry hro k' hbl) with [#hctx] as #hjt
    have hjtLen : (readSlice statesFromPbJtAtom.bytes (2 * k') 2).length = 2 := readSlice_length hbl
    wp_steps
    simp only [hidx, statesFromPbV2Cfg_symAddr_14 deps]
    iApply (VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (dq := .discarded) (bs := readSlice statesFromPbJtAtom.bytes (2 * k') 2) hjtLen)
    iSplitL []; · iExact #hjt
    iIntros _hjt
    wp_steps
    rw [hjv]
    dsimp only [spqrStatesFromPb_ir_2]
    wp_switch
    all_goals (
      intros
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals (first
        | (dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext'); iFrame!)
        | (exfalso; simp_all)))
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact go 1 0xed#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 2 0x57#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 3 0x85#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 4 0x1a#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 5 0x128#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 6 0x145#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 8 0x18f#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 9 0x47#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 10 0x16e#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext

/-- Dispatch `B0 -> B2 -> B44` for untagged Arm 7 (`Ct1Sampled`). -/
theorem wp_entry_arm7 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr w0 : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hne2 : w0 ≠ nicheMinus2Word)
    (hge11 : 11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full w0 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 44 [.i64 pbPtr, .i64 w0, .i64 sretPtr]) :
    (ctx ∗ ptsToU64 pbPtr .full w0 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0 [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr w0
    x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail hne2 ?_
  iStart as [#hctx hpb0 hR]
  iDestruct (statesFromPbJt_entry hro 7 (by decide)) with [#hctx] as #hjt
  have hcc : Arm64.ConditionHolds .CC (AtomSep.subPState (w0 ^^^ 0x8000000000000000#64) 11#64) = false :=
    csel_cc_ge11 _ hge11
  wp_steps
  simp only [hcc, Bool.false_eq_true, ↓reduceIte,
    show BitVec.zeroExtend 64 7#32 <<< 1 = BitVec.ofNat 64 (2 * 7) by decide,
    statesFromPbV2Cfg_symAddr_14 deps]
  wp_steps
  have hjv7 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * 7) 2) 0)) = 225#64 := by decide
  dsimp only [spqrStatesFromPb_ir_2]
  wp_switch
  all_goals (
    intros
    try simp [hjv7] at *
    try (dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext); iFrame!))

/-! ## 2. Arm 0: `KeysUnsampled` (`B3`, 19 blocks) -/

private theorem wp_arm0_err_86 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr x28 : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 86 [.i64 sretPtr, .i64 x28] := by
  iStart as [hsretU hpb hheap ha0 ha1]
  have hsplit : ptsToUninit sretPtr 0x3a0 ⊢
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
      ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380 := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 0x390) (by decide),
      show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 0x380) (by decide),
      show (sretPtr + 16#64) + 16#64 = sretPtr + 0x20#64 by bv_omega]
    exact Entails.rfl
  iDestruct (hsplit) with [hsretU] as [hs0 [hs8 [hs10 hsTail]]]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_86]
  wp_jump
  wp_steps
  dsimp only [spqrStatesFromPb_ir_87]
  wp_jump
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa hsret herr hpa hsa)
  iFrame!
  iApply (pack_stateDecode_3u64 sretPtr vecNoneNicheWord x28 hsret)
  iFrame!

private theorem arm0_pack_ok_v2 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr dstRk dstMk epoch : BitVec 64) (a : ProtoAuthenticator)
    (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a) (hep : epoch = u.epoch)
    (hx20 : rb.x20 = 2#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length)
    (hx9 : rb.x9 = dstRk) (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length)
    (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length) (hx16 : rb.x16 = dstMk)
    (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length) (hx13 : rb.x13 = epoch) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }) := by
    simp [States.from_pb, hpb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
      spqrAuthApi, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs20_24 : (sretPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs8_56 : (sretPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey hs20_24
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
  have htail := pack_tail_040 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
    hs100 hs250 hs360 hs770
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn,
    UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hep,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans
    (show _ ⊢ ⌜tail.length = 864⌝ ∗
      (ptsToU64 sretPtr .full 2#64 ∗
        ((SpqrByteVecOwn m.Block (sretPtr + 8#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x20#64) .full a.macKey) ∗
          ptsToU64 (sretPtr + 0x38#64) .full u.epoch) ∗
        ptsTo (sretPtr + 0x40#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl
  refine pure_sepConj_intro_left ⟨hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact pure_sepConj_intro_left hs8_56
    (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private theorem arm0_b249 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr bufMk dstRk dstMk : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (physAvail slotsAvail pa sa : Nat)
    (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 : BitVec 64) (gv3 gv4 : BitVec 128)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_len63 : a.rootKey.length < 2 ^ 63)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (allocaBase 0) 224 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗
      ptsTo (allocaBase 1) .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
    SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 249 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
           .i64 sretPtr, .i64 g1, .i64 g2, .i64 g3, .i64 g4, .v128 gv3, .i64 dstMk,
           .i64 u.epoch, .i64 g5, .i64 g6, .i64 g7, .i64 g8, .i64 g9, .i64 g10,
           .i64 g11, .i64 g12, .i64 g13, .i64 g14, .v128 gv4] := by
  iStart as [#hctx hsretU ha0a ha0_224 ha0b ha1m hcrk hcmk hpbU hheap]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_249]
  wp_branch hdead
  · exfalso
    have h1 : BitVec.ofNat 64 a.rootKey.length + 1#64 = 0#64 := (addPState_eq_iff _ _).mp hdead
    exact ofNat64_ne_nicheMinus1 hrk_len63 (by bv_omega)
  · clear hdead
    wp_steps
    dsimp only [spqrStatesFromPb_ir_250]
    wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) (leBytes64 dstRk)) with [ha0_224] as ha0_224u
    have ha0m : (ptsToUninit (allocaBase 0) 224 ∗ ptsToUninit (allocaBase 0 + 224#64) 8 ∗
        ptsToUninit (allocaBase 0 + 232#64) 2080) ⊢ ptsToUninit (allocaBase 0) 2312 := by
      rw [ptsToUninit_add (addr := allocaBase 0) (m := 224) (n := 2088) (by decide),
        ptsToUninit_add (addr := allocaBase 0 + 224#64) (m := 8) (n := 2080) (by decide),
        show (allocaBase 0 + 224#64) + 8#64 = allocaBase 0 + 232#64 by bv_omega]
      exact Entails.rfl
    iDestruct (ha0m) with [ha0a ha0_224u ha0b] as ha0all
    iDestruct (Entails.of_eq (split_alloca0_okStage (allocaBase 0))) with [ha0all] as
      [hgaps [hu94 [hua8 [hubc [huc0 [hud8 [huf0 [hu100 [hu250 [hu360 hu770]]]]]]]]]]
    iMaterialize hu94 as ⟨%b94, %hb94, hb94p⟩
    iMaterialize hua8 as ⟨%ba8, %hba8, hba8p⟩
    iMaterialize hubc as ⟨%bbc, %hbbc, hbbcp⟩
    iMaterialize huc0 as ⟨%bc0, %hbc0, hbc0p⟩
    iMaterialize hud8 as ⟨%bd8, %hbd8, hbd8p⟩
    iMaterialize huf0 as ⟨%bf0, %hbf0, hbf0p⟩
    iMaterialize hu100 as ⟨%s100, %hs100, hs100p⟩
    iMaterialize hu250 as ⟨%s250, %hs250, hs250p⟩
    iMaterialize hu360 as ⟨%s360, %hs360, hs360p⟩
    iMaterialize hu770 as ⟨%s770, %hs770, hs770p⟩
    have ha8eq : ba8 = leBytes64 (word64OfBytesLE ba8 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hc0eq : bc0 = leBytes64 (word64OfBytesLE bc0 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hd8eq : bd8 = leBytes64 (word64OfBytesLE bd8 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hf0eq : bf0 = leBytes64 (word64OfBytesLE bf0 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    rw [ha8eq, hc0eq, hd8eq, hf0eq]
    iApply (wp_ok_429 deps allocaBase pbPtr sretPtr
      dstRk _ _ _ _ _ 2#64 (BitVec.ofNat 64 a.rootKey.length) _
      (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 a.macKey.length) dstMk
      (BitVec.ofNat 64 a.macKey.length) u.epoch _ _ _ _ _ _ _ _ _ _ _ _ _ _
      b94 (word64OfBytesLE ba8 0) bbc (word64OfBytesLE bc0 0)
      (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0)
      s100 s250 s360 s770 bufMk
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)
      pb physAvail slotsAvail pa sa hab hsret hb94 hbbc hs100 hs250 hs360 hs770 hpa hsa
      (arm0_pack_ok_v2 m sretPtr dstRk dstMk u.epoch a _
        b94 _ bbc _ _ _ s100 s250 s360 s770 bufMk pb v u
        hsret hs100 hs250 hs360 hs770 hpb huc hauth rfl
        rfl rfl rfl rfl rfl rfl rfl rfl))
    dsimp only [V2OkStageOwn]
    iFrame!

private theorem arm0_b245 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr bufRk bufMk dstRk dstMk : BitVec 64)
    (capRk capMk : Nat)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (physAvail slotsAvail pa sa : Nat)
    (g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 : BitVec 64) (gv3 gv4 : BitVec 128)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_len63 : a.rootKey.length < 2 ^ 63)
    (hrk63 : capRk < 2 ^ 63) (hrk_ne : bufRk ≠ 0#64) (_hrk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hmk63 : capMk < 2 ^ 63) (hmk_ne : bufMk ≠ 0#64) (_hmk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (allocaBase 0) 224 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗
      ptsTo (allocaBase 1) .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
      (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
    SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 245 [.i64 (BitVec.ofNat 64 capRk), .i64 (BitVec.ofNat 64 capMk), .i64 bufRk,
           .i64 dstMk, .i64 u.epoch, .i64 (BitVec.ofNat 64 a.rootKey.length),
           .i64 (BitVec.ofNat 64 a.rootKey.length),
           .i64 (BitVec.ofNat 64 a.macKey.length), .i64 sretPtr,
           .i64 g3, .i64 g4, .i64 g5, .i64 g6, .v128 gv3, .i64 u.epoch,
           .i64 g7, .i64 g8, .i64 g9, .i64 g10, .i64 g11, .i64 g12, .v128 gv4] := by
  have h247 : ∀ (f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 : BitVec 64) (fv3 fv4 : BitVec 128),
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (allocaBase 0) 224 ∗
        ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗
        ptsToUninit (allocaBase 0 + 232#64) 2080 ∗
        ptsTo (allocaBase 1) .full (leBytes64 bufMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 247 [.i64 (BitVec.ofNat 64 capMk), .i64 (BitVec.ofNat 64 a.rootKey.length),
             .i64 dstMk, .i64 u.epoch, .i64 (BitVec.ofNat 64 a.rootKey.length),
             .i64 (BitVec.ofNat 64 a.macKey.length),
             .i64 sretPtr, .i64 f3, .i64 f4, .i64 f5, .i64 f6, .v128 fv3,
             .i64 u.epoch, .i64 f7, .i64 f8, .i64 f9, .i64 f10, .i64 f11,
             .i64 f12, .i64 f13, .i64 f14, .v128 fv4] := by
    intro f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 fv3 fv4
    iStart as [#hctx hsretU ha0a ha0_224 ha0b ha1m hcrk hcmk hmkOld hpbU hheap]
    wp_steps
    dsimp only [spqrStatesFromPb_ir_247]
    wp_branch hbr
    · have hmk0 : capMk = 0 := nat_eq_zero_of_ofNat64_beq hmk63 hbr
      simp only [hmk0, ↓reduceIte]
      iApply (arm0_b249 deps allocaBase pbPtr sretPtr bufMk dstRk dstMk pb v u a physAvail slotsAvail
        pa sa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsret hpb huc hauth hrk_len63 hpa hsa)
      iFrame!
    · have hmk_nz : capMk ≠ 0 := fun h => by simp [h] at hbr
      simp only [hmk_nz, ↓reduceIte]
      iDestruct hmkOld as [hmkU hmkBlk]
      wp_steps
      rw [alloca1_sub8_eq]
      wp_steps
      iDestruct (deallocV2_fnSpecAt deps bufMk capMk pa sa) with [#hctx] as #hdealloc
      wp_call
      dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
      iSplitL [hmkU hmkBlk hheap]
      · iSplitL []
        · iPureIntro; exact ⟨rfl, hmk_ne⟩
        · iFrame!
      iIntros hheap
      wp_steps
      dsimp only [spqrStatesFromPb_ir_248]
      wp_jump
      iApply (arm0_b249 deps allocaBase pbPtr sretPtr bufMk dstRk dstMk pb v u a physAvail slotsAvail
        pa sa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsret hpb huc hauth hrk_len63 hpa hsa)
      iFrame!
  iStart as [#hctx hsretU ha0a ha0_224 ha0b ha1m hcrk hcmk hrkOld hmkOld hpbU hheap]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_245]
  wp_branch hbr
  · have hrk0 : capRk = 0 := nat_eq_zero_of_ofNat64_beq hrk63 hbr
    simp only [hrk0, ↓reduceIte]
    iApply (h247 _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    iFrame!
  · have hrk_nz : capRk ≠ 0 := fun h => by simp [h] at hbr
    simp only [hrk_nz, ↓reduceIte]
    iDestruct hrkOld as [hrkU hrkBlk]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps bufRk capRk pa sa) with [#hctx] as #hdealloc
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkU hrkBlk hheap]
    · iSplitL []
      · iPureIntro; exact ⟨rfl, hrk_ne⟩
      · iFrame!
    iIntros hheap
    wp_steps
    dsimp only [spqrStatesFromPb_ir_246]
    wp_jump
    iApply (h247 _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    iFrame!

private theorem arm0_b237 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr bufRk bufMk dstRk : BitVec 64)
    (capRk capMk : Nat)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (physAvail slotsAvail pa1 sa1 : Nat)
    (g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 : BitVec 64) (gv3 gv4 : BitVec 128)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_len63 : a.rootKey.length < 2 ^ 63)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ) (hmk_len63 : a.macKey.length < 2 ^ 63)
    (hrk63 : capRk < 2 ^ 63) (hrk_ne : bufRk ≠ 0#64) (hrk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hmk63 : capMk < 2 ^ 63) (hmk_ne : bufMk ≠ 0#64)
    (hmk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpaF : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - optAllocPhysCost a.macKey.length)
    (hsaF : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - optAllocSlotsCost a.macKey.length) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (allocaBase 0) 224 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗
      ptsTo (allocaBase 1) .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗
      (if capRk = 0 then emp else ptsToUninit bufRk capRk ∗ m.Block bufRk capRk) ∗
      (if capMk = 0 then emp else ptsTo bufMk .full a.macKey ∗
        ptsToUninit (bufMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block bufMk capMk) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1) ⊢
    SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 237 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
           .i64 (BitVec.ofNat 64 capRk), .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk),
           .i64 bufRk, .i64 sretPtr, .i64 g2, .i64 g3, .i64 g4, .i64 g5, .v128 gv3,
           .i64 u.epoch, .i64 g6, .i64 g7, .i64 g8, .i64 g9, .i64 g10, .i64 g11, .v128 gv4] := by
  iStart as [#hctx hsretU ha0a ha0_224 ha0b ha1m hcrk hrkOld hmkLive hpbU hheap]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_237]
  wp_branch hbr
  · have hmk0 : a.macKey.length = 0 := nat_eq_zero_of_ofNat64_beq hmk_len63 hbr
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.sub_zero] at hpaF hsaF
    wp_steps
    dsimp only [spqrStatesFromPb_ir_244]
    wp_jump
    rw [zext64_1_32]
    iMod (reclaim_ite_buf m bufMk a.macKey capMk hmk_le (by omega)) with [hmkLive] as hmkOld
    iApply (arm0_b245 deps allocaBase pbPtr sretPtr bufRk bufMk dstRk 1#64 capRk capMk pb v u a
      physAvail slotsAvail pa1 sa1 _ _ _ _ _ _ _ _ _ _ _ _ hab hsret hpb huc hauth hrk_len63
      hrk63 hrk_ne hrk_bnd hmk63 hmk_ne hmk_bnd hpaF hsaF)
    iFrame!
    iApply (clonedVecBuf_empty m a.macKey hmk0)
    iFrame!
  · have hmk_nz : a.macKey.length ≠ 0 := fun h => by simp [h] at hbr
    have hcapMk_nz : capMk ≠ 0 := by omega
    have hmk_toNat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_nz, ↓reduceIte] at hpa1 hsa1 hpaF hsaF
    simp only [hcapMk_nz, ↓reduceIte]
    iDestruct hmkLive as [hmkPts [hmkRem hmkBlk]]
    wp_steps
    iDestruct (shimV2_fnSpecAt deps) with [#hctx] as #hshim
    wp_call
    dsimp only [shimV2Spec, CallSpec.fn0_void]
    iSplitL []; · iPureIntro
    iIntros _hshimPost
    wp_steps
    iDestruct (allocV2_fnSpecAt deps pa1 sa1) with [#hctx] as #halloc
    wp_call
    dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    rw [zext64_1_32, hmk_toNat]
    iSplitL [hheap]
    · iSplitL []
      · iPureIntro; exact ⟨by omega, hmk_max, by decide, by change 1 ≤ _; omega, hpa1, hsa1⟩
      · iFrame!
    iIntros %dstMk [%hdstP [hdstU [hdstBlk hheap]]]
    obtain ⟨hdst_ne, _, _, hdst_bnd⟩ := hdstP
    wp_steps
    dsimp only [spqrStatesFromPb_ir_238]
    wp_branch hnull
    · exfalso; exact hdst_ne (beq_iff_eq.mp hnull)
    · clear hnull
      wp_steps
      rw [alloca1_sub8_eq]
      wp_steps
      iDestruct (memcpyV2_fnSpecAt deps .full a.macKey) with [#hctx] as #hmemcpy
      wp_call
      dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
      rw [hmk_toNat]
      iSplitL [hdstU hmkPts]
      · iSplitL []
        · iPureIntro; exact ⟨rfl, hdst_bnd, by omega⟩
        · iFrame!
      iIntros %_r1 [hdstPts [hmkPts %_r2]]
      wp_steps
      dsimp only [spqrStatesFromPb_ir_239]
      wp_jump
      have hrec := reclaim_ite_buf m bufMk a.macKey capMk hmk_le (by omega)
      simp only [hcapMk_nz, ↓reduceIte] at hrec
      iMod (hrec) with [hmkPts hmkRem hmkBlk] as hmkOld
      iApply (arm0_b245 deps allocaBase pbPtr sretPtr bufRk bufMk dstRk dstMk capRk capMk pb v u a
        physAvail slotsAvail (pa1 - mallocPhysCost a.macKey.length)
        (sa1 - mallocSlotsCost a.macKey.length) _ _ _ _ _ _ _ _ _ _ _ _ hab hsret hpb huc hauth
        hrk_len63 hrk63 hrk_ne hrk_bnd hmk63 hmk_ne hmk_bnd hpaF hsaF)
      simp only [hcapMk_nz, ↓reduceIte]
      iFrame!
      iApply (clonedVecBuf_nonempty m dstMk a.macKey hmk_nz hdst_ne hdst_bnd hmk_len63)
      iFrame!

/-- Arm 0 (`KeysUnsampled`, `B3`): full V2 proof from `B3` to `B444`. -/
theorem wp_arm0_keysUnsampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 u1 u2 : BitVec 64) (v3 v4 : BitVec 128)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (physAvail slotsAvail : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hmax : V1StateAuthMaxOk pb) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToU64 pbPtr .full 0x8000000000000000#64 ∗
      ChunkedKeysUnsampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      (∃ₛ tail : List (BitVec 8), ⌜tail.length = 160⌝ ∗ ptsTo (pbPtr + 0x40#64) .full tail) ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 3 [.i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 pbPtr, .i64 x2, .v128 v3,
           .i64 x4, .i64 x5, .i64 u1, .i64 u2, .i64 x3, .i64 x6, .v128 v4] := by
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, ptsToU64]
  iStart as [#hctx hsretU hpb0 hchunk htail hheap ha0 ha1]
  iDestruct htail as ⟨%tail160, %htl160, htail⟩
  iMod (ptsTo_uninit_of_full pbPtr (leBytes64 0x8000000000000000#64)) with [hpb0] as hpb0u
  iMod (by simpa [htl160] using ptsTo_uninit_of_full (pbPtr + 0x40#64) tail160) with [htail] as htailU
  rcases huc : v.uc with _ | u
  · dsimp only []
    iDestruct hchunk as ⟨%ucTail, %hucP, huc0, huc8⟩
    obtain ⟨_, hucTl⟩ := hucP
    wp_steps
    dsimp only [spqrStatesFromPb_ir_3]
    wp_branch hbr
    · clear hbr
      iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 nicheMinus2Word)) with [huc0] as huc0u
      iMod (by simpa [hucTl, show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega] using
        ptsTo_uninit_of_full ((pbPtr + 8#64) + 8#64) ucTail) with [huc8] as huc8u
      have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 8 ∗
          ptsToUninit (pbPtr + 16#64) 48 ∗ ptsToUninit (pbPtr + 0x40#64) 160) ⊢
          ptsToUninit pbPtr 0xe0 := by
        rw [ptsToUninit_add (addr := pbPtr) (m := 8) (n := 216) (by decide),
          ptsToUninit_add (addr := pbPtr + 8#64) (m := 8) (n := 208) (by decide),
          show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega,
          ptsToUninit_add (addr := pbPtr + 16#64) (m := 48) (n := 160) (by decide),
          show (pbPtr + 16#64) + 48#64 = pbPtr + 0x40#64 by bv_omega]
        exact Entails.rfl
      iDestruct (hmpb) with [hpb0u huc0u huc8u htailU] as hpbU
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc]
      iApply (wp_arm0_err_86 deps allocaBase pbPtr sretPtr pbPtr pb physAvail slotsAvail
        physAvail slotsAvail hsret herr (by omega) (by omega))
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [UnchunkedKeysUnsampledPBOwn, OptProtoAuthenticatorOwn]
    iDestruct hchunk as [%hucBnd [hauthOwn hepoch]]
    rcases hauth : u.auth with _ | a
    · dsimp only []
      iDestruct hauthOwn as ⟨%aTail, %haP, ha0w, ha8w⟩
      obtain ⟨_, haTl⟩ := haP
      dsimp only [ptsToU64]
      wp_steps
      dsimp only [spqrStatesFromPb_ir_3]
      wp_branch hbr
      · exfalso; revert hbr; decide
      · clear hbr
        wp_steps
        dsimp only [spqrStatesFromPb_ir_4]
        wp_branch hbr2
        · clear hbr2
          iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 vecNoneNicheWord)) with [ha0w] as ha0wu
          iMod (by simpa [haTl, show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega] using
            ptsTo_uninit_of_full ((pbPtr + 8#64) + 8#64) aTail) with [ha8w] as ha8wu
          iMod (by simpa [show (pbPtr + 8#64) + 0x30#64 = pbPtr + 0x38#64 by bv_omega] using
            ptsTo_uninit_of_full ((pbPtr + 8#64) + 0x30#64) (leBytes64 u.epoch)) with [hepoch] as hepu
          have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 8 ∗
              ptsToUninit (pbPtr + 16#64) 40 ∗ ptsToUninit (pbPtr + 0x38#64) 8 ∗
              ptsToUninit (pbPtr + 0x40#64) 160) ⊢ ptsToUninit pbPtr 0xe0 := by
            rw [ptsToUninit_add (addr := pbPtr) (m := 8) (n := 216) (by decide),
              ptsToUninit_add (addr := pbPtr + 8#64) (m := 8) (n := 208) (by decide),
              show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 16#64) (m := 40) (n := 168) (by decide),
              show (pbPtr + 16#64) + 40#64 = pbPtr + 0x38#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 0x38#64) (m := 8) (n := 160) (by decide),
              show (pbPtr + 0x38#64) + 8#64 = pbPtr + 0x40#64 by bv_omega]
            exact Entails.rfl
          iDestruct (hmpb) with [hpb0u ha0wu ha8wu hepu htailU] as hpbU
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
              Bind.bind, Except.bind, Functor.map, Except.map]
          iApply (wp_arm0_err_86 deps allocaBase pbPtr sretPtr pbPtr pb physAvail slotsAvail
            physAvail slotsAvail hsret herr (by omega) (by omega))
          iFrame!
        · exfalso; revert hbr2; decide
    · dsimp only [ProtoAuthenticatorOwn, SpqrByteVecOwn]
      iDestruct hauthOwn as [%haBnd [hrkOwn hmkOwn]]
      iDestruct hrkOwn as ⟨%capRk, %bufRk, %hrkP, hcapRk, hbufRk, hlenRk, hrkBuf⟩
      obtain ⟨_, hrk_le, hrk63, hrk_ne, hrk_bnd⟩ := hrkP
      iDestruct hmkOwn as ⟨%capMk, %bufMk, %hmkP, hcapMk, hbufMk, hlenMk, hmkBuf⟩
      obtain ⟨_, hmk_le, hmk63, hmk_ne, hmk_bnd⟩ := hmkP
      have ⟨hrk_max, hmk_max⟩ : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
        simpa [V1StateAuthMaxOk, OptAuthMaxOk, hpb, huc, hauth] using hmax
      have hrk_len63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
      have hmk_len63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
      have hcostP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length ≤ physAvail := by
        simpa [statesFromPbPhysNeed, hpb, huc, hauth, StatesFromPbCommon.optInlineAuthPhys, inlineAuthPhysCost] using hphys
      have hcostS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length ≤ slotsAvail := by
        simpa [statesFromPbSlotsNeed, hpb, huc, hauth, StatesFromPbCommon.optInlineAuthSlots, inlineAuthSlotsCost] using hslots
      have hneedP : statesFromPbPhysNeed deps pb =
          optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length := by
        simp [statesFromPbPhysNeed, hpb, huc, hauth, StatesFromPbCommon.optInlineAuthPhys, inlineAuthPhysCost]
      have hneedS : statesFromPbSlotsNeed deps pb =
          optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length := by
        simp [statesFromPbSlotsNeed, hpb, huc, hauth, StatesFromPbCommon.optInlineAuthSlots, inlineAuthSlotsCost]
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ↓reduceIte]
      wp_steps
      dsimp only [spqrStatesFromPb_ir_3]
      wp_branch hbr1
      · exfalso
        have h1 : BitVec.ofNat 64 capRk + 2#64 = 0#64 := (addPState_eq_iff _ _).mp hbr1
        exact ofNat64_ne_nicheMinus2 hrk63 (by bv_omega)
      · clear hbr1
        wp_steps
        dsimp only [spqrStatesFromPb_ir_4]
        wp_branch hbr2
        · exfalso
          have h1 : BitVec.ofNat 64 capRk + 1#64 = 0#64 := (addPState_eq_iff _ _).mp hbr2
          exact ofNat64_ne_nicheMinus1 hrk63 (by bv_omega)
        · clear hbr2
          -- Step B5: loadPair64 at pbPtr+24, load at pbPtr+56, loadPair64 at pbPtr+40, load at pbPtr+16, store bufMk at alloca1
          wp_steps
          iApply (wpOps_loadPair64_pair (dq := .full) (pbPtr + 24#64) (pbPtr + 32#64)
            (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) (leBytes64 (BitVec.ofNat 64 capMk))
            (by simp) (by simp) (by rw [BitVec.add_assoc]; rfl))
          iSplitL []
          · iPureIntro; try rfl
          iSplitL [hlenRk]; · iExact hlenRk
          iSplitL [hcapMk]; · iExact hcapMk
          iIntros [hlenRk hcapMk]
          wp_steps
          iApply (wpOps_loadPair64_pair (dq := .full) (pbPtr + 40#64) (pbPtr + 48#64)
            (leBytes64 bufMk) (leBytes64 (BitVec.ofNat 64 a.macKey.length))
            (by simp) (by simp) (by rw [BitVec.add_assoc]; rfl))
          iSplitL []
          · iPureIntro; try rfl
          iSplitL [hbufMk]; · iExact hbufMk
          iSplitL [hlenMk]; · iExact hlenMk
          iIntros [hbufMk hlenMk]
          wp_steps
          rw [alloca1_sub8_eq]
          wp_steps
          -- Reclaim all 7 header words of pbPtr into ptsToUninit pbPtr 0xe0 right now!
          iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 (BitVec.ofNat 64 capRk))) with [hcapRk] as hu8
          iMod (ptsTo_uninit_of_full (pbPtr + 16#64) (leBytes64 bufRk)) with [hbufRk] as hu16
          iMod (ptsTo_uninit_of_full (pbPtr + 24#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) with [hlenRk] as hu24
          iMod (ptsTo_uninit_of_full (pbPtr + 32#64) (leBytes64 (BitVec.ofNat 64 capMk))) with [hcapMk] as hu32
          iMod (ptsTo_uninit_of_full (pbPtr + 40#64) (leBytes64 bufMk)) with [hbufMk] as hu40
          iMod (ptsTo_uninit_of_full (pbPtr + 48#64) (leBytes64 (BitVec.ofNat 64 a.macKey.length))) with [hlenMk] as hu48
          iMod (ptsTo_uninit_of_full (pbPtr + 56#64) (leBytes64 u.epoch)) with [hepoch] as hu56
          have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 8 ∗
              ptsToUninit (pbPtr + 16#64) 8 ∗ ptsToUninit (pbPtr + 24#64) 8 ∗
              ptsToUninit (pbPtr + 32#64) 8 ∗ ptsToUninit (pbPtr + 40#64) 8 ∗
              ptsToUninit (pbPtr + 48#64) 8 ∗ ptsToUninit (pbPtr + 56#64) 8 ∗
              ptsToUninit (pbPtr + 0x40#64) 160) ⊢ ptsToUninit pbPtr 0xe0 := by
            rw [ptsToUninit_add (addr := pbPtr) (m := 8) (n := 216) (by decide),
              ptsToUninit_add (addr := pbPtr + 8#64) (m := 8) (n := 208) (by decide),
              show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 16#64) (m := 8) (n := 200) (by decide),
              show (pbPtr + 16#64) + 8#64 = pbPtr + 24#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 24#64) (m := 8) (n := 192) (by decide),
              show (pbPtr + 24#64) + 8#64 = pbPtr + 32#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 32#64) (m := 8) (n := 184) (by decide),
              show (pbPtr + 32#64) + 8#64 = pbPtr + 40#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 40#64) (m := 8) (n := 176) (by decide),
              show (pbPtr + 40#64) + 8#64 = pbPtr + 48#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 48#64) (m := 8) (n := 168) (by decide),
              show (pbPtr + 48#64) + 8#64 = pbPtr + 56#64 by bv_omega,
              ptsToUninit_add (addr := pbPtr + 56#64) (m := 8) (n := 160) (by decide),
              show (pbPtr + 56#64) + 8#64 = pbPtr + 0x40#64 by bv_omega]
            exact Entails.rfl
          iDestruct (hmpb) with [hpb0u hu8 hu16 hu24 hu32 hu40 hu48 hu56 htailU] as hpbU
          -- Now branch on lenRk == 0 in B5
          have ha0split : ptsToUninit (allocaBase 0) 2312 ⊢
              ptsToUninit (allocaBase 0) 224 ∗ ptsToUninit (allocaBase 0 + 224#64) 8 ∗
              ptsToUninit (allocaBase 0 + 232#64) 2080 := by
            rw [ptsToUninit_add (addr := allocaBase 0) (m := 224) (n := 2088) (by decide),
              ptsToUninit_add (addr := allocaBase 0 + 224#64) (m := 8) (n := 2080) (by decide),
              show (allocaBase 0 + 224#64) + 8#64 = allocaBase 0 + 232#64 by bv_omega]
            exact Entails.rfl
          iDestruct (ha0split) with [ha0] as [ha0a [ha0_224 ha0b]]
          dsimp only [spqrStatesFromPb_ir_5]
          wp_branch hbr
          · have hrk0 : a.rootKey.length = 0 := nat_eq_zero_of_ofNat64_beq hrk_len63 hbr
            have h0P : optAllocPhysCost a.rootKey.length = 0 := by simp [optAllocPhysCost, hrk0]
            have h0S : optAllocSlotsCost a.rootKey.length = 0 := by simp [optAllocSlotsCost, hrk0]
            rw [h0P, Nat.zero_add] at hcostP hneedP
            rw [h0S, Nat.zero_add] at hcostS hneedS
            wp_steps
            dsimp only [spqrStatesFromPb_ir_236]
            wp_jump
            rw [zext64_1_32]
            iMod (reclaim_ite_buf m bufRk a.rootKey capRk hrk_le (by omega)) with [hrkBuf] as hrkOld
            iApply (arm0_b237 deps allocaBase pbPtr sretPtr bufRk bufMk 1#64 capRk capMk pb v u a
              physAvail slotsAvail physAvail slotsAvail _ _ _ _ _ _ _ _ _ _ _ _ hab hsret hpb huc
              hauth hrk_len63 hmk_max hmk_len63 hrk63 hrk_ne hrk_bnd hmk_le hmk63 hmk_ne hmk_bnd
              (by omega) (by omega) (by omega) (by omega))
            iFrame!
            iApply (clonedVecBuf_empty m a.rootKey hrk0)
            iFrame!
          · have hrk_nz : a.rootKey.length ≠ 0 := fun h => by simp [h] at hbr
            have hcapRk_nz : capRk ≠ 0 := by omega
            have hrk_toNat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by
              rw [BitVec.toNat_ofNat]; omega
            have hnzP : optAllocPhysCost a.rootKey.length = mallocPhysCost a.rootKey.length := by
              simp [optAllocPhysCost, hrk_nz]
            have hnzS : optAllocSlotsCost a.rootKey.length = mallocSlotsCost a.rootKey.length := by
              simp [optAllocSlotsCost, hrk_nz]
            rw [hnzP] at hcostP hneedP
            rw [hnzS] at hcostS hneedS
            simp only [hcapRk_nz, ↓reduceIte]
            iDestruct hrkBuf as [hrkPts [hrkRem hrkBlk]]
            wp_steps
            iDestruct (shimV2_fnSpecAt deps) with [#hctx] as #hshim
            wp_call
            dsimp only [shimV2Spec, CallSpec.fn0_void]
            iSplitL []; · iPureIntro
            iIntros _hshimPost
            wp_steps
            iDestruct (allocV2_fnSpecAt deps physAvail slotsAvail) with [#hctx] as #halloc
            wp_call
            dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
            rw [zext64_1_32, hrk_toNat]
            iSplitL [hheap]
            · iSplitL []
              · iPureIntro; exact ⟨by omega, hrk_max, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
              · iFrame!
            iIntros %dstRk [%hdstP [hdstU [hdstBlk hheap]]]
            obtain ⟨hdst_ne, _, _, hdst_bnd⟩ := hdstP
            wp_steps
            dsimp only [spqrStatesFromPb_ir_6]
            wp_branch hnull
            · exfalso; exact hdst_ne (beq_iff_eq.mp hnull)
            · clear hnull
              wp_steps
              iDestruct (memcpyV2_fnSpecAt deps .full a.rootKey) with [#hctx] as #hmemcpy
              wp_call
              dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
              rw [hrk_toNat]
              iSplitL [hdstU hrkPts]
              · iSplitL []
                · iPureIntro; exact ⟨rfl, hdst_bnd, by omega⟩
                · iFrame!
              iIntros %_r1 [hdstPts [hrkPts %_r2]]
              wp_steps
              dsimp only [spqrStatesFromPb_ir_7]
              wp_jump
              have hrec := reclaim_ite_buf m bufRk a.rootKey capRk hrk_le (by omega)
              simp only [hcapRk_nz, ↓reduceIte] at hrec
              iMod (hrec) with [hrkPts hrkRem hrkBlk] as hrkOld
              iApply (arm0_b237 deps allocaBase pbPtr sretPtr bufRk bufMk dstRk capRk capMk pb v u a
                physAvail slotsAvail (physAvail - mallocPhysCost a.rootKey.length)
                (slotsAvail - mallocSlotsCost a.rootKey.length) _ _ _ _ _ _ _ _ _ _ _ _ hab hsret
                hpb huc hauth hrk_len63 hmk_max hmk_len63 hrk63 hrk_ne hrk_bnd hmk_le hmk63 hmk_ne
                hmk_bnd (by omega) (by omega) (by omega) (by omega))
              simp only [hcapRk_nz, ↓reduceIte]
              iFrame!
              iApply (clonedVecBuf_nonempty m dstRk a.rootKey hrk_nz hdst_ne hdst_bnd hrk_len63)
              iFrame!

/-! ## 3. Arm 3: `Ct1Received` (`B36`, 22 blocks) -/

section Arm3

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
  (pb : V1State) (v : V1State.Chunked.Ct1Received) (physAvail slotsAvail : Nat)

omit [SepPersistent ctx] in
private theorem arm3_b222 (w0 w1 w2 : BitVec 64) (err : Error) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ptsToUninit sretPtr 0x3a0 ∗ SpqrErrWitness w0 w1 w2 err ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 222 [.i64 sretPtr, .i64 w1, .i64 w2, .i64 w0] := by
  iStart as [hsretU hwit hpbU ha0 ha1 hheap]
  have hsp : ptsToUninit sretPtr 0x3a0 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380) := by
    rw [uninit_0_split sretPtr 8 0x398, uninit_off_split sretPtr 8 8 0x390,
      uninit_off_split sretPtr 16 16 0x380]
  rw [hsp]; iDestruct hsretU as [hs0 [hs8 [hs16 hsTail]]]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_222]
  wp_jump
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb err physAvail slotsAvail pa sa hsret herr hpa hsa)
  iFrame!
  have hpk := pack_spqrErr_3u64 (sretPtr + 8#64) w0 w1 w2 err (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iApply (hpk); dsimp only [ptsToU64]; simp only [Nat.reduceAdd]; iFrame!

private theorem arm3_b156 (ekW0 w0 w1 w2 : BitVec 64) (ekTail48 : List (BitVec 8))
    (err : Error) (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hek48 : ekTail48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ SpqrErrWitness w0 w1 w2 err ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 1504 ∗
      ptsTo (allocaBase 0 + 1504#64) .full (leBytes64 ekW0) ∗
      ptsTo (allocaBase 0 + 1512#64) .full ekTail48 ∗
      OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗
      ptsToUninit (allocaBase 0 + 1560#64) 752 ∗ ptsToUninit (allocaBase 1) 8 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 156 [.i64 sretPtr, .i64 w1, .i64 w2, .i64 w0] := by
  have ha0_bnd : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  have h1504_bnd : (allocaBase 0 + 1504#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound ha0_bnd (by decide)
  iStart as [#hctx hsretU hwit hpbU ha0a h1504 h1512 hekH ha0b ha1 hheap]
  wp_steps
  dsimp only [spqrStatesFromPb_ir_156]
  rcases hsek : v.sendingEk with _ | epb
  · dsimp only [OptEncHeap]
    iDestruct hekH as %hw0
    subst hw0
    wp_branch hbr
    · clear hbr
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 1504#64) (leBytes64 vecNoneNicheWord)) with [h1504] as h1504u
      iMod (by simpa [hek48] using ptsTo_uninit_of_full (allocaBase 0 + 1512#64) ekTail48) with [h1512] as h1512u
      have hm : (ptsToUninit (allocaBase 0) 1504 ∗ ptsToUninit (allocaBase 0 + 1504#64) 8 ∗
          ptsToUninit (allocaBase 0 + 1512#64) 48 ∗ ptsToUninit (allocaBase 0 + 1560#64) 752) ⊢
          ptsToUninit (allocaBase 0) 2312 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split (allocaBase 0) 1504 808, uninit_off_split (allocaBase 0) 1504 8 800,
          uninit_off_split (allocaBase 0) 1512 48 752]
      iDestruct (hm) with [ha0a h1504u h1512u ha0b] as ha0
      iApply (arm3_b222 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail w0 w1 w2 err pa sa hsret herr hpa hsa)
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [OptEncHeap]
    iDestruct hekH as ⟨%cap0, %hcapP, hcore⟩
    obtain ⟨hc0, hw0⟩ := hcapP; subst hw0
    wp_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
    · clear hbr
      have hre := repack_optPolyEnc_some_of_cap m.Block (allocaBase 0 + 1504#64) epb cap0 ekTail48 h1504_bnd hek48 hc0
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
      iDestruct (hre) with [h1504 h1512 hcore] as hproto
      wp_steps
      iDestruct (dropProtoPolyEncV2_fnSpecAt deps (allocaBase 0 + 1504#64) (pbToProtoPolyEncoder epb) pa sa) with [#hctx] as #hdrop
      wp_call
      dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, AbiVal.as64]
      iSplitL [hproto hheap]
      · iSplitL []; · iPureIntro; exact ⟨rfl, h1504_bnd⟩
        iFrame!
      iIntros ⟨%pa', %hpa', h1504u, hheap⟩
      wp_steps
      dsimp only [spqrStatesFromPb_ir_157]
      wp_jump
      have hm : (ptsToUninit (allocaBase 0) 1504 ∗ ptsToUninit (allocaBase 0 + 1504#64) 56 ∗
          ptsToUninit (allocaBase 0 + 1560#64) 752) ⊢ ptsToUninit (allocaBase 0) 2312 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split (allocaBase 0) 1504 808, uninit_off_split (allocaBase 0) 1504 56 752]
      iDestruct (hm) with [ha0a h1504u ha0b] as ha0
      iApply (arm3_b222 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail w0 w1 w2 err pa' sa hsret herr (by omega) hsa)
      iFrame!

private theorem arm3_b220 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 w2 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 224 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗ ptsToUninit (allocaBase 1) 8 ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 220 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 sretPtr, .i64 w1, .i64 w2] := by
  iStart as [#hctx hsretU hpbU ha0a h224 ha0b ha1 hctH hheap]
  have hm : (ptsToUninit (allocaBase 0) 224 ∗ ptsToUninit (allocaBase 0 + 224#64) 8 ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080) ⊢ ptsToUninit (allocaBase 0) 2312 := by
    apply Entails.of_eq; symm
    rw [uninit_0_split (allocaBase 0) 224 2088, uninit_off_split (allocaBase 0) 224 8 2080]
  wp_steps; dsimp only [spqrStatesFromPb_ir_220]
  wp_branch hbr
  · have h0 : up.capCt1 = 0 := nat_eq_zero_of_ofNat64_beq up.ct63 hbr
    simp only [h0, ↓reduceIte]
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) (leBytes64 up.bufCt1)) with [h224] as h224u
    iDestruct (hm) with [ha0a h224u ha0b] as ha0
    iApply (arm3_b222 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 w1 w2 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode w1 w2); iFrame!
  · have hne : up.capCt1 ≠ 0 := fun h => by simp [h] at hbr
    simp only [hne, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps up.bufCt1 up.capCt1 pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hctH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, up.ct_ne⟩
      iDestruct hctH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_221]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) (leBytes64 up.bufCt1)) with [h224] as h224u
    iDestruct (hm) with [ha0a h224u ha0b] as ha0
    iApply (arm3_b222 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0#64 w1 w2 .stateDecode pa sa hsret herr hpa hsa)
    iFrame!; iApply (spqrErrWitness_stateDecode w1 w2); iFrame!

private theorem arm3_b218 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 w2 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 224 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗ ptsToUninit (allocaBase 1) 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 218 [.i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
             .i64 up.bufDk, .i64 sretPtr, .i64 w1, .i64 w2] := by
  iStart as [#hctx hsretU hpbU ha0a h224 ha0b ha1 hdkH hctH hheap]
  wp_steps; dsimp only [spqrStatesFromPb_ir_218]
  wp_branch hbr
  · have h0 : up.capDk = 0 := nat_eq_zero_of_ofNat64_beq up.dk63 hbr
    simp only [h0, ↓reduceIte]
    iApply (arm3_b220 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 w2 pa sa hsret herr hpa hsa)
    iFrame!
  · have hne : up.capDk ≠ 0 := fun h => by simp [h] at hbr
    simp only [hne, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps up.bufDk up.capDk pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hdkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, up.dk_ne⟩
      iDestruct hdkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_219]; wp_jump
    iApply (arm3_b220 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 w2 pa sa hsret herr hpa hsa)
    iFrame!

private theorem arm3_b217 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (_hne : up.capMk ≠ 0)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 224 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗ ptsToUninit (allocaBase 1) 8 ∗
      ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 217 [.i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capDk),
             .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 sretPtr, .i64 w1] := by
  iStart as [#hctx hsretU hpbU ha0a h224 ha0b ha1 hmkU hmkB hdkH hctH hheap]
  wp_steps
  iDestruct (deallocV2_fnSpecAt deps up.bufMk up.capMk pa sa) with [#hctx] as #hde
  wp_call
  dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
  iSplitL [hmkU hmkB hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, up.mk_ne⟩
    iFrame!
  iIntros hheap
  wp_steps; dsimp only [spqrStatesFromPb_ir_217]; wp_jump
  iApply (arm3_b218 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 _ pa sa hsret herr hpa hsa)
  iFrame!

private theorem arm3_b214 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 224 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 up.bufRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗ ptsToUninit (allocaBase 1) 8 ∗
      up.dropHeaps ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 214 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufMk,
             .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
             .i64 up.bufDk, .i64 sretPtr, .i64 w1] := by
  dsimp only [EkSentUcParts.dropHeaps]
  iStart as [#hctx hsretU hpbU ha0a h224 h232 ha0b ha1 [hrkH [hmkH [hdkH hctH]]] hheap]
  have h216 : ∀ (hpa' : physAvail - statesFromPbPhysNeed deps pb ≤ pa),
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
        ptsToUninit (allocaBase 0) 224 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
        ptsToUninit (allocaBase 0 + 232#64) 2080 ∗ ptsToUninit (allocaBase 1) 8 ∗
        (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        m.Heap pa sa) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 216 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufMk,
               .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 sretPtr, .i64 w1] := by
    intro _; iStart as [#hctx hsretU hpbU ha0a h224 ha0b ha1 hmkH hdkH hctH hheap]
    wp_steps; dsimp only [spqrStatesFromPb_ir_216]
    wp_branch hbr
    · have h0 : up.capMk = 0 := nat_eq_zero_of_ofNat64_beq up.mk63 hbr
      simp only [h0, ↓reduceIte]
      iApply (arm3_b218 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 0#64 pa sa hsret herr hpa hsa)
      iFrame!
    · have hne : up.capMk ≠ 0 := fun h => by simp [h] at hbr
      simp only [hne, ↓reduceIte]; iDestruct hmkH as [h1 h2]
      iApply (arm3_b217 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 pa sa hne hsret herr hpa hsa)
      iFrame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_214]
  wp_branch hbr
  · have h0 : up.capRk = 0 := nat_eq_zero_of_ofNat64_beq up.rk63 hbr
    simp only [h0, ↓reduceIte]
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 up.bufRk)) with [h232] as h232u
    iDestruct (uninit_off_merge2 (allocaBase 0) 232 8 2072) with [h232u ha0b] as ha0b
    iApply (h216 hpa); iFrame!
  · have hne : up.capRk ≠ 0 := fun h => by simp [h] at hbr
    simp only [hne, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps up.bufRk up.capRk pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, up.rk_ne⟩
      iDestruct hrkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_215]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 up.bufRk)) with [h232] as h232u
    iDestruct (uninit_off_merge2 (allocaBase 0) 232 8 2072) with [h232u ha0b] as ha0b
    iApply (h216 hpa); iFrame!

private theorem arm3_b40 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 up.bufRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗ ptsToUninit (allocaBase 1) 8 ∗
      up.dropHeaps ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 40 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk),
            .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
            .i64 up.bufDk, .i64 sretPtr, .i64 w1] := by
  dsimp only [EkSentUcParts.dropHeaps]
  iStart as [#hctx hsretU hpbU ha0a h200 ha0m h224 h232 ha0b ha1 [hrkH [hmkH [hdkH hctH]]] hheap]
  have hm200 : (ptsToUninit (allocaBase 0) 200 ∗ ptsToUninit (allocaBase 0 + 200#64) 8 ∗
      ptsToUninit (allocaBase 0 + 208#64) 16) ⊢ ptsToUninit (allocaBase 0) 224 := by
    apply Entails.of_eq; symm
    rw [uninit_0_split (allocaBase 0) 200 24, uninit_off_split (allocaBase 0) 200 8 16]
  have h42 : (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsToUninit (allocaBase 0 + 232#64) 2080 ∗ ptsToUninit (allocaBase 1) 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 42 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk),
            .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 sretPtr, .i64 w1] := by
    iStart as [#hctx hsretU hpbU ha0a h200 ha0m h224 ha0b ha1 hmkH hdkH hctH hheap]
    wp_steps; dsimp only [spqrStatesFromPb_ir_42]
    wp_branch hbr
    · have h0 : up.capMk = 0 := nat_eq_zero_of_ofNat64_beq up.mk63 hbr
      simp only [h0, ↓reduceIte]
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 200#64) (leBytes64 up.bufMk)) with [h200] as h200u
      iDestruct (hm200) with [ha0a h200u ha0m] as ha0a'
      iApply (arm3_b218 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 0#64 pa sa hsret herr hpa hsa)
      iFrame!
    · have hne : up.capMk ≠ 0 := fun h => by simp [h] at hbr
      simp only [hne, ↓reduceIte]; iDestruct hmkH as [h1 h2]
      wp_steps; dsimp only [spqrStatesFromPb_ir_43]; wp_jump
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 200#64) (leBytes64 up.bufMk)) with [h200] as h200u
      iDestruct (hm200) with [ha0a h200u ha0m] as ha0a'
      iApply (arm3_b217 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up w1 pa sa hne hsret herr hpa hsa)
      iFrame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_40]
  wp_branch hbr
  · have h0 : up.capRk = 0 := nat_eq_zero_of_ofNat64_beq up.rk63 hbr
    simp only [h0, ↓reduceIte]
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 up.bufRk)) with [h232] as h232u
    iDestruct (uninit_off_merge2 (allocaBase 0) 232 8 2072) with [h232u ha0b] as ha0b
    iApply (h42); iFrame!
  · have hne : up.capRk ≠ 0 := fun h => by simp [h] at hbr
    simp only [hne, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps up.bufRk up.capRk pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, up.rk_ne⟩
      iDestruct hrkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_41]; wp_jump
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 up.bufRk)) with [h232] as h232u
    iDestruct (uninit_off_merge2 (allocaBase 0) 232 8 2072) with [h232u ha0b] as ha0b
    iApply (h42); iFrame!

private theorem arm3_pack_ok_v2 (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.ct1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hek : v.sendingEk = some epb) (henc_res : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hx20 : rb.x20 = 5#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 up.capRk) (hwf0 : wf0 = up.bufRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 up.capMk) (hx10 : rb.x10 = up.bufMk)
    (hwc0 : wc0 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx22 : rb.x22 = up.bufDk)
    (hx2 : rb.x2 = BitVec.ofNat 64 uc.dk.length) (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hx14 : rb.x14 = up.bufCt1) (hwd8 : wd8 = BitVec.ofNat 64 uc.ct1.length)
    (hx17 : rb.x17 = uc.epoch) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct1Received { uc := uc, sending_ek := enc }) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
      huc, huc_res, encoderFromPbStateDecode, hek, spqrPolyApi, henc_res, Except.mapError,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_byteVec_hdr m (sretPtr + 0x198#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have hmk := pack_byteVec_hdr m (sretPtr + 0x1b0#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have hdk := pack_byteVec_hdr m (sretPtr + 0x1c8#64) uc.dk up.capDk up.bufDk (add_ofNat_bound hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
  have hct1 := pack_byteVec_hdr m (sretPtr + 0x1e0#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hct1
  have htail := pack_tail_200 sretPtr rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  dsimp only [V2SretWritten, EkSentUcParts.liveHeaps, StatesResultOwn, StatesOwn,
    ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [henc]; sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hdk]; sep_rw [hct1]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 416⌝ ∗ ptsToU64 sretPtr .full 5#64 ∗
    (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
      ((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full uc.auth.rootKey ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full uc.auth.macKey) ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1c8#64) .full uc.dk ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1e0#64) .full uc.ct1 ∗
        ptsToU64 (sretPtr + 0x1f8#64) .full uc.epoch)) ∗ ptsTo (sretPtr + 0x200#64) .full tail by sep_perm) ?_
  refine pure_sepConj_elim_left fun htl => pure_sepConj_intro_left ⟨hsret, htl⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_))
  refine sepConj_mono_right _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_)
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) Entails.rfl)

private theorem arm3_b223 (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (pa sa : Nat) (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ct1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hek : v.sendingEk = some epb) (henc_res : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 112 ∗ ptsTo (allocaBase 0 + 112#64) .full (leBytes64 uc.epoch) ∗
      ptsToUninit (allocaBase 0 + 120#64) 32 ∗
      ptsTo (allocaBase 0 + 152#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
      ptsToUninit (allocaBase 0 + 160#64) 24 ∗
      ptsTo (allocaBase 0 + 184#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsToUninit (allocaBase 0 + 192#64) 8 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 up.bufMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗ ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 up.bufRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 1656 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (polyEncTag64 enc)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full (core388 ++ pad4) ∗
      ptsToUninit (allocaBase 0 + 2296#64) 16 ∗ ptsToUninit (allocaBase 1) 8 ∗
      PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 223 [.i64 (BitVec.ofNat 64 uc.ct1.length), .i64 (BitVec.ofNat 64 up.capRk),
             .i64 (BitVec.ofNat 64 up.capMk), .i64 sretPtr, .i64 (BitVec.ofNat 64 up.capCt1),
             .i64 (polyEncTag64 enc), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
             .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufDk] := by
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  iStart as [#hctx hsretU hpbU ha0_0 h112 ha0_120 h152 ha0_160 h184 ha0_192 h200 ha0_208 h224 h232 ha0_240 h1896 hsrc hg2296 ha1 hencH hucH hheap]
  v2_split_uo ha0_160, (allocaBase 0), 160, [8, 12, 4] => [hu160 [hg168 hu180]]
  v2_split_uo ha0_208, (allocaBase 0), 208, [8, 8] => [hu208 hg216]
  rw [split_a0_240_stage (allocaBase 0)]
  iDestruct ha0_240 as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696 [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880 [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩
  iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
  iCombine hsretU hpbU hg168 h184 h232 hg240 hu248 hg576 hg848 hg904 hencH hucH hheap ha0_0 ha0_120 hu160 ha0_192 hg216 hu584 hu880 h1896 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_223
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K223 %hK223
  v2_auto_steps
  rw [hK223]; clear hK223; iIntros hKeep; v2_term spqrStatesFromPb_ir_223; v2_jump_fast
  v2_block spqrStatesFromPb_ir_224
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K224 %hK224
  v2_auto_steps
  rw [hK224]; clear hK224; iIntros hKeep; v2_term spqrStatesFromPb_ir_224; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[hsretU hpbU] hg168] h184] h232] hg240] hu248] hg576] hg848] hg904] hencH] hucH] hheap] ha0_0] ha0_120] hu160] ha0_192] hg216] hu584] hu880] h1896] hg2296]
  iMaterialize hu584 as ⟨%u250, %hu250, h584⟩
  iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
  simp only [list_headD_eq_getD0]
  iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
  iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 h1896 hsrc hg2296 as hP2
  iCombine hP1 hP2 as hStg
  iMod (v2_enc392_stage_finish_L (allocaBase 0) (polyEncTag64 enc) u250 u360lo u360m u360hi src392 hu250 hlo hu360m hhi h392) with
    [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
  obtain ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩ := hsP
  v2_forget64 h112, (allocaBase 0 + 112#64) => hu112
  v2_forget64 h152, (allocaBase 0 + 152#64) => hu152
  v2_forget64 h200, (allocaBase 0 + 200#64) => hu200
  v2_forget64 h224, (allocaBase 0 + 224#64) => hu224
  v2_merge_u [ha0_0 hu112 ha0_120 hu152], (allocaBase 0), [112, 8, 32, 8] => ha0_160m
  v2_split_u ha0_160m, (allocaBase 0), [140, 4, 16] => [hg0p [hu140 hg144]]
  iDestruct (uninit_off_merge2 (allocaBase 0) 192 8 8) with [ha0_192 hu200] as hg192
  iDestruct (uninit_off_merge2 (allocaBase 0) 216 8 8) with [hg216 hu224] as hg216'
  iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩
  iMaterialize hu160 as ⟨%ba8, %hba8, hba8p⟩
  iDestruct (ptsTo_bytes8_eq_u64 (allocaBase 0 + 160#64) ba8 hba8) with [hba8p] as hwa8p
  iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE ba8 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.ct1.length) up.bufRk
    s100 s250 s360 s770 (BitVec.ofNat 64 up.capMk)
    (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps) pb physAvail slotsAvail pa sa
    hab hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · refine arm3_pack_ok_v2 sretPtr pb v u uc up epb enc core388 pad4 _ b94 _ _ _ _ _ s100 s250 s360 s770 _
      hsret hcore hpad4 hs100 hs250l hs360l hs770l hpb huc huc_res hek henc_res (by dsimp only [mkOk429Regs]; decide)
      (polyEncTag64_trunc32 enc) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [hsrc_def]
    refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
      rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
      (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl

/-- Helper for Arm 3 Block 39 (`B39`): copy `sendingEk` (56B) to `a0+248..304`, spill `uc`, call `polyEncFromPbV2`. -/
private theorem arm3_b39 (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (epb : PolynomialEncoder) (cap0 pa1 sa1 : Nat) (pbBs ekTail48 : List (BitVec 8))
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpbBs : pbBs.length = 160) (hek48 : ekTail48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hsek : v.sendingEk = some epb)
    (hrsEk : ∀ o n, o + n ≤ 48 → readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n)
    (hpa1_enc : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1)
    (hsa1_enc : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1)
    (hpa1_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa1_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full pbBs ∗ ptsToUninit (pbPtr + 0xa8#64) 56 ∗
      ptsToUninit (allocaBase 0) 224 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 up.bufRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 1264 ∗
      ptsTo (allocaBase 0 + 1504#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (allocaBase 0 + 1512#64) .full ekTail48 ∗
      ptsToUninit (allocaBase 0 + 1560#64) 336 ∗
      ptsToUninit (allocaBase 0 + 1896#64) 8 ∗ ptsToUninit (allocaBase 0 + 1904#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1912#64) 8 ∗ ptsToUninit (allocaBase 0 + 1920#64) 8 ∗
      ptsToUninit (allocaBase 0 + 1928#64) 8 ∗
      ptsTo (allocaBase 0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsToUninit (allocaBase 0 + 1944#64) 8 ∗ ptsToUninit (allocaBase 0 + 1952#64) 8 ∗
      ptsTo (allocaBase 0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
      ptsToUninit (allocaBase 0 + 1968#64) 8 ∗ ptsToUninit (allocaBase 0 + 1976#64) 8 ∗
      ptsTo (allocaBase 0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
      ptsTo (allocaBase 0 + 1992#64) .full (leBytes64 uc.epoch) ∗
      ptsToUninit (allocaBase 0 + 2000#64) 312 ∗
      ptsToUninit (allocaBase 1) 8 ∗
      up.liveHeaps ∗ StatesFromPbReloc.ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (List.take 44 ekTail48) ∗ m.Heap pa1 sa1) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 39 [.i64 pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capRk),
            .i64 (BitVec.ofNat 64 up.capMk), .i64 sretPtr, .i64 (BitVec.ofNat 64 up.capCt1),
            .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 up.bufDk] := by
  set a0 := allocaBase 0
  have ha0_bnd : a0.toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  iStart as [#hctx hsretU hpb0 hpbBsP hpbTail ha0_224 hu224 hu232 ha0_240 h1504 h1512 ha0_1560
    hu1896a hu1904 hu1912 hu1920 hu1928 hlM hu1944 hu1952 hlD hu1968 hu1976 hlC hep ha0_2000 ha1
    hucH hcoreH hheap]
  iCombine hsretU hu224 hu232 ha1 hucH as hStay0
  iCombine hpb0 hpbTail h1504 ha0_1560 as hPb1504_0
  iCombine hpbBsP h1512 hcoreH hheap as hActive0
  have hm1896a : (ptsToUninit (a0 + 1896#64) 8 ∗ ptsToUninit (a0 + 1904#64) 8 ∗
      ptsToUninit (a0 + 1912#64) 8 ∗ ptsToUninit (a0 + 1920#64) 8 ∗ ptsToUninit (a0 + 1928#64) 8) ⊢
      ptsToUninit (a0 + 1896#64) 40 := by
    apply Entails.of_eq; symm
    rw [uninit_off_split a0 1896 8 32, uninit_off_split a0 1904 8 24, uninit_off_split a0 1912 8 16,
      uninit_off_split a0 1920 8 8]
  iDestruct (hm1896a) with [hu1896a hu1904 hu1912 hu1920 hu1928] as hu1896_40
  iDestruct (uninit_off_merge2 a0 1944 8 8) with [hu1944 hu1952] as hu1944_16
  iDestruct (uninit_off_merge2 a0 1968 8 8) with [hu1968 hu1976] as hu1968_16
  iCombine hu1896_40 hlM hu1944_16 hlD hu1968_16 hlC hep ha0_2000 as hOutSlots
  have hsp224 : ptsToUninit a0 224 =
      (ptsToUninit a0 112 ∗ ptsToUninit (a0 + 112#64) 8 ∗ ptsToUninit (a0 + 120#64) 32 ∗
       ptsToUninit (a0 + 152#64) 8 ∗ ptsToUninit (a0 + 160#64) 24 ∗ ptsToUninit (a0 + 184#64) 8 ∗
       ptsToUninit (a0 + 192#64) 8 ∗ ptsToUninit (a0 + 200#64) 8 ∗ ptsToUninit (a0 + 208#64) 16) := by
    rw [uninit_0_split a0 112 112, uninit_off_split a0 112 8 104, uninit_off_split a0 120 32 72,
      uninit_off_split a0 152 8 64, uninit_off_split a0 160 24 40, uninit_off_split a0 184 8 32,
      uninit_off_split a0 192 8 24, uninit_off_split a0 200 8 16]
  have hsp240 : ptsToUninit (a0 + 240#64) 1264 =
      (ptsToUninit (a0 + 240#64) 8 ∗ ptsToUninit (a0 + 248#64) 8 ∗ ptsToUninit (a0 + 256#64) 24 ∗
       ptsToUninit (a0 + 280#64) 16 ∗ ptsToUninit (a0 + 296#64) 8 ∗ ptsToUninit (a0 + 304#64) 1200) := by
    rw [uninit_off_split a0 240 8 1256, uninit_off_split a0 248 8 1248, uninit_off_split a0 256 24 1224,
      uninit_off_split a0 280 16 1208, uninit_off_split a0 296 8 1200]
  rw [hsp224, hsp240]
  iDestruct ha0_224 as [ha0_0 [hu112 [ha0_120 [hu152 [ha0_160 [hu184 [ha0_192 [hu200 ha0_208]]]]]]]]
  iDestruct ha0_240 as [hg240 [hu248 [hu256 [hu280 [hu296 ha0_304]]]]]
  iMaterialize hu256 as ⟨%u24e, %hu24e, h256⟩
  set b0 := (readSlice ekTail48 0 1).headD 0#8
  have hu24e_1 : (writeSlice u24e 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hu24e, List.length_singleton]; decide)).trans hu24e
  have hu24e_2 : (writeSlice (writeSlice u24e 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x71 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24e_1, leBytes128_length]; decide)).trans hu24e_1
  iCombine ha0_0 ha0_120 ha0_160 ha0_192 as hGaps200
  iCombine hStay0 hGaps200 ha0_208 as hStay
  iCombine hPb1504_0 hg240 ha0_304 as hPb1504
  iCombine hStay hPb1504 as hKeep
  iDestruct hActive0 as [[[hpbBsP h1512] hcoreH] hheap]
  iDestruct hOutSlots as [[[[[[[hu1896_40 hlM] hu1944_16] hlD] hu1968_16] hlC] hep] ha0_2000]
  wp_block
  iApply (wpOps_frame_opaque)
  iFrame [hKeep]
  iIntros %K39' %hK39'
  wp_steps
  v2_load_d hpbBsP, pbPtr + 8#64, pbBs, 0x98, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x88, hpbBs
  v2_load_d h1512, a0 + 1512#64, ekTail48, 0, hek48
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x71, hpbBs
  v2_store_d h256, a0 + 256#64, u24e, 0, hu24e
  v2_load_d hpbBsP, pbPtr + 8#64, pbBs, 0x80, hpbBs
  v2_storeQ_d h256, a0 + 256#64, writeSlice u24e 0 [b0], 1, hu24e_1
  v2_store_d h256, a0 + 256#64, writeSlice (writeSlice u24e 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x71 16) 0)), 16, hu24e_2
  iCombine hu112 hu152 hu184 hu200 as hSpills
  have hb0_eq : b0 = (BitVec.zeroExtend 32 ((readSlice ekTail48 0 1).getD 0 0#8)).truncate 8 := by
    dsimp only [b0]; rw [zext32_trunc8, list_headD_eq_getD0]
  rw [hb0_eq, hrsEk 1 16 (by decide), hrsEk 16 8 (by decide), hrsEk 24 16 (by decide), hrsEk 40 8 (by decide)]
  have hpk := pack_ek48_copy_v2 (a0 + 256#64) u24e ekTail48 hu24e hek48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iDestruct (hpk) with [h256 hu280 hu296] as hek256
  have hre248 := repack_optPolyEnc_some_of_cap m.Block (a0 + 248#64) epb cap0 ekTail48
    (add_ofNat_bound ha0_bnd (by decide)) hek48 hc0
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre248
  iDestruct (hre248) with [hu248 hek256 hcoreH] as hproto248
  iMod (by simpa [hpbBs] using ptsTo_uninit_of_full (pbPtr + 8#64) pbBs) with [hpbBsP] as hpbMid
  iMod (by simpa [hek48] using ptsTo_uninit_of_full (a0 + 1512#64) ekTail48) with [h1512] as h1512u
  iMod (ptsTo_uninit_of_full (a0 + 1936#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [hlM] as hu1936
  iMod (ptsTo_uninit_of_full (a0 + 1960#64) (leBytes64 (BitVec.ofNat 64 uc.dk.length))) with [hlD] as hu1960
  iMod (ptsTo_uninit_of_full (a0 + 1984#64) (leBytes64 (BitVec.ofNat 64 uc.ct1.length))) with [hlC] as hu1984
  iMod (ptsTo_uninit_of_full (a0 + 1992#64) (leBytes64 uc.epoch)) with [hep] as hu1992
  have hm1896 : (ptsToUninit (a0 + 1896#64) 40 ∗ ptsToUninit (a0 + 1936#64) 8 ∗
      ptsToUninit (a0 + 1944#64) 16 ∗ ptsToUninit (a0 + 1960#64) 8 ∗
      ptsToUninit (a0 + 1968#64) 16 ∗ ptsToUninit (a0 + 1984#64) 8 ∗
      ptsToUninit (a0 + 1992#64) 8 ∗ ptsToUninit (a0 + 2000#64) 312) ⊢
      ptsToUninit (a0 + 1896#64) 400 ∗ ptsToUninit (a0 + 2296#64) 16 := by
    apply Entails.of_eq
    have hL : ptsToUninit (a0 + 1896#64) 416 = (ptsToUninit (a0 + 1896#64) 40 ∗
      ptsToUninit (a0 + 1936#64) 8 ∗ ptsToUninit (a0 + 1944#64) 16 ∗
      ptsToUninit (a0 + 1960#64) 8 ∗ ptsToUninit (a0 + 1968#64) 16 ∗
      ptsToUninit (a0 + 1984#64) 8 ∗ ptsToUninit (a0 + 1992#64) 8 ∗
      ptsToUninit (a0 + 2000#64) 312) := by
      rw [uninit_off_split a0 1896 40 376, uninit_off_split a0 1936 8 368,
        uninit_off_split a0 1944 16 352, uninit_off_split a0 1960 8 344,
        uninit_off_split a0 1968 16 328, uninit_off_split a0 1984 8 320,
        uninit_off_split a0 1992 8 312]
    rw [← hL, uninit_off_split a0 1896 400 16]
  iDestruct (hm1896) with [hu1896_40 hu1936 hu1944_16 hu1960 hu1968_16 hu1984 hu1992 ha0_2000] as [hu1896_400 hg2296]
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt deps (a0 + 1896#64) (a0 + 248#64) (pbToProtoPolyEncoder epb) encRes pa1 sa1) with [#hctx] as #hcallEnc
  wp_call
  dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [hu1896_400 hproto248 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hencPb, add_ofNat_bound ha0_bnd (by decide), add_ofNat_bound ha0_bnd (by decide), hpa1_enc, hsa1_enc⟩
    · iFrame!
  iIntros ⟨%pa2, %sa2, %hpa2P, hencOut, hu248u, hheap⟩
  obtain ⟨hpa2, hsa2⟩ := hpa2P
  have hpa2_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 := by omega
  have hsa2_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 := by omega
  have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 160 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) ⊢ ptsToUninit pbPtr 0xe0 := by
    apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 160 56]
  have hm240_1896 : (ptsToUninit (a0 + 240#64) 8 ∗ ptsToUninit (a0 + 248#64) 56 ∗
      ptsToUninit (a0 + 304#64) 1200 ∗ ptsToUninit (a0 + 1504#64) 8 ∗
      ptsToUninit (a0 + 1512#64) 48 ∗ ptsToUninit (a0 + 1560#64) 336) ⊢
      ptsToUninit (a0 + 240#64) 1656 := by
    apply Entails.of_eq; symm
    rw [uninit_off_split a0 240 8 1648, uninit_off_split a0 248 56 1592,
      uninit_off_split a0 304 1200 392, uninit_off_split a0 1504 8 384,
      uninit_off_split a0 1512 48 336]
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    iDestruct hencOut as [%_he1 [htag2 [hpe hrest]]]
    wp_steps
    rw [hK39']; iIntros hKeep
    iDestruct hKeep as [hStay hPb1504]
    iDestruct hPb1504 as [[[[[hpb0 hpbTail] h1504] ha0_1560] hg240] ha0_304]
    iMod (ptsTo_uninit_of_full (a0 + 1504#64) (leBytes64 (BitVec.ofNat 64 cap0))) with [h1504] as h1504u
    iDestruct (hmpb) with [hpb0 hpbMid hpbTail] as hpbU
    iDestruct (hm240_1896) with [hg240 hu248u ha0_304 h1504u h1512u ha0_1560] as ha0_240'
    dsimp only [spqrStatesFromPb_ir_39]
    wp_branch hbr
    · exfalso; revert hbr; decide
    · clear hbr
      iMod (ptsTo_uninit_of_full (a0 + 1896#64) (leBytes64 2#64)) with [htag2] as ht2u
      iMod (ptsTo_uninit_of_full (a0 + 1904#64) [StatesDefs.polyErrTagByte polyErr]) with [hpe] as hpeu
      have hm400 : (ptsToUninit (a0 + 1896#64) 8 ∗ ptsToUninit (a0 + 1904#64) 1 ∗
          ptsToUninit (a0 + 1905#64) 391) ⊢ ptsToUninit (a0 + 1896#64) 400 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split a0 1896 8 392, uninit_off_split a0 1904 1 391]
      iDestruct (hm400) with [ht2u hpeu hrest] as hu1896_400'
      iDestruct (uninit_off_merge2 a0 1896 400 16) with [hu1896_400' hg2296] as ha0_1896
      iDestruct (uninit_off_merge2 a0 240 1656 416) with [ha0_240' ha0_1896] as ha0_240all
      iDestruct hStay as [[hStay0 hGaps200] ha0_208]
      iDestruct hGaps200 as [[[ha0_0 ha0_120] ha0_160] ha0_192]
      iDestruct hSpills as [[[hu112 hu152] hu184] hu200]
      iMod (ptsTo_uninit_of_full (a0 + 112#64) (leBytes64 uc.epoch)) with [hu112] as hu112u
      iMod (ptsTo_uninit_of_full (a0 + 152#64) (leBytes64 (BitVec.ofNat 64 uc.dk.length))) with [hu152] as hu152u
      iMod (ptsTo_uninit_of_full (a0 + 184#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [hu184] as hu184u
      have hm200 : (ptsToUninit a0 112 ∗ ptsToUninit (a0 + 112#64) 8 ∗ ptsToUninit (a0 + 120#64) 32 ∗
          ptsToUninit (a0 + 152#64) 8 ∗ ptsToUninit (a0 + 160#64) 24 ∗ ptsToUninit (a0 + 184#64) 8 ∗
          ptsToUninit (a0 + 192#64) 8) ⊢ ptsToUninit a0 200 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split a0 112 88, uninit_off_split a0 112 8 80, uninit_off_split a0 120 32 48,
          uninit_off_split a0 152 8 40, uninit_off_split a0 160 24 16, uninit_off_split a0 184 8 8]
      iDestruct (hm200) with [ha0_0 hu112u ha0_120 hu152u ha0_160 hu184u ha0_192] as ha0_200
      iDestruct hStay0 as [[[[hsretU hu224] hu232] ha1] hucH]
      iMod (up.reclaimHeaps) with [hucH] as hdropH
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi, hencPb,
          CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Except.mapError,
          Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm3_b40 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up _ pa2 sa2 hsret herr hpa2_fin hsa2_fin)
      iFrame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (unpack_polyEncoderTag64 m.Block (a0 + 1896#64) enc) with [hencOut] as
      ⟨%core388, %pad4, %hcpP, htagP, hcoreP, hpad4p, hencH⟩
    obtain ⟨_, hcore, hpad4⟩ := hcpP
    have hm392 : (ptsTo (a0 + 1896#64 + 8#64) .full core388 ∗ ptsTo (a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    iDestruct (hm392) with [hcoreP hpad4p] as hsrc392
    dsimp only [ptsToU64]
    wp_steps
    rw [hK39']; iIntros hKeep
    iDestruct hKeep as [hStay hPb1504]
    iDestruct hPb1504 as [[[[[hpb0 hpbTail] h1504] ha0_1560] hg240] ha0_304]
    iMod (ptsTo_uninit_of_full (a0 + 1504#64) (leBytes64 (BitVec.ofNat 64 cap0))) with [h1504] as h1504u
    iDestruct (hmpb) with [hpb0 hpbMid hpbTail] as hpbU
    iDestruct (hm240_1896) with [hg240 hu248u ha0_304 h1504u h1512u ha0_1560] as ha0_240'
    dsimp only [spqrStatesFromPb_ir_39]
    wp_branch hbr
    · clear hbr
      iDestruct hStay as [[hStay0 hGaps200] ha0_208]
      iDestruct hStay0 as [[[[hsretU hu224] hu232] ha1] hucH]
      iDestruct hGaps200 as [[[ha0_0 ha0_120] ha0_160] ha0_192]
      iDestruct hSpills as [[[hu112 hu152] hu184] hu200]
      iApply (arm3_b223 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u uc up epb enc core388 pad4
        pa2 sa2 hab hsret hcore hpad4 hpb huc_eq hucRes hsek hencPb hpa2_fin hsa2_fin)
      iFrame!
    · exfalso
      have hne : polyEncTag64 enc ≠ 2#64 := fun h => by
        have := polyEncTag64_ne_two enc; simp [h] at this
      have heq : polyEncTag64 enc = 2#64 := by
        have h1 : ¬ (Arm64.ConditionHolds .NE (AtomSep.subPState (polyEncTag64 enc) 2#64) = true) := by simpa using hbr
        rw [subPState_ne_iff] at h1; exact Classical.not_not.mp h1
      exact hne heq

/-- Pack the 7 overlapping writes of a 104B `UnchunkedEkSentCt1ReceivedPB` copy at `a0 + 904`. -/
private theorem pack_u104_copy_v2 (a0 : BitVec 64) (uW0 : BitVec 64) (u24 uTail96 pbTail : List (BitVec 8))
    (hu24 : u24.length = 24) (hu96 : uTail96.length = 96) (hpbT : pbTail.length = 56) :
    let pbBs := (leBytes64 uW0 ++ uTail96) ++ pbTail
    (ptsTo (a0 + 904#64) .full (leBytes64 uW0) ∗
      ptsTo (a0 + 912#64) .full (writeSlice (writeSlice (writeSlice u24 0
          [(BitVec.zeroExtend 32 ((readSlice (readSlice pbBs 0 16) 8 1).getD 0 0#8)).truncate 8])
        1 (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0)))
        16 (leBytes64 (word64OfBytesLE (readSlice pbBs 24 8) 0))) ∗
      ptsTo (a0 + 936#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (a0 + 952#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (a0 + 968#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (a0 + 984#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (a0 + 1000#64) .full (leBytes64 (word64OfBytesLE (readSlice pbBs 0x60 8) 0))) ⊢
      ptsTo (a0 + 904#64) .full (leBytes64 uW0 ++ uTail96) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, hu96, hpbT]
  have hb8 : (readSlice (readSlice pbBs 0 16) 8 1).getD 0 0#8 = uTail96.getD 0 0#8 := by
    have h1 : readSlice (readSlice pbBs 0 16) 8 1 = readSlice uTail96 0 1 := by
      unfold readSlice; dsimp only [pbBs]
      rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by decide),
        List.append_assoc, List.drop_append, leBytes64_length,
        List.drop_eq_nil_of_le (by rw [leBytes64_length]), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega), List.drop_zero]
    rw [h1]; rcases uTail96 with _ | ⟨x, xs⟩ <;> simp [readSlice] at hu96 ⊢
  have hrs (o n : Nat) (ho : 8 + o + n ≤ 104) : readSlice pbBs (8 + o) n = readSlice uTail96 o n := by
    unfold readSlice; dsimp only [pbBs]
    rw [List.append_assoc, List.drop_append, leBytes64_length,
      List.drop_eq_nil_of_le (by rw [leBytes64_length]; omega), List.nil_append,
      show 8 + o - 8 = o by omega, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  rw [zext32_trunc8, hb8,
    leBytes128_word128_readSlice16 pbBs 9 (by omega),
    leBytes64_word64_readSlice8 pbBs 24 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x20 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x30 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x40 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x50 (by omega),
    leBytes64_word64_readSlice8 pbBs 0x60 (by omega),
    hrs 1 16 (by decide), hrs 16 8 (by decide), hrs 24 16 (by decide),
    hrs 40 16 (by decide), hrs 56 16 (by decide), hrs 72 16 (by decide), hrs 88 8 (by decide),
    ws_copy24_overlap u24 uTail96 hu24 (by omega)]
  have hl0 : (readSlice uTail96 0 24).length = 24 := readSlice_length (by omega)
  have hl1 : (readSlice uTail96 24 16).length = 16 := readSlice_length (by omega)
  have hl2 : (readSlice uTail96 40 16).length = 16 := readSlice_length (by omega)
  have hl3 : (readSlice uTail96 56 16).length = 16 := readSlice_length (by omega)
  have hl4 : (readSlice uTail96 72 16).length = 16 := readSlice_length (by omega)
  have hl5 : (readSlice uTail96 88 8).length = 8 := readSlice_length (by omega)
  have heq96 : readSlice uTail96 0 24 ++ readSlice uTail96 24 16 ++ readSlice uTail96 40 16 ++
      readSlice uTail96 56 16 ++ readSlice uTail96 72 16 ++ readSlice uTail96 88 8 = uTail96 := by
    rw [readSlice_adj_append uTail96 0 24 16 (by omega), readSlice_adj_append uTail96 0 40 16 (by omega),
      readSlice_adj_append uTail96 0 56 16 (by omega), readSlice_adj_append uTail96 0 72 16 (by omega),
      readSlice_adj_append uTail96 0 88 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hu96)]
  have hL : ptsTo (a0 + 904#64) .full (leBytes64 uW0 ++ uTail96) =
      (ptsTo (a0 + 904#64) .full (leBytes64 uW0) ∗
       ptsTo (a0 + 912#64) .full (readSlice uTail96 0 24) ∗
       ptsTo (a0 + 936#64) .full (readSlice uTail96 24 16) ∗
       ptsTo (a0 + 952#64) .full (readSlice uTail96 40 16) ∗
       ptsTo (a0 + 968#64) .full (readSlice uTail96 56 16) ∗
       ptsTo (a0 + 984#64) .full (readSlice uTail96 72 16) ∗
       ptsTo (a0 + 1000#64) .full (readSlice uTail96 88 8)) := by
    conv_lhs => rw [← heq96]
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hl0, hl1, hl2, hl3, hl4, hl5]), leBytes64_length,
      ptsTo_append (by simp [hl0, hl1, hl2, hl3, hl4, hl5]), hl0,
      ptsTo_append (by simp [hl1, hl2, hl3, hl4, hl5]), hl1,
      ptsTo_append (by simp [hl2, hl3, hl4, hl5]), hl2,
      ptsTo_append (by simp [hl3, hl4, hl5]), hl3,
      ptsTo_append (by simp [hl4, hl5]), hl4]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hL]; exact Entails.rfl

/-- Helper for Arm 3 Block 38 (`B38`): unpack `uc` fields and branch on `sendingEk`. -/
private theorem arm3_b38 (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (ekW0 : BitVec 64) (pbBs ekTail48 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpbBs : pbBs.length = 160) (hek48 : ekTail48.length = 48)
    (hpb : pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hrsEk : ∀ o n, o + n ≤ 48 → readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n)
    (hneedP : ekSentCt1RecvFromPbPhysNeed deps u + optEncPhys deps v.sendingEk ≤ physAvail)
    (hneedS : ekSentCt1RecvFromPbSlotsNeed deps u + optEncSlots deps v.sendingEk ≤ slotsAvail)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full pbBs ∗ ptsToUninit (pbPtr + 0xa8#64) 56 ∗
      ptsToUninit (allocaBase 0) 1504 ∗
      ptsTo (allocaBase 0 + 1504#64) .full (leBytes64 ekW0) ∗
      ptsTo (allocaBase 0 + 1512#64) .full ekTail48 ∗
      ptsToUninit (allocaBase 0 + 1560#64) 336 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full (leBytes64 up.bufRk) ∗
      ptsTo (allocaBase 0 + 1912#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (allocaBase 0 + 1920#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
      ptsTo (allocaBase 0 + 1928#64) .full (leBytes64 up.bufMk) ∗
      ptsTo (allocaBase 0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
      ptsTo (allocaBase 0 + 1944#64) .full (leBytes64 (BitVec.ofNat 64 up.capDk)) ∗
      ptsTo (allocaBase 0 + 1952#64) .full (leBytes64 up.bufDk) ∗
      ptsTo (allocaBase 0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
      ptsTo (allocaBase 0 + 1968#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
      ptsTo (allocaBase 0 + 1976#64) .full (leBytes64 up.bufCt1) ∗
      ptsTo (allocaBase 0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
      ptsTo (allocaBase 0 + 1992#64) .full (leBytes64 uc.epoch) ∗
      ptsToUninit (allocaBase 0 + 2000#64) 312 ∗ ptsToUninit (allocaBase 1) 8 ∗
      up.liveHeaps ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗ m.Heap pa1 sa1) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 38 [.i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capRk), .i64 pbPtr,
            .i64 (BitVec.ofNat 64 up.capMk), .i64 sretPtr,
            .i64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  set a0 := allocaBase 0
  iStart as [#hctx hsretU hpb0 hpbBsP hpbTail ha0_1504 h1504 h1512 ha0_1560
    hcR hbR hlR hcM hbM hlM hcD hbD hlD hcC hbC hlC hep ha0_2000 ha1 hucH hekH hheap]
  have hsp1504 : ptsToUninit a0 1504 =
      (ptsToUninit a0 224 ∗ ptsToUninit (a0 + 224#64) 8 ∗ ptsToUninit (a0 + 232#64) 8 ∗
       ptsToUninit (a0 + 240#64) 1264) := by
    rw [uninit_0_split a0 224 1280, uninit_off_split a0 224 8 1272, uninit_off_split a0 232 8 1264]
  rw [hsp1504]; iDestruct ha0_1504 as [ha0_224 [hu224 [hu232 ha0_240]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_38]
  iMod (ptsTo_uninit_of_full (a0 + 1896#64) (leBytes64 (BitVec.ofNat 64 up.capRk))) with [hcR] as hu1896a
  iMod (ptsTo_uninit_of_full (a0 + 1904#64) (leBytes64 up.bufRk)) with [hbR] as hu1904
  iMod (ptsTo_uninit_of_full (a0 + 1912#64) (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length))) with [hlR] as hu1912
  iMod (ptsTo_uninit_of_full (a0 + 1920#64) (leBytes64 (BitVec.ofNat 64 up.capMk))) with [hcM] as hu1920
  iMod (ptsTo_uninit_of_full (a0 + 1928#64) (leBytes64 up.bufMk)) with [hbM] as hu1928
  iMod (ptsTo_uninit_of_full (a0 + 1944#64) (leBytes64 (BitVec.ofNat 64 up.capDk))) with [hcD] as hu1944
  iMod (ptsTo_uninit_of_full (a0 + 1952#64) (leBytes64 up.bufDk)) with [hbD] as hu1952
  iMod (ptsTo_uninit_of_full (a0 + 1968#64) (leBytes64 (BitVec.ofNat 64 up.capCt1))) with [hcC] as hu1968
  iMod (ptsTo_uninit_of_full (a0 + 1976#64) (leBytes64 up.bufCt1)) with [hbC] as hu1976
  rcases hsek : v.sendingEk with _ | epb
  · dsimp only [OptEncHeap]
    iDestruct hekH as %hekW0_val; subst hekW0_val
    wp_branch hbr
    · clear hbr
      iMod (ptsTo_uninit_of_full (a0 + 1504#64) (leBytes64 vecNoneNicheWord)) with [h1504] as h1504u
      iMod (by simpa [hek48] using ptsTo_uninit_of_full (a0 + 1512#64) ekTail48) with [h1512] as h1512u
      iMod (ptsTo_uninit_of_full (a0 + 1936#64) (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length))) with [hlM] as hu1936
      iMod (ptsTo_uninit_of_full (a0 + 1960#64) (leBytes64 (BitVec.ofNat 64 uc.dk.length))) with [hlD] as hu1960
      iMod (ptsTo_uninit_of_full (a0 + 1984#64) (leBytes64 (BitVec.ofNat 64 uc.ct1.length))) with [hlC] as hu1984
      iMod (ptsTo_uninit_of_full (a0 + 1992#64) (leBytes64 uc.epoch)) with [hep] as hu1992
      iMod (by simpa [hpbBs] using ptsTo_uninit_of_full (pbPtr + 8#64) pbBs) with [hpbBsP] as hpbMid
      iMod (up.reclaimHeaps) with [hucH] as hdropH
      have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 160 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) ⊢ ptsToUninit pbPtr 0xe0 := by
        apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 160 56]
      have hm240 : (ptsToUninit (a0 + 240#64) 1264 ∗ ptsToUninit (a0 + 1504#64) 8 ∗
          ptsToUninit (a0 + 1512#64) 48 ∗ ptsToUninit (a0 + 1560#64) 336 ∗
          ptsToUninit (a0 + 1896#64) 8 ∗ ptsToUninit (a0 + 1904#64) 8 ∗ ptsToUninit (a0 + 1912#64) 8 ∗
          ptsToUninit (a0 + 1920#64) 8 ∗ ptsToUninit (a0 + 1928#64) 8 ∗ ptsToUninit (a0 + 1936#64) 8 ∗
          ptsToUninit (a0 + 1944#64) 8 ∗ ptsToUninit (a0 + 1952#64) 8 ∗ ptsToUninit (a0 + 1960#64) 8 ∗
          ptsToUninit (a0 + 1968#64) 8 ∗ ptsToUninit (a0 + 1976#64) 8 ∗ ptsToUninit (a0 + 1984#64) 8 ∗
          ptsToUninit (a0 + 1992#64) 8 ∗ ptsToUninit (a0 + 2000#64) 312) ⊢ ptsToUninit (a0 + 240#64) 2072 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split a0 240 1264 808, uninit_off_split a0 1504 8 800,
          uninit_off_split a0 1512 48 752, uninit_off_split a0 1560 336 416,
          uninit_off_split a0 1896 8 408, uninit_off_split a0 1904 8 400, uninit_off_split a0 1912 8 392,
          uninit_off_split a0 1920 8 384, uninit_off_split a0 1928 8 376, uninit_off_split a0 1936 8 368,
          uninit_off_split a0 1944 8 360, uninit_off_split a0 1952 8 352, uninit_off_split a0 1960 8 344,
          uninit_off_split a0 1968 8 336, uninit_off_split a0 1976 8 328, uninit_off_split a0 1984 8 320,
          uninit_off_split a0 1992 8 312]
      iDestruct (hmpb) with [hpb0 hpbMid hpbTail] as hpbU
      iDestruct (hm240) with [ha0_240 h1504u h1512u ha0_1560 hu1896a hu1904 hu1912 hu1920 hu1928 hu1936 hu1944 hu1952 hu1960 hu1968 hu1976 hu1984 hu1992 ha0_2000] as ha0_240'
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have heqP : ekSentCt1RecvFromPbPhysNeed deps u = optCallAuthPhys deps u.auth := by
        unfold ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; cases u.auth <;> rfl
      have heqS : ekSentCt1RecvFromPbSlotsNeed deps u = optCallAuthSlots deps u.auth := by
        unfold ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; cases u.auth <;> rfl
      have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
      have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
      iApply (arm3_b214 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail uc up _ pa1 sa1 hsret herr hpa_fin hsa_fin)
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [OptEncHeap]
    iDestruct hekH as ⟨%cap0, %hcap0P, hcoreH⟩
    obtain ⟨hc0, hekW0_val⟩ := hcap0P; subst hekW0_val
    wp_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
    · clear hbr
      have hpa1_enc : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 := by
        simp only [optEncPhys, hsek] at hneedP; omega
      have hsa1_enc : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1 := by
        simp only [optEncSlots, hsek] at hneedS; omega
      have heqP : ekSentCt1RecvFromPbPhysNeed deps u = optCallAuthPhys deps u.auth := by
        unfold ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; cases u.auth <;> rfl
      have heqS : ekSentCt1RecvFromPbSlotsNeed deps u = optCallAuthSlots deps u.auth := by
        unfold ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; cases u.auth <;> rfl
      have hpa1_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - deps.encPhysNeed (pbToProtoPolyEncoder epb) := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq, optEncPhys, hsek]; omega
      have hsa1_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - deps.encSlotsNeed (pbToProtoPolyEncoder epb) := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq, optEncSlots, hsek]; omega
      iApply (arm3_b39 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u uc up epb cap0 pa1 sa1 pbBs ekTail48
        hab hsret hpbBs hek48 hc0 hpb huc_eq hucRes hsek hrsEk hpa1_enc hsa1_enc hpa1_fin hsa1_fin)
      iFrame!

/-- Helper for Arm 3 Block 37 (`B37`): copy `u` (104B), call `ekSentCt1RecvFromPbV2`, dispatch to `B156`/`B38`. -/
private theorem arm3_b37 (u : V1State.Unchunked.EkSentCt1Received) (capDk : Nat)
    (uTail96 ekTail48 : List (BitVec 8)) (ekW0 : BitVec 64) (Huc : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hu96 : uTail96.length = 96) (hek48 : ekTail48.length = 48)
    (hpb : pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail) (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hrepack : ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ∗ Huc) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u) :
    let uBs := leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full pbBs ∗ ptsToUninit (pbPtr + 0xa8#64) 56 ∗
      ptsToUninit (allocaBase 0) 1400 ∗
      ptsTo (allocaBase 0 + 1400#64) .full (readSlice pbBs 0 16) ∗
      ptsTo (allocaBase 0 + 1416#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      ptsTo (allocaBase 0 + 1432#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (allocaBase 0 + 1448#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (allocaBase 0 + 1464#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (allocaBase 0 + 1480#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (allocaBase 0 + 1496#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      ptsTo (allocaBase 0 + 1512#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      ptsTo (allocaBase 0 + 1528#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      ptsTo (allocaBase 0 + 1544#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0)) ∗
      ptsToUninit (allocaBase 0 + 1560#64) 752 ∗ ptsToUninit (allocaBase 1) 8 ∗
      Huc ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗ m.Heap physAvail slotsAvail) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 37 [.i64 pbPtr, .i64 (BitVec.ofNat 64 capDk), .i64 sretPtr] := by
  intro uBs pbBs
  set a0 := allocaBase 0
  have ha0_bnd : a0.toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  have hr0_len : (readSlice pbBs 0 16).length = 16 := readSlice_length (by omega)
  iStart as [#hctx hsretU hpb0 hpbBsP hpbTail ha0_0 hu1400 hu1416 hu1432 hu1448 hu1464 hu1480
    hu1496 hu1512 hu1528 hu1544 ha0_1560 ha1 hHuc hekH hheap]
  iCombine hsretU ha1 hekH as hKeepTop
  iCombine hpb0 hpbTail as hPbEnds
  iCombine hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544 as h1416s
  have hsp0 : ptsToUninit a0 1400 =
      (ptsToUninit a0 904 ∗ ptsToUninit (a0 + 904#64) 8 ∗ ptsToUninit (a0 + 912#64) 24 ∗
       ptsToUninit (a0 + 936#64) 16 ∗ ptsToUninit (a0 + 952#64) 16 ∗ ptsToUninit (a0 + 968#64) 16 ∗
       ptsToUninit (a0 + 984#64) 16 ∗ ptsToUninit (a0 + 1000#64) 8 ∗
       ptsToUninit (a0 + 1008#64) 392) := by
    rw [uninit_0_split a0 904 496, uninit_off_split a0 904 8 488, uninit_off_split a0 912 24 464,
      uninit_off_split a0 936 16 448, uninit_off_split a0 952 16 432, uninit_off_split a0 968 16 416,
      uninit_off_split a0 984 16 400, uninit_off_split a0 1000 8 392]
  rw [hsp0]; iDestruct ha0_0 as [ha0_904 [hu904 [hu912 [hu936 [hu952 [hu968 [hu984 [hu1000 ha0_1008]]]]]]]]
  iMaterialize hu912 as ⟨%u24, %hu24, h912⟩
  set b0 := (readSlice (readSlice pbBs 0 16) 8 1).headD 0#8
  have hu24_1 : (writeSlice u24 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hu24, List.length_singleton]; decide)).trans hu24
  have hu24_2 : (writeSlice (writeSlice u24 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24_1, leBytes128_length]; decide)).trans hu24_1
  have hsp1560 : ptsToUninit (a0 + 1560#64) 752 =
      (ptsToUninit (a0 + 1560#64) 336 ∗ ptsToUninit (a0 + 1896#64) 104 ∗ ptsToUninit (a0 + 2000#64) 312) := by
    rw [uninit_off_split a0 1560 336 416, uninit_off_split a0 1896 104 312]
  rw [hsp1560]; iDestruct ha0_1560 as [ha0_1560 [hu1896 ha0_2000]]
  iCombine ha0_1560 ha0_2000 as hGap1560
  iCombine ha0_904 ha0_1008 as hGap904
  iCombine hKeepTop hPbEnds hGap1560 hGap904 h1416s as hKeep
  wp_block
  iApply (wpOps_frame_opaque)
  iFrame [hKeep]
  iIntros %K' %hK'
  wp_steps
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x30, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x40, hpbBs
  v2_load_d hpbBsP, pbPtr + 8#64, pbBs, 0x60, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x20, hpbBs
  v2_storePairQ_d hu952, hu968, a0 + 952#64, a0 + 968#64
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x50, hpbBs
  v2_load_d hu1400, a0 + 1400#64, readSlice pbBs 0 16, 8, hr0_len
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x9, hpbBs
  v2_load_d hpbBsP, pbPtr + 8#64, pbBs, 0x18, hpbBs
  v2_store_d h912, a0 + 912#64, u24, 0, hu24
  v2_storeQ_d h912, a0 + 912#64, writeSlice u24 0 [b0], 1, hu24_1
  v2_store_d h912, a0 + 912#64, writeSlice (writeSlice u24 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0)), 16, hu24_2
  have hb0_eq : b0 = (BitVec.zeroExtend 32 ((readSlice (readSlice pbBs 0 16) 8 1).getD 0 0#8)).truncate 8 := by
    dsimp only [b0]; rw [zext32_trunc8, list_headD_eq_getD0]
  rw [hb0_eq]
  iDestruct (pack_u104_copy_v2 a0 (BitVec.ofNat 64 capDk) u24 uTail96 (leBytes64 ekW0 ++ ekTail48)
    hu24 hu96 (by simp [hek48])) with [hu904 h912 hu936 hu952 hu968 hu984 hu1000] as hu904All
  iDestruct (hrepack (a0 + 904#64) (add_ofNat_bound ha0_bnd (by decide))) with [hu904All hHuc] as huc904
  have heqP : ekSentCt1RecvFromPbPhysNeed deps u = optCallAuthPhys deps u.auth := by
    unfold ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; cases u.auth <;> rfl
  have heqS : ekSentCt1RecvFromPbSlotsNeed deps u = optCallAuthSlots deps u.auth := by
    unfold ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; cases u.auth <;> rfl
  have hneedP : ekSentCt1RecvFromPbPhysNeed deps u + optEncPhys deps v.sendingEk ≤ physAvail := by
    rw [heqP]; simpa [statesFromPbPhysNeed, hpb, huc_eq] using hphys
  have hneedS : ekSentCt1RecvFromPbSlotsNeed deps u + optEncSlots deps v.sendingEk ≤ slotsAvail := by
    rw [heqS]; simpa [statesFromPbSlotsNeed, hpb, huc_eq] using hslots
  iDestruct (ekSentCt1RecvFromPbV2_fnSpecAt deps hpl
    (hcode.trans (by dsimp only [SpqrStatesFromPbCodeCtx]; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)))
    (a0 + 1896#64) (a0 + 904#64) u physAvail slotsAvail
    (Or.inl (by simpa [V1StateAuthMaxOk, hpb, huc_eq] using hmax))) with [#hctx] as #hcallUc
  wp_call
  dsimp only [ekSentCt1RecvFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [hu1896 huc904 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, add_ofNat_bound ha0_bnd (by decide), add_ofNat_bound ha0_bnd (by decide), by omega, by omega⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hpa1P, hucOut, hu904u, hheap⟩
  obtain ⟨hpa1, hsa1⟩ := hpa1P
  rcases hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u with (err | p) | uc
  · dsimp only [EkSentCt1ReceivedResultOwn]
    iDestruct hucOut as ⟨%t72, %ht72P, htagErr, herrOwn, ht72p⟩
    obtain ⟨_, ht72⟩ := ht72P
    iDestruct (unpack_spqrErr_3u64_v2 ((a0 + 1896#64) + 8#64) err) with [herrOwn] as ⟨%w0, %w1, %w2, hw0p, hw1p, hw2p, hwit⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    dsimp only [ptsToU64]
    wp_steps
    iCombine htagErr hw0p hw1p hw2p ht72p as hErrSlots
    iCombine hwit hheap as hErrAux
    rw [hK']; iIntros hKeep
    iDestruct hKeep as [[[[hKeepTop hPbEnds] hGap1560] hGap904] h1416s]
    iDestruct h1416s as [[[[[[[[hu1416 hu1432] hu1448] hu1464] hu1480] hu1496] hu1512] hu1528] hu1544]
    iMod (split_1400_copy_v2 a0 uBs ekW0 ekTail48 huBs hek48) with
      [hu1400 hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544] as [hu1400u [h1504 h1512]]
    iDestruct hGap904 as [ha0_904 ha0_1008]
    iDestruct (uninit_off_merge2 a0 1008 392 104) with [ha0_1008 hu1400u] as ha0_1008
    iDestruct (uninit_merge2 a0 904 104) with [ha0_904 hu904u] as ha0_1008a
    iDestruct (uninit_merge2 a0 1008 496) with [ha0_1008a ha0_1008] as ha0_1504
    dsimp only [spqrStatesFromPb_ir_37]
    wp_branch hbr
    · clear hbr
      iDestruct hErrSlots as [[[[htagErr hw0p] hw1p] hw2p] ht72p]
      iDestruct hGap1560 as [ha0_1560 ha0_2000]
      iMod (ptsTo_uninit_of_full (a0 + 1896#64) (leBytes64 vecNoneNicheWord)) with [htagErr] as hu1896a
      iMod (ptsTo_uninit_of_full (a0 + 1904#64) (leBytes64 w0)) with [hw0p] as hu1904
      iMod (ptsTo_uninit_of_full (a0 + 1912#64) (leBytes64 w1)) with [hw1p] as hu1912
      iMod (ptsTo_uninit_of_full (a0 + 1920#64) (leBytes64 w2)) with [hw2p] as hu1920
      iMod (by simpa [ht72] using ptsTo_uninit_of_full (a0 + 1928#64) t72) with [ht72p] as hu1928
      have hm1560 : (ptsToUninit (a0 + 1560#64) 336 ∗ ptsToUninit (a0 + 1896#64) 8 ∗
          ptsToUninit (a0 + 1904#64) 8 ∗ ptsToUninit (a0 + 1912#64) 8 ∗
          ptsToUninit (a0 + 1920#64) 8 ∗ ptsToUninit (a0 + 1928#64) 72 ∗
          ptsToUninit (a0 + 2000#64) 312) ⊢ ptsToUninit (a0 + 1560#64) 752 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split a0 1560 336 416, uninit_off_split a0 1896 8 408,
          uninit_off_split a0 1904 8 400, uninit_off_split a0 1912 8 392,
          uninit_off_split a0 1920 8 384, uninit_off_split a0 1928 72 312]
      iDestruct (hm1560) with [ha0_1560 hu1896a hu1904 hu1912 hu1920 hu1928 ha0_2000] as ha0_1560'
      iMod (by simpa [hpbBs] using ptsTo_uninit_of_full (pbPtr + 8#64) pbBs) with [hpbBsP] as hpbMid
      iDestruct hPbEnds as [hpb0 hpbTail]
      have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 160 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) ⊢
          ptsToUninit pbPtr 0xe0 := by
        apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 160 56]
      iDestruct (hmpb) with [hpb0 hpbMid hpbTail] as hpbU
      iDestruct hKeepTop as [[hsretU ha1] hekH]
      iDestruct hErrAux as [hwit hheap]
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, hucRes, Bind.bind, Except.bind, Functor.map, Except.map]
      have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
      have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
      iApply (arm3_b156 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail ekW0 w0 w1 w2 ekTail48 err
        pa1 sa1 hab hsret hek48 herr hpa_fin hsa_fin)
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [EkSentCt1ReceivedResultOwn]
    iDestruct hucOut as %hF; exact hF.elim
  · dsimp only [EkSentCt1ReceivedResultOwn]
    iDestruct (unpack_ekSentUcOwn_v2 m (a0 + 1896#64) uc) with [hucOut] as
      ⟨%up, hcR, hbR, hlR, hcM, hbM, hlM, hcD, hbD, hlD, hcC, hbC, hlC, hep, hucH⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    wp_steps
    iCombine hcR hbR hlR hcM hbM hlM hcD hbD hlD hcC hbC hlC hep hucH as hUcAll
    rw [hK']; iIntros hKeep
    iDestruct hKeep as [[[[hKeepTop hPbEnds] hGap1560] hGap904] h1416s]
    iDestruct h1416s as [[[[[[[[hu1416 hu1432] hu1448] hu1464] hu1480] hu1496] hu1512] hu1528] hu1544]
    iMod (split_1400_copy_v2 a0 uBs ekW0 ekTail48 huBs hek48) with
      [hu1400 hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544] as [hu1400u [h1504 h1512]]
    iDestruct hGap904 as [ha0_904 ha0_1008]
    iDestruct (uninit_off_merge2 a0 1008 392 104) with [ha0_1008 hu1400u] as ha0_1008
    iDestruct (uninit_merge2 a0 904 104) with [ha0_904 hu904u] as ha0_1008a
    iDestruct (uninit_merge2 a0 1008 496) with [ha0_1008a ha0_1008] as ha0_1504
    dsimp only [spqrStatesFromPb_ir_37]
    wp_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 up.rk63 (by have := (addPState_eq_iff _ _).mp hbr; unfold vecNoneNicheWord; bv_omega)
    · clear hbr
      iDestruct hKeepTop as [[hsretU ha1] hekH]
      iDestruct hPbEnds as [hpb0 hpbTail]
      iDestruct hGap1560 as [ha0_1560 ha0_2000]
      iDestruct hUcAll as [[[[[[[[[[[[[hcR hbR] hlR] hcM] hbM] hlM] hcD] hbD] hlD] hcC] hbC] hlC] hep] hucH]
      have hrsEk (o n : Nat) (ho : o + n ≤ 48) : readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n := by
        unfold readSlice; dsimp only [pbBs]
        rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 0x70 + o - 104 = 8 + o by omega, List.drop_append, List.drop_eq_nil_of_le (by simp),
          List.nil_append, leBytes64_length, show 8 + o - 8 = o by omega]
      iApply (arm3_b38 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u uc up ekW0 pbBs ekTail48 pa1 sa1
        hab hsret hpbBs hek48 hpb huc_eq hucRes hrsEk hneedP hneedS hpa1 hsa1)
      iFrame!

/-- Arm 3 (`Ct1Received`, `B36`, 22 blocks) entry proof on `spqrStatesFromPbIR`. -/
theorem wp_arm3_ct1Received (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Received v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xa8#64) 56 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 36 [.i64 pbPtr, .i64 sretPtr] := by
  set a0 := allocaBase 0
  have ha0_bnd : a0.toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  dsimp only [ChunkedCt1ReceivedPBOwn]
  iStart as [#hctx hsretU hpb0 [%_h1 [hucPB hekPB]] hpbTail hheap ha0 ha1]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x70#64) v.sendingEk) with [hekPB] as
    ⟨%ekW0, %ekTail48, %hekP, hek0, hek48p, hekH⟩
  obtain ⟨_, hek48⟩ := hekP
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  -- Unpack OptUnchunkedEkSentCt1ReceivedPBOwn uniformly as uW0 (8B) + uTail96 (96B)
  have hucUnpack : OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ (uW0 : BitVec 64) (uTail96 : List (BitVec 8)) (H : SepProp),
        ⌜uTail96.length = 96 ∧
          (v.uc = none → uW0 = vecNoneNicheWord) ∧
          (∀ u, v.uc = some u → (∃ capDk < 2 ^ 63, uW0 = BitVec.ofNat 64 capDk) ∧
            ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
              (ptsTo dst .full (leBytes64 uW0 ++ uTail96) ∗ H) ⊢
                UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u)⌝ ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 uW0 ++ uTail96) ∗ H := by
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    rcases hv : v.uc with _ | u
    · dsimp only
      iStart as ⟨%t96, %htP, hw0, ht96⟩
      obtain ⟨_, ht96l⟩ := htP
      iExists vecNoneNicheWord; iExists t96; iExists emp
      iSplitL []; · iPureIntro; exact ⟨ht96l, fun _ => rfl, fun _ h => by cases h⟩
      dsimp only [ptsToU64]
      rw [ptsTo_append (by simp [ht96l]), leBytes64_length, show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega]
      iFrame!
    · dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
      iStart as [%_h0 [hdk [hct [hauth hep]]]]
      iDestruct (unpack_byteVecOwn m.Block (pbPtr + 8#64) u.dk) with [hdk] as ⟨%capDk, %dk16, %hdkP, hcDk, hdk16p, hdkH⟩
      iDestruct (unpack_byteVecOwn24 m.Block ((pbPtr + 8#64) + 0x18#64) u.ct1) with [hct] as ⟨%ct24, %hct24, hct24p, hctH⟩
      iDestruct (unpack_optProtoAuth m.Block ((pbPtr + 8#64) + 0x30#64) u.auth) with [hauth] as ⟨%au48, %hau48, hau48p, hauH⟩
      obtain ⟨hdk63, hdk16⟩ := hdkP
      set uTail96 := dk16 ++ ct24 ++ au48 ++ leBytes64 u.epoch
      have hu96 : uTail96.length = 96 := by simp [uTail96, hdk16, hct24, hau48]
      have hm : ∀ p : BitVec 64, ptsTo p .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) =
          (ptsToU64 p .full (BitVec.ofNat 64 capDk) ∗ ptsTo (p + 8#64) .full dk16 ∗
            ptsTo (p + 0x18#64) .full ct24 ∗ ptsTo (p + 0x30#64) .full au48 ∗ ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
        dsimp only [uTail96]; simp only [List.append_assoc]
        rw [ptsTo_append (by simp [hdk16, hct24, hau48]), leBytes64_length,
          ptsTo_append (by simp [hdk16, hct24, hau48]), hdk16,
          ptsTo_append (by simp [hct24, hau48]), hct24,
          ptsTo_append (by simp [hau48]), hau48]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      iExists (BitVec.ofNat 64 capDk); iExists uTail96
      iExists (ByteVecHeap m.Block u.dk (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) ∗
        ByteVecHeap m.Block u.ct1 ct24 ∗ OptProtoAuthHeap m.Block u.auth au48)
      iSplitL []
      · iPureIntro
        refine ⟨hu96, (fun h => by cases h), fun u' hu' => ?_⟩
        cases hu'
        refine ⟨⟨capDk, hdk63, rfl⟩, fun dst hdst => ?_⟩
        rw [hm dst]
        have hdk24 : (ptsToU64 dst .full (BitVec.ofNat 64 capDk) ∗ ptsTo (dst + 8#64) .full dk16) =
            ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) := by
          rw [ptsTo_append (by simp [hdk16]), leBytes64_length]; rfl
        iStart as [[hc [hd [hct [hau he]]]] [hdkH [hctH hauH]]]
        iSplitL []; · iPureIntro; exact hdst
        iSplitL [hc hd hdkH]
        · iApply (repack_byteVecOwn m.Block dst u.dk _ (by omega)); rw [← hdk24]; iFrame!
        iSplitL [hct hctH]
        · iApply (repack_byteVecOwn m.Block (dst + 0x18#64) u.ct1 ct24 (add_ofNat_bound hdst (by decide))); iFrame!
        iSplitL [hau hauH]
        · iApply (repack_optProtoAuth m.Block (dst + 0x30#64) u.auth au48 (add_ofNat_bound hdst (by decide))); iFrame!
        iExact he
      · rw [hm (pbPtr + 8#64)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *; iFrame!
  iDestruct (hucUnpack) with [hucPB] as ⟨%uW0, %uTail96, %Huc, %hucP, huBsP, hHuc⟩
  obtain ⟨hu96, hucNone, hucSome⟩ := hucP
  set uBs := leBytes64 uW0 ++ uTail96
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  set pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  have hmergePb : ∀ (uBs' : List (BitVec 8)), uBs'.length = 104 →
      (ptsTo (pbPtr + 8#64) .full uBs' ∗ ptsTo (pbPtr + 0x70#64) .full (leBytes64 ekW0) ∗
        ptsTo (pbPtr + 0x78#64) .full ekTail48) ⊢
        ptsTo (pbPtr + 8#64) .full (uBs' ++ (leBytes64 ekW0 ++ ekTail48)) := fun uBs' huBs' => by
    rw [ptsTo_append (by simp [huBs', hek48]), huBs',
      show (pbPtr + 8#64) + 104#64 = pbPtr + 0x70#64 by bv_omega,
      ptsTo_append (by simp [hek48]), leBytes64_length,
      show (pbPtr + 0x70#64) + 8#64 = pbPtr + 0x78#64 by bv_omega]
    iStart as [a [b c]]; iFrame!
  iDestruct (hmergePb uBs huBs) with [huBsP hek0 hek48p] as hpbBsP
  have ha0sp : ptsToUninit a0 2312 =
      (ptsToUninit a0 1400 ∗ ptsToUninit (a0 + 1400#64) 16 ∗ ptsToUninit (a0 + 1416#64) 16 ∗
       ptsToUninit (a0 + 1432#64) 16 ∗ ptsToUninit (a0 + 1448#64) 16 ∗ ptsToUninit (a0 + 1464#64) 16 ∗
       ptsToUninit (a0 + 1480#64) 16 ∗ ptsToUninit (a0 + 1496#64) 16 ∗ ptsToUninit (a0 + 1512#64) 16 ∗
       ptsToUninit (a0 + 1528#64) 16 ∗ ptsToUninit (a0 + 1544#64) 16 ∗ ptsToUninit (a0 + 1560#64) 752) := by
    rw [uninit_0_split a0 1400 912, uninit_off_split a0 1400 16 896, uninit_off_split a0 1416 16 880,
      uninit_off_split a0 1432 16 864, uninit_off_split a0 1448 16 848, uninit_off_split a0 1464 16 832,
      uninit_off_split a0 1480 16 816, uninit_off_split a0 1496 16 800, uninit_off_split a0 1512 16 784,
      uninit_off_split a0 1528 16 768, uninit_off_split a0 1544 16 752]
  rw [ha0sp]
  iDestruct ha0 as [ha0_0 [hu1400 [hu1416 [hu1432 [hu1448 [hu1464 [hu1480 [hu1496 [hu1512 [hu1528 [hu1544 ha0_1560]]]]]]]]]]]
  wp_steps
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x60, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x70, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x80, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x10, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x90, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x0, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x20, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x40, hpbBs
  have h1400_eq : leBytes128 (word128OfBytesLE (readSlice pbBs 0 16) 0) = readSlice pbBs 0 16 :=
    leBytes128_word128_readSlice16 pbBs 0 (by omega)
  rw [h1400_eq]
  have hr0_len : (readSlice pbBs 0 16).length = 16 := readSlice_length (by omega)
  v2_load_d hu1400, a0 + 1400#64, readSlice pbBs 0 16, 0, hr0_len
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x30, hpbBs
  v2_loadQ_d hpbBsP, pbPtr + 8#64, pbBs, 0x50, hpbBs
  have huW0_eq : word64OfBytesLE (readSlice (readSlice pbBs 0 16) 0 8) 0 = uW0 := by
    have hr8 : readSlice (readSlice pbBs 0 16) 0 8 = leBytes64 uW0 := by
      unfold readSlice; dsimp only [pbBs, uBs]
      rw [List.drop_zero, List.drop_zero, List.take_take, Nat.min_eq_left (by decide),
        List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [hr8, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [huW0_eq]
  dsimp only [spqrStatesFromPb_ir_36]
  rcases huc_eq : v.uc with _ | u
  · have huW0_val : uW0 = vecNoneNicheWord := hucNone huc_eq
    subst huW0_val
    wp_branch hbr
    · clear hbr
      wp_steps; dsimp only [spqrStatesFromPb_ir_155]; wp_jump
      iMod (split_1400_copy_v2 a0 uBs ekW0 ekTail48 huBs hek48) with
        [hu1400 hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544] as [hu1400u [h1504 h1512]]
      iDestruct (uninit_merge2 a0 1400 104) with [ha0_0 hu1400u] as ha0_1504
      iMod (by simpa [hpbBs] using ptsTo_uninit_of_full (pbPtr + 8#64) pbBs) with [hpbBsP] as hpbMid
      have hmpb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 160 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) ⊢
          ptsToUninit pbPtr 0xe0 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 160 56]
      iDestruct (hmpb) with [hpb0 hpbMid hpbTail] as hpbU
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm3_b156 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail ekW0 0#64 _ _ ekTail48 .stateDecode
        physAvail slotsAvail hab hsret hek48 herr (by omega) (by omega))
      iFrame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
    · exfalso; revert hbr; decide
  · obtain ⟨⟨capDk, hdk63, huW0_val⟩, hrepack⟩ := hucSome u huc_eq
    subst huW0_val
    wp_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 hdk63 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
    · clear hbr
      iApply (arm3_b37 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u capDk uTail96 ekTail48 ekW0 Huc
        hpl hcode hab hsret hu96 hek48 hpb huc_eq hmax hphys hslots hrepack)
      iFrame!

end Arm3


/-! ## 4. Arm 10: `Ct2Sampled` (`B73`, 32 blocks) -/

section Arm10

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
  (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
  (pb : V1State) (v : V1State.Chunked.Ct2Sampled) (physAvail slotsAvail : Nat)

omit [SepPersistent ctx] in
private theorem arm10_b90 (w20 : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8 ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 90 [.i64 sretPtr, .i64 0#64, .i64 w20] := by
  iStart as [hsretU hpbU ha0 ha1 hheap]
  have hsp : ptsToUninit sretPtr 0x3a0 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 0x380) := by
    rw [uninit_0_split sretPtr 8 0x398, uninit_off_split sretPtr 8 8 0x390,
      uninit_off_split sretPtr 16 16 0x380]
  rw [hsp]; iDestruct hsretU as [hs0 [hs8 [hs16 hsTail]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_90]; wp_jump
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa hsret herr hpa hsa)
  iFrame!
  iApply (pack_stateDecode_3u64 sretPtr vecNoneNicheWord w20 hsret); iFrame!

private theorem arm10_b88 (w22 : BitVec 64) (src48 : List (BitVec 8))
    (hpb_bnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (h48 : src48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ptsTo (pbPtr + 8#64) .full (leBytes64 w22) ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8 ∗ m.Heap physAvail slotsAvail) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 88 [.i64 w22, .i64 sretPtr, .i64 (pbPtr + 8#64)] := by
  iStart as [#hctx hsretU hpb0 hw22 h48p hekH hpbTail ha0 ha1 hheap]
  have hp8_bnd : (pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  wp_steps; dsimp only [spqrStatesFromPb_ir_88]
  rcases hsnd : v.sendingCt2 with _ | epb
  · dsimp only [OptEncHeap]; iDestruct hekH as %hw; subst hw
    wp_branch hbr
    · clear hbr
      iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 vecNoneNicheWord)) with [hw22] as hw22u
      iMod (by simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x10#64) src48) with [h48p] as h48u
      have hm : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 8 ∗
          ptsToUninit (pbPtr + 0x10#64) 48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0) ⊢ ptsToUninit pbPtr 0xe0 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 8 208, uninit_off_split pbPtr 16 48 160]
      iDestruct (hm) with [hpb0 hw22u h48u hpbTail] as hpbU
      iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ physAvail slotsAvail hsret herr (by omega) (by omega))
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [OptEncHeap]; iDestruct hekH as ⟨%cap0, %hcP, hcore⟩
    obtain ⟨hc0, hw⟩ := hcP; subst hw
    wp_branch hbr
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
    · clear hbr
      have hre := repack_optPolyEnc_some_of_cap m.Block (pbPtr + 8#64) epb cap0 src48 hp8_bnd h48 hc0
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
      iDestruct (hre) with [hw22 h48p hcore] as hproto
      wp_steps
      iDestruct (dropProtoPolyEncV2_fnSpecAt deps (pbPtr + 8#64) (pbToProtoPolyEncoder epb) physAvail slotsAvail) with [#hctx] as #hdrop
      wp_call
      dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, AbiVal.as64]
      iSplitL [hproto hheap]
      · iSplitL []; · iPureIntro; exact ⟨rfl, hp8_bnd⟩
        iFrame!
      iIntros ⟨%pa', %hpa', hp8u, hheap⟩
      wp_steps; dsimp only [spqrStatesFromPb_ir_89]; wp_jump
      have hm : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 56 ∗
          ptsToUninit (pbPtr + 0x40#64) 0xa0) ⊢ ptsToUninit pbPtr 0xe0 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split pbPtr 8 216, uninit_off_split pbPtr 8 56 160]
      iDestruct (hm) with [hpb0 hp8u hpbTail] as hpbU
      iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ pa' slotsAvail hsret herr (by omega) (by omega))
      iFrame!

private theorem arm10_err_mk_tail (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmk63 : a.macKey.length < 2 ^ 63)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 342 [.i64 sretPtr] := by
  iStart as [#hctx hsretU hpbU ha0a h200 ha0m h232 ha0b ha1 hcmk hheap]
  iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hcmk] as [%hmkP hmkH]
  obtain ⟨hmkNe, _, _⟩ := hmkP
  have hclean : ∀ w918 : BitVec 64,
      (ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 w918)) ⊢
      |==> (ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) := by
    intro w918
    iStart as [a [b [c [d [e f]]]]]
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 200#64) (leBytes64 dstMk)) with [b] as bu
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 dstRk)) with [d] as du
    iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w918)) with [f] as fu
    iModIntro
    have hm : (ptsToUninit (allocaBase 0) 200 ∗ ptsToUninit (allocaBase 0 + 200#64) 8 ∗
        ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
        ptsToUninit (allocaBase 0 + 240#64) 2072) ⊢ ptsToUninit (allocaBase 0) 2312 := by
      apply Entails.of_eq; symm
      rw [uninit_0_split (allocaBase 0) 200 2112, uninit_off_split (allocaBase 0) 200 8 2104,
        uninit_off_split (allocaBase 0) 208 24 2080, uninit_off_split (allocaBase 0) 232 8 2072]
    iDestruct (hm) with [a bu c du e] as ha0; iFrame!
  wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_342]
  wp_branch hbr
  · have hmk0 : a.macKey.length = 0 := nat_eq_zero_of_ofNat64_beq hmk63 hbr
    simp only [hmk0, ↓reduceIte]
    wp_steps; dsimp only [spqrStatesFromPb_ir_262]; wp_jump
    iMod (hclean _) with [ha0a h200 ha0m h232 ha0b ha1] as [ha0 ha1u]
    iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ pa sa hsret herr hpa hsa)
    iFrame!
  · have hmkNz : a.macKey.length ≠ 0 := fun h => by simp [h] at hbr
    simp only [hmkNz, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps dstMk a.macKey.length pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hmkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, hmkNe⟩
      iDestruct hmkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_343]; wp_jump
    iMod (hclean _) with [ha0a h200 ha0m h232 ha0b ha1] as [ha0 ha1u]
    iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ pa sa hsret herr hpa hsa)
    iFrame!

private theorem arm10_err_b340 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 340 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 sretPtr] := by
  iStart as [#hctx hsretU hpbU ha0a h200 ha0m h232 ha0b ha1 hcrk hcmk hheap]
  iMod (reclaim_clonedVecBuf m dstRk a.rootKey) with [hcrk] as [%hrkP hrkH]
  obtain ⟨hrkNe, _, _⟩ := hrkP
  wp_steps; dsimp only [spqrStatesFromPb_ir_340]
  wp_branch hbr
  · have hrk0 : a.rootKey.length = 0 := nat_eq_zero_of_ofNat64_beq hrk63 hbr
    simp only [hrk0, ↓reduceIte]
    iApply (arm10_err_mk_tail deps allocaBase pbPtr sretPtr pb physAvail slotsAvail dstRk dstMk a pa sa hsret hmk63 herr hpa hsa)
    iFrame!
  · have hrkNz : a.rootKey.length ≠ 0 := fun h => by simp [h] at hbr
    simp only [hrkNz, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps dstRk a.rootKey.length pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, hrkNe⟩
      iDestruct hrkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_341]; wp_jump
    iApply (arm10_err_mk_tail deps allocaBase pbPtr sretPtr pb physAvail slotsAvail dstRk dstMk a pa sa hsret hmk63 herr hpa hsa)
    iFrame!

private theorem arm10_err_b259 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 259 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 sretPtr] := by
  iStart as [#hctx hsretU hpbU ha0a h200 ha0m h232 ha0b ha1 hcrk hcmk hheap]
  iMod (reclaim_clonedVecBuf m dstRk a.rootKey) with [hcrk] as [%hrkP hrkH]
  iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hcmk] as [%hmkP hmkH]
  obtain ⟨hrkNe, _, _⟩ := hrkP; obtain ⟨hmkNe, _, _⟩ := hmkP
  have h261 : (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
      m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 261 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 sretPtr] := by
    iStart as [#hctx hsretU hpbU ha0a h200 ha0m h232 ha0b ha1 hmkH hheap]
    have hclean : ∀ w918 : BitVec 64,
        (ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
        ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
        ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
        ptsTo (allocaBase 1) .full (leBytes64 w918)) ⊢
        |==> (ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) := by
      intro w918
      iStart as [a [b [c [d [e f]]]]]
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 200#64) (leBytes64 dstMk)) with [b] as bu
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 dstRk)) with [d] as du
      iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w918)) with [f] as fu
      iModIntro
      have hm : (ptsToUninit (allocaBase 0) 200 ∗ ptsToUninit (allocaBase 0 + 200#64) 8 ∗
          ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsToUninit (allocaBase 0 + 232#64) 8 ∗
          ptsToUninit (allocaBase 0 + 240#64) 2072) ⊢ ptsToUninit (allocaBase 0) 2312 := by
        apply Entails.of_eq; symm
        rw [uninit_0_split (allocaBase 0) 200 2112, uninit_off_split (allocaBase 0) 200 8 2104,
          uninit_off_split (allocaBase 0) 208 24 2080, uninit_off_split (allocaBase 0) 232 8 2072]
      iDestruct (hm) with [a bu c du e] as ha0; iFrame!
    wp_steps; dsimp only [spqrStatesFromPb_ir_261]
    wp_branch hbr
    · have hmkNz : a.macKey.length ≠ 0 := fun h => by simp [h] at hbr
      simp only [hmkNz, ↓reduceIte]
      wp_steps
      iDestruct (deallocV2_fnSpecAt deps dstMk a.macKey.length pa sa) with [#hctx] as #hde
      wp_call
      dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
      iSplitL [hmkH hheap]
      · iSplitL []; · iPureIntro; exact ⟨rfl, hmkNe⟩
        iDestruct hmkH as [h1 h2]; iFrame!
      iIntros hheap
      wp_steps; dsimp only [spqrStatesFromPb_ir_343]; wp_jump
      iMod (hclean _) with [ha0a h200 ha0m h232 ha0b ha1] as [ha0 ha1u]
      iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ pa sa hsret herr hpa hsa)
      iFrame!
    · have hmk0 : a.macKey.length = 0 := by
        have h1 : BitVec.ofNat 64 a.macKey.length = 0#64 := by simpa using hbr
        exact nat_eq_zero_of_ofNat64_beq hmk63 (by simp [h1])
      simp only [hmk0, ↓reduceIte]
      wp_steps; dsimp only [spqrStatesFromPb_ir_262]; wp_jump
      iMod (hclean _) with [ha0a h200 ha0m h232 ha0b ha1] as [ha0 ha1u]
      iApply (arm10_b90 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail _ pa sa hsret herr hpa hsa)
      iFrame!
  wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_259]
  wp_branch hbr
  · have hrk0 : a.rootKey.length = 0 := nat_eq_zero_of_ofNat64_beq hrk63 hbr
    simp only [hrk0, ↓reduceIte]
    iApply (h261); iFrame!
  · have hrkNz : a.rootKey.length ≠ 0 := fun h => by simp [h] at hbr
    simp only [hrkNz, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps dstRk a.rootKey.length pa sa) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, hrkNe⟩
      iDestruct hrkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_260]; wp_jump
    iApply (h261); iFrame!

private theorem arm10_pack_ok_v2 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 dstRk dstMk : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hsnd : v.sendingCt2 = some epb) (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hx20 : rb.x20 = 12#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 a.macKey.length) (hx10 : rb.x10 = dstMk)
    (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = u.epoch) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct2Sampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a }, sending_ct2 := enc }) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
      huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
      encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencPb, Except.mapError,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
  have hmk := pack_cloned_byteVec m (sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
  have htail := pack_tail_1d0 sretPtr rb.x22 rb.x2 rb.x27 rb.x14 wd8 rb.x17 rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, ChunkedCt2SampledOwn,
    UnchunkedCt2SentOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [henc]; sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 464⌝ ∗ ptsToU64 sretPtr .full 12#64 ∗
    (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
      ((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full a.rootKey ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full a.macKey) ∗
        ptsToU64 (sretPtr + 0x1c8#64) .full u.epoch)) ∗ ptsTo (sretPtr + 0x1d0#64) .full tail by sep_perm) ?_
  refine pure_sepConj_elim_left fun htl => pure_sepConj_intro_left ⟨hsret, htl⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_))
  refine sepConj_mono_right _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_)
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) Entails.rfl)

private theorem arm10_b348 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dstRk dstMk w22 : BitVec 64) (pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hsnd : v.sendingCt2 = some epb) (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 24 ∗ ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 1656 ∗
      ptsTo (allocaBase 0 + 1896#64) .full (leBytes64 (polyEncTag64 enc)) ∗
      ptsTo (allocaBase 0 + 1904#64) .full (core388 ++ pad4) ∗
      ptsToUninit (allocaBase 0 + 2296#64) 16 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 348 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 sretPtr, .i64 (polyEncTag64 enc),
             .i64 u.epoch, .i64 w22] := by
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  iStart as [#hctx hsretU hpbU ha0_0 h200 ha0_208 h232 ha0_240 h1896 hsrc hg2296 ha1 hencH hcrk hcmk hheap]
  v2_split_u ha0_0, (allocaBase 0), [140, 4, 16, 8, 12, 4, 8, 8] => [hg0 [hu140 [hg144 [hu160 [hg168 [hu180 [hu184 hg192]]]]]]]
  v2_split_uo ha0_208, (allocaBase 0), 208, [8, 16] => [hu208 hg216]
  rw [split_a0_240_stage (allocaBase 0)]
  iDestruct ha0_240 as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696 [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880 [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩
  iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
  iCombine hsretU hpbU hg0 hu140 hg144 hg168 hg216 h232 hg240 hu248 hg576 hg848 hg904 hencH hcrk hcmk hheap hu160 hg192 hu208 hu584 hu880 h1896 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_348
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K348 %hK348
  v2_auto_steps
  rw [hK348]; clear hK348; iIntros hKeep; v2_term spqrStatesFromPb_ir_348; v2_jump_fast
  v2_block spqrStatesFromPb_ir_349
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K349 %hK349
  v2_auto_steps; wp_steps
  rw [hK349]; clear hK349; iIntros hKeep; v2_term spqrStatesFromPb_ir_349; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[hsretU hpbU] hg0] hu140] hg144] hg168] hg216] h232] hg240] hu248] hg576] hg848] hg904] hencH] hcrk] hcmk] hheap] hu160] hg192] hu208] hu584] hu880] h1896] hg2296]
  iMaterialize hu584 as ⟨%u250, %hu250, h584⟩
  iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
  simp only [list_headD_eq_getD0]
  iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
  iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 h1896 hsrc hg2296 as hP2
  iCombine hP1 hP2 as hStg
  iMod (v2_enc392_stage_finish_L (allocaBase 0) (polyEncTag64 enc) u250 u360lo u360m u360hi src392 hu250 hlo hu360m hhi h392) with
    [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
  obtain ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩ := hsP
  v2_forget64 h200, (allocaBase 0 + 200#64) => hu200
  iDestruct (uninit_off_merge2 (allocaBase 0) 192 8 8) with [hg192 hu200] as hg192'
  iMaterialize hu160 as ⟨%ba8, %hba8, hba8p⟩
  iMaterialize hu208 as ⟨%bd8, %hbd8, hbd8p⟩
  iDestruct (ptsTo_bytes8_eq_u64 (allocaBase 0 + 160#64) ba8 hba8) with [hba8p] as hwa8p
  iDestruct (ptsTo_bytes8_eq_u64 (allocaBase 0 + 208#64) bd8 hbd8) with [hbd8p] as hwd8p
  iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩
  iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE ba8 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 a.macKey.length) (word64OfBytesLE bd8 0) dstRk
    s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)
    pb physAvail slotsAvail pa sa
    hab hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · refine arm10_pack_ok_v2 sretPtr pb v u a epb enc core388 pad4 _ b94 _ _ _ _ _ s100 s250 s360 s770 _ dstRk dstMk
      hsret hcore hpad4 hs100 hs250l hs360l hs770l hpb huc hauth hsnd hencPb (by dsimp only [mkOk429Regs]; decide)
      (polyEncTag64_trunc32 enc) ?_ rfl rfl rfl rfl rfl rfl rfl
    rw [hsrc_def]
    refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
      rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
      (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl

private theorem arm10_b258 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (epb : PolynomialEncoder) (dstRk dstMk : BitVec 64) (src48 : List (BitVec 8))
    (cap0 pa2 sa2 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (h48 : src48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hsnd : v.sendingCt2 = some epb)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (hpa2 : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa2)
    (hsa2 : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa2)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      StatesFromPbReloc.ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (List.take 44 src48) ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 258 [.i64 pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 (BitVec.ofNat 64 a.rootKey.length),
             .i64 sretPtr, .i64 u.epoch] := by
  set a0 := allocaBase 0
  have ha0_bnd : a0.toNat + 2312 ≤ 2 ^ 64 := le_trans (hab 0 2312 rfl).2 (by decide)
  iStart as [#hctx hsretU hpb0 h48p hcoreH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232 ha0_240 ha1 hcrk hcmk hheap]
  have hsp240 : ptsToUninit (a0 + 240#64) 2072 =
      (ptsToUninit (a0 + 240#64) 1160 ∗ ptsToUninit (a0 + 1400#64) 8 ∗ ptsToUninit (a0 + 1408#64) 24 ∗
       ptsToUninit (a0 + 1432#64) 16 ∗ ptsToUninit (a0 + 1448#64) 8 ∗ ptsToUninit (a0 + 1456#64) 440 ∗
       ptsToUninit (a0 + 1896#64) 400 ∗ ptsToUninit (a0 + 2296#64) 16) := by
    rw [uninit_off_split a0 240 1160 912, uninit_off_split a0 1400 8 904, uninit_off_split a0 1408 24 880,
      uninit_off_split a0 1432 16 864, uninit_off_split a0 1448 8 856, uninit_off_split a0 1456 440 416,
      uninit_off_split a0 1896 400 16]
  rw [hsp240]; iDestruct ha0_240 as [ha0_240 [hu1400 [hu1408 [hu1432 [hu1448 [ha0_1456 [hu1896 hg2296]]]]]]]
  iMaterialize hu1408 as ⟨%u24e, %hu24e, h1408⟩
  set b0 := (readSlice src48 0 1)[0]?.getD 0#8
  have hu24e_1 : (writeSlice u24e 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hu24e, List.length_singleton]; decide)).trans hu24e
  have hu24e_2 : (writeSlice (writeSlice u24e 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24e_1, leBytes128_length]; decide)).trans hu24e_1
  set R258 : SepProp :=
    ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0x10 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
    ptsToUninit a0 200 ∗ ptsTo (a0 + 200#64) .full (leBytes64 dstMk) ∗
    ptsToUninit (a0 + 208#64) 16 ∗ ptsToUninit (a0 + 228#64) 4 ∗
    ptsTo (a0 + 232#64) .full (leBytes64 dstRk) ∗ ptsToUninit (a0 + 240#64) 1160 ∗
    ptsToUninit (a0 + 1456#64) 440 ∗ ptsToUninit (a0 + 2296#64) 16 ∗
    ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
    ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey
  wp_block
  iApply (wpOps_run_opaque R258)
  iSplitL [hsretU hpb0 hpbTail ha0_0 h200 ha0_208 ha0_228 h232 ha0_240 ha0_1456 hg2296 ha1 hcrk hcmk]
  · dsimp only [R258]; iFrame!
  iIntros %K' %hK'
  wp_steps
  v2_load_d h48p, pbPtr + 0x10#64, src48, 40, h48
  v2_loadQ_d h48p, pbPtr + 0x10#64, src48, 24, h48
  v2_loadQ_d h48p, pbPtr + 0x10#64, src48, 1, h48
  v2_store_d h1408, a0 + 1408#64, u24e, 0, hu24e
  v2_load_d h48p, pbPtr + 0x10#64, src48, 16, h48
  v2_storeQ_d h1408, a0 + 1408#64, writeSlice u24e 0 [b0], 1, hu24e_1
  v2_store_d h1408, a0 + 1408#64, writeSlice (writeSlice u24e 0 [b0]) 1 (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)), 16, hu24e_2
  have hb0_eq : b0 = (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8)).truncate 8 := by
    dsimp only [b0]; rw [zext32_trunc8, List.getD_eq_getElem?_getD]
  rw [hb0_eq]
  have hpk := pack_ek48_copy_v2 (a0 + 1408#64) u24e src48 hu24e h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iDestruct (hpk) with [h1408 hu1432 hu1448] as h1408All
  have hre := repack_optPolyEnc_some_of_cap m.Block (a0 + 1400#64) epb cap0 src48
    (add_ofNat_bound ha0_bnd (by decide)) h48 hc0
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
  iDestruct (hre) with [hu1400 h1408All hcoreH] as hproto1400
  iMod (ptsTo_uninit_of_full (a0 + 224#64) (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8)))) with [h224] as h224u
  iMod (by simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x10#64) src48) with [h48p] as h48u
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt deps (a0 + 1896#64) (a0 + 1400#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2) with [#hctx] as #hcallEnc
  wp_call
  dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [hu1896 hproto1400 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hencPb, add_ofNat_bound ha0_bnd (by decide), add_ofNat_bound ha0_bnd (by decide), hpa2, hsa2⟩
    · iFrame!
  iIntros ⟨%pa3, %sa3, %hpa3P, hencOut, hu1400u, hheap⟩
  obtain ⟨hpa3, hsa3⟩ := hpa3P
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    iDestruct hencOut as [%_he1 [htag2 [hpe hrest]]]
    wp_steps
    rw [hK']; iIntros hR258; dsimp only [R258]
    iDestruct hR258 as [hsretU [hpb0 [hpbTail [ha0_0 [h200 [ha0_208 [ha0_228 [h232 [ha0_240 [ha0_1456 [hg2296 [ha1 [hcrk hcmk]]]]]]]]]]]]]
    have hmpb : (ptsToUninit pbPtr 0x10 ∗ ptsToUninit (pbPtr + 0x10#64) 48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0) ⊢ ptsToUninit pbPtr 0xe0 := by
      apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 16 208, uninit_off_split pbPtr 16 48 160]
    have hm208 : (ptsToUninit (a0 + 208#64) 16 ∗ ptsToUninit (a0 + 224#64) 4 ∗ ptsToUninit (a0 + 228#64) 4) ⊢ ptsToUninit (a0 + 208#64) 24 := by
      apply Entails.of_eq; symm; rw [uninit_off_split a0 208 16 8, uninit_off_split a0 224 4 4]
    have hm240_1896 : (ptsToUninit (a0 + 240#64) 1160 ∗ ptsToUninit (a0 + 1400#64) 56 ∗
        ptsToUninit (a0 + 1456#64) 440) ⊢ ptsToUninit (a0 + 240#64) 1656 := by
      apply Entails.of_eq; symm
      rw [uninit_off_split a0 240 1160 496, uninit_off_split a0 1400 56 440]
    iDestruct (hmpb) with [hpb0 h48u hpbTail] as hpbU
    iDestruct (hm208) with [ha0_208 h224u ha0_228] as ha0_208'
    iDestruct (hm240_1896) with [ha0_240 hu1400u ha0_1456] as ha0_240'
    dsimp only [spqrStatesFromPb_ir_258]
    wp_branch hbr
    · exfalso; revert hbr; decide
    · clear hbr
      iMod (ptsTo_uninit_of_full (a0 + 1896#64) (leBytes64 2#64)) with [htag2] as ht2u
      iMod (ptsTo_uninit_of_full (a0 + 1904#64) [StatesDefs.polyErrTagByte polyErr]) with [hpe] as hpeu
      have hm400 : (ptsToUninit (a0 + 1896#64) 8 ∗ ptsToUninit (a0 + 1904#64) 1 ∗
          ptsToUninit (a0 + 1905#64) 391) ⊢ ptsToUninit (a0 + 1896#64) 400 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split a0 1896 8 392, uninit_off_split a0 1904 1 391]
      iDestruct (hm400) with [ht2u hpeu hrest] as hu1896'
      iDestruct (uninit_off_merge2 a0 1896 400 16) with [hu1896' hg2296] as ha0_1896
      iDestruct (uninit_off_merge2 a0 240 1656 416) with [ha0_240' ha0_1896] as ha0_240all
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
          encoderFromPbStateDecode, hsnd, spqrPolyApi, hencPb, Except.mapError,
          CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm10_err_b259 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail dstRk dstMk a pa3 sa3 hsret hrk63 hmk63 herr (by omega) (by omega))
      iFrame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (unpack_polyEncoderTag64 m.Block (a0 + 1896#64) enc) with [hencOut] as
      ⟨%core388, %pad4, %hcpP, htagP, hcoreP, hpad4p, hencH⟩
    obtain ⟨_, hcore, hpad4⟩ := hcpP
    have hm392 : (ptsTo (a0 + 1896#64 + 8#64) .full core388 ∗ ptsTo (a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    iDestruct (hm392) with [hcoreP hpad4p] as hsrc392
    dsimp only [ptsToU64]
    wp_steps
    rw [hK']; iIntros hR258; dsimp only [R258]
    iDestruct hR258 as [hsretU [hpb0 [hpbTail [ha0_0 [h200 [ha0_208 [ha0_228 [h232 [ha0_240 [ha0_1456 [hg2296 [ha1 [hcrk hcmk]]]]]]]]]]]]]
    have hmpb : (ptsToUninit pbPtr 0x10 ∗ ptsToUninit (pbPtr + 0x10#64) 48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0) ⊢ ptsToUninit pbPtr 0xe0 := by
      apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 16 208, uninit_off_split pbPtr 16 48 160]
    have hm208 : (ptsToUninit (a0 + 208#64) 16 ∗ ptsToUninit (a0 + 224#64) 4 ∗ ptsToUninit (a0 + 228#64) 4) ⊢ ptsToUninit (a0 + 208#64) 24 := by
      apply Entails.of_eq; symm; rw [uninit_off_split a0 208 16 8, uninit_off_split a0 224 4 4]
    have hm240_1896 : (ptsToUninit (a0 + 240#64) 1160 ∗ ptsToUninit (a0 + 1400#64) 56 ∗
        ptsToUninit (a0 + 1456#64) 440) ⊢ ptsToUninit (a0 + 240#64) 1656 := by
      apply Entails.of_eq; symm
      rw [uninit_off_split a0 240 1160 496, uninit_off_split a0 1400 56 440]
    iDestruct (hmpb) with [hpb0 h48u hpbTail] as hpbU
    iDestruct (hm208) with [ha0_208 h224u ha0_228] as ha0_208'
    iDestruct (hm240_1896) with [ha0_240 hu1400u ha0_1456] as ha0_240'
    dsimp only [spqrStatesFromPb_ir_258]
    wp_branch hbr
    · clear hbr
      iApply (arm10_b348 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a epb enc core388 pad4
        dstRk dstMk (BitVec.ofNat 64 cap0) pa3 sa3 hab hsret hcore hpad4 hpb huc hauth hsnd hencPb (by omega) (by omega))
      iFrame!
    · exfalso
      have hne : polyEncTag64 enc ≠ 2#64 := fun h => by
        have := polyEncTag64_ne_two enc; simp [h] at this
      have heq : polyEncTag64 enc = 2#64 := by
        have h1 : ¬ (Arm64.ConditionHolds .NE (AtomSep.subPState (polyEncTag64 enc) 2#64) = true) := by simpa using hbr
        rw [subPState_ne_iff] at h1; exact Classical.not_not.mp h1
      exact hne heq

private theorem arm10_b256 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (dstRk dstMk w22 : BitVec 64) (src48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (h48 : src48.length = 48)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk63 : a.macKey.length < 2 ^ 63)
    (hpa2 : optEncPhys deps v.sendingCt2 ≤ pa2) (hsa2 : optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingCt2)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingCt2) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsToUninit (allocaBase 0 + 240#64) 2072 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 256 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w22, .i64 (pbPtr + 8#64),
             .i64 pbPtr, .i64 sretPtr, .i64 u.epoch] := by
  set a0 := allocaBase 0
  iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232 ha0_240 ha1 hcrk hcmk hheap]
  wp_steps; dsimp only [spqrStatesFromPb_ir_256]
  wp_branch hdead
  · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 (by have := (addPState_eq_iff _ _).mp hdead; bv_omega)
  · clear hdead
    wp_steps; dsimp only [spqrStatesFromPb_ir_257]
    rcases hsnd : v.sendingCt2 with _ | epb
    · dsimp only [OptEncHeap]; iDestruct hekH as %hw; subst hw
      wp_branch hbr
      · clear hbr
        iMod (ptsTo_uninit_of_full (a0 + 224#64) (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8)))) with [h224] as h224u
        iMod (by simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x10#64) src48) with [h48p] as h48u
        have hmpb : (ptsToUninit pbPtr 0x10 ∗ ptsToUninit (pbPtr + 0x10#64) 48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0) ⊢ ptsToUninit pbPtr 0xe0 := by
          apply Entails.of_eq; symm; rw [uninit_0_split pbPtr 16 208, uninit_off_split pbPtr 16 48 160]
        have hm208 : (ptsToUninit (a0 + 208#64) 16 ∗ ptsToUninit (a0 + 224#64) 4 ∗ ptsToUninit (a0 + 228#64) 4) ⊢ ptsToUninit (a0 + 208#64) 24 := by
          apply Entails.of_eq; symm; rw [uninit_off_split a0 208 16 8, uninit_off_split a0 224 4 4]
        iDestruct (hmpb) with [hpb0 h48u hpbTail] as hpbU
        iDestruct (hm208) with [ha0_208 h224u ha0_228] as ha0_208'
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
            encoderFromPbStateDecode, hsnd, spqrPolyApi, Bind.bind, Except.bind, Functor.map, Except.map]
        simp only [optEncPhys, optEncSlots, hsnd, Nat.sub_zero] at hpa_fin hsa_fin
        iApply (arm10_err_b340 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail dstRk dstMk a pa2 sa2 hsret hrk63 hmk63 herr hpa_fin hsa_fin)
        iFrame!
      · exfalso; revert hbr; decide
    · dsimp only [OptEncHeap]; iDestruct hekH as ⟨%cap0, %hcP, hcoreH⟩
      obtain ⟨hc0, hw⟩ := hcP; subst hw
      wp_branch hbr
      · exfalso; exact ofNat64_ne_nicheMinus1 hc0 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
      · clear hbr
        simp only [optEncPhys, optEncSlots, hsnd] at hpa2 hsa2 hpa_fin hsa_fin
        iApply (arm10_b258 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a epb dstRk dstMk src48 cap0 pa2 sa2
          hab hsret h48 hc0 hpb huc hauth hsnd hrk63 hmk63 hpa2 hsa2 hpa_fin hsa_fin)
        simp only [List.getD_eq_getElem?_getD]; iFrame!

private theorem arm10_b252 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (dstRk dstMk ptrRk ptrMk w22 : BitVec 64) (src48 : List (BitVec 8))
    (capRk capMk pa2 sa2 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (h48 : src48.length = 48)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_le : a.rootKey.length ≤ capRk) (hrk63 : capRk < 2 ^ 63) (hrk_ne : ptrRk ≠ 0#64)
    (hmk_le : a.macKey.length ≤ capMk) (hmk63 : capMk < 2 ^ 63) (hmk_ne : ptrMk ≠ 0#64)
    (hpa2 : optEncPhys deps v.sendingCt2 ≤ pa2) (hsa2 : optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingCt2)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingCt2) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 ptrMk) ∗
      ptsToUninit (allocaBase 0 + 248#64) 2064 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      (if capRk = 0 then emp else ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk) ∗
      (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 252 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 capRk),
             .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk), .i64 ptrRk, .i64 w22,
             .i64 (pbPtr + 8#64), .i64 pbPtr, .i64 sretPtr] := by
  iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232 h240 ha0_248 ha1 hrkH hmkH hcrk hcmk hheap]
  have h254 : (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsTo (allocaBase 0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 ptrMk) ∗
      ptsToUninit (allocaBase 0 + 248#64) 2064 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 254 [.i64 u.epoch, .i64 (BitVec.ofNat 64 capMk), .i64 (BitVec.ofNat 64 a.rootKey.length),
             .i64 w22, .i64 (pbPtr + 8#64), .i64 pbPtr, .i64 sretPtr] := by
    iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232 h240 ha0_248 ha1 hmkH hcrk hcmk hheap]
    wp_steps; dsimp only [spqrStatesFromPb_ir_254]
    wp_branch hbr
    · have h0 : capMk = 0 := nat_eq_zero_of_ofNat64_beq hmk63 hbr
      simp only [h0, ↓reduceIte]
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 ptrMk)) with [h240] as h240u
      iDestruct (uninit_off_merge2 (allocaBase 0) 240 8 2064) with [h240u ha0_248] as ha0_240
      iApply (arm10_b256 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a dstRk dstMk w22 src48
        pa2 sa2 hab hsret h48 hpb huc hauth (by omega) (by omega) hpa2 hsa2 hpa_fin hsa_fin)
      iFrame!
    · have hne : capMk ≠ 0 := fun h => by simp [h] at hbr
      simp only [hne, ↓reduceIte]
      wp_steps
      iDestruct (deallocV2_fnSpecAt deps ptrMk capMk pa2 sa2) with [#hctx] as #hde
      wp_call
      dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
      iSplitL [hmkH hheap]
      · iSplitL []; · iPureIntro; exact ⟨rfl, hmk_ne⟩
        iDestruct hmkH as [h1 h2]; iFrame!
      iIntros hheap
      wp_steps; dsimp only [spqrStatesFromPb_ir_255]; wp_jump
      iMod (ptsTo_uninit_of_full (allocaBase 0 + 240#64) (leBytes64 ptrMk)) with [h240] as h240u
      iDestruct (uninit_off_merge2 (allocaBase 0) 240 8 2064) with [h240u ha0_248] as ha0_240
      iApply (arm10_b256 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a dstRk dstMk w22 src48
        pa2 sa2 hab hsret h48 hpb huc hauth (by omega) (by omega) hpa2 hsa2 hpa_fin hsa_fin)
      iFrame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_252]
  wp_branch hbr
  · have h0 : capRk = 0 := nat_eq_zero_of_ofNat64_beq hrk63 hbr
    simp only [h0, ↓reduceIte]
    iApply (h254); iFrame!
  · have hne : capRk ≠ 0 := fun h => by simp [h] at hbr
    simp only [hne, ↓reduceIte]
    wp_steps
    iDestruct (deallocV2_fnSpecAt deps ptrRk capRk pa2 sa2) with [#hctx] as #hde
    wp_call
    dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hrkH hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, hrk_ne⟩
      iDestruct hrkH as [h1 h2]; iFrame!
    iIntros hheap
    wp_steps; dsimp only [spqrStatesFromPb_ir_253]; wp_jump
    iApply (h254); iFrame!

private theorem arm10_b241 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (dstRk ptrRk ptrMk w22 : BitVec 64) (src48 : List (BitVec 8))
    (capRk capMk pa1 sa1 : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (h48 : src48.length = 48)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hrk63 : capRk < 2 ^ 63) (hrk_ne : ptrRk ≠ 0#64)
    (hmk_le : a.macKey.length ≤ capMk) (hmk63 : capMk < 2 ^ 63) (hmk_ne : ptrMk ≠ 0#64)
    (hmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingCt2 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingCt2 ≤ sa1)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingCt2)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingCt2) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
      ptsToUninit (allocaBase 0) 200 ∗ ptsToUninit (allocaBase 0 + 200#64) 8 ∗
      ptsToUninit (allocaBase 0 + 208#64) 16 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).getD 0 0#8))) ∗
      ptsToUninit (allocaBase 0 + 228#64) 4 ∗
      ptsTo (allocaBase 0 + 232#64) .full (leBytes64 dstRk) ∗
      ptsTo (allocaBase 0 + 240#64) .full (leBytes64 ptrMk) ∗
      ptsToUninit (allocaBase 0 + 248#64) 2064 ∗
      ptsTo (allocaBase 1) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      (if capRk = 0 then emp else ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk) ∗
      (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ m.Heap pa1 sa1) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 241 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 capRk),
             .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk), .i64 ptrRk, .i64 w22,
             .i64 (pbPtr + 8#64), .i64 pbPtr, .i64 sretPtr] := by
  iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 hu200 ha0_208 h224 ha0_228 h232 h240 ha0_248 ha1 hrkH hmkBuf hcrk hheap]
  wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_241]
  wp_branch hbr
  · have hmk0 : a.macKey.length = 0 := nat_eq_zero_of_ofNat64_beq (by omega) hbr
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.zero_add, Nat.sub_zero] at hpa1 hsa1 hpa_fin hsa_fin
    wp_steps; dsimp only [spqrStatesFromPb_ir_251]; wp_jump
    rw [zext64_1_32]
    iMod (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)) with [hmkBuf] as hmkOld
    iApply (arm10_b252 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a dstRk 1#64 ptrRk ptrMk w22 src48
      capRk capMk pa1 sa1 hab hsret h48 hpb huc hauth hrk_le hrk63 hrk_ne hmk_le hmk63 hmk_ne hpa1 hsa1 hpa_fin hsa_fin)
    simp only [List.getD_eq_getElem?_getD]
    iFrame!
    iApply (clonedVecBuf_empty m a.macKey hmk0); iFrame!
  · have hmkNz : a.macKey.length ≠ 0 := fun h => by simp [h] at hbr
    have hcmkNz : capMk ≠ 0 := by omega
    have hmkToNat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
    simp only [optAllocPhysCost, optAllocSlotsCost, hmkNz, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    simp only [hcmkNz, ↓reduceIte]; iDestruct hmkBuf as [hmkPts [hmkRem hmkBlk]]
    wp_steps
    iDestruct (shimV2_fnSpecAt deps) with [#hctx] as #hshim
    wp_call; dsimp only [shimV2Spec, CallSpec.fn0_void]; iSplitL []; · iPureIntro
    iIntros _hshimPost
    wp_steps
    iDestruct (allocV2_fnSpecAt deps pa1 sa1) with [#hctx] as #halloc
    wp_call; dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    rw [zext64_1_32, hmkToNat]
    iSplitL [hheap]
    · iSplitL []
      · iPureIntro; exact ⟨by omega, hmk_max, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      · iFrame!
    iIntros %dstMk [%hdstP [hdstU [hdstBlk hheap]]]
    obtain ⟨hdstNe, _, _, hdstBnd⟩ := hdstP
    wp_steps; dsimp only [spqrStatesFromPb_ir_242]
    wp_branch hnull
    · exfalso; exact hdstNe (beq_iff_eq.mp hnull)
    · clear hnull
      wp_steps
      iDestruct (memcpyV2_fnSpecAt deps .full a.macKey) with [#hctx] as #hmemcpy
      wp_call; dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
      rw [hmkToNat]
      iSplitL [hdstU hmkPts]
      · iSplitL []; · iPureIntro; exact ⟨rfl, hdstBnd, by omega⟩
        iFrame!
      iIntros %_r1 [hdstPts [hmkPts %_r2]]
      wp_steps; dsimp only [spqrStatesFromPb_ir_243]; wp_jump
      have hrec := reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)
      simp only [hcmkNz, ↓reduceIte] at hrec
      iMod (hrec) with [hmkPts hmkRem hmkBlk] as [hmkOldU hmkOldB]
      iApply (arm10_b252 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a dstRk dstMk ptrRk ptrMk w22 src48
        capRk capMk (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
        hab hsret h48 hpb huc hauth hrk_le hrk63 hrk_ne hmk_le hmk63 hmk_ne (by omega) (by omega) (by omega) (by omega))
      simp only [hcmkNz, ↓reduceIte, List.getD_eq_getElem?_getD]; iFrame!
      iApply (clonedVecBuf_nonempty m dstMk a.macKey hmkNz hdstNe hdstBnd (by omega)); iFrame!

private theorem arm10_b75 (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator)
    (ptrRk ptrMk w22 : BitVec 64) (src48 : List (BitVec 8)) (capRk capMk : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (h48 : src48.length = 48)
    (hpb : pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hrk63 : capRk < 2 ^ 63) (hrk_ne : ptrRk ≠ 0#64)
    (hrk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hmk63 : capMk < 2 ^ 63) (hmk_ne : ptrMk ≠ 0#64)
    (hmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingCt2 ≤ physAvail)
    (hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingCt2 ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 w22) ∗
      ptsTo (pbPtr + 0x10#64) .full src48 ∗ OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
      ptsTo (pbPtr + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 capRk)) ∗
      ptsTo (pbPtr + 0x48#64) .full (leBytes64 ptrRk) ∗
      ptsTo (pbPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
      ptsTo (pbPtr + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 capMk)) ∗
      ptsTo (pbPtr + 0x60#64) .full (leBytes64 ptrMk) ∗
      ptsTo (pbPtr + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
      ptsTo (pbPtr + 0x70#64) .full (leBytes64 u.epoch) ∗
      ptsToUninit (pbPtr + 0x78#64) 104 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 75 [.i64 (pbPtr + 8#64), .i64 (BitVec.ofNat 64 capRk), .i64 w22, .i64 pbPtr, .i64 sretPtr] := by
  set a0 := allocaBase 0
  iStart as [#hctx hsretU hpb0 hw22 h48p hekH hcapRk hptrRk hlenRk hrkBuf hcapMk hptrMk hlenMk hmkBuf hepPB hpbTail hheap ha0 ha1]
  have ha0sp : ptsToUninit a0 2312 =
      (ptsToUninit a0 200 ∗ ptsToUninit (a0 + 200#64) 8 ∗ ptsToUninit (a0 + 208#64) 16 ∗
       ptsToUninit (a0 + 224#64) 4 ∗ ptsToUninit (a0 + 228#64) 4 ∗
       ptsToUninit (a0 + 232#64) 8 ∗ ptsToUninit (a0 + 240#64) 8 ∗
       ptsToUninit (a0 + 248#64) 2064) := by
    rw [uninit_0_split a0 200 2112, uninit_off_split a0 200 8 2104, uninit_off_split a0 208 16 2088,
      uninit_off_split a0 224 4 2084, uninit_off_split a0 228 4 2080, uninit_off_split a0 232 8 2072,
      uninit_off_split a0 240 8 2064]
  rw [ha0sp]; iDestruct ha0 as [ha0_0 [hu200 [ha0_208 [hu224 [ha0_228 [hu232 [hu240 ha0_248]]]]]]]
  have hptrRk_len : (leBytes64 ptrRk).length = 8 := leBytes64_length ptrRk
  have hep_len : (leBytes64 u.epoch).length = 8 := leBytes64_length u.epoch
  set R75 : SepProp :=
    ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full (leBytes64 w22) ∗
    OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
    ptsTo (pbPtr + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 capRk)) ∗
    (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
      ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
    (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
      ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
    ptsToUninit (pbPtr + 0x78#64) 104 ∗ m.Heap physAvail slotsAvail ∗
    ptsToUninit a0 200 ∗ ptsToUninit (a0 + 200#64) 8 ∗ ptsToUninit (a0 + 208#64) 16 ∗
    ptsToUninit (a0 + 228#64) 4 ∗ ptsToUninit (a0 + 232#64) 8 ∗ ptsToUninit (a0 + 248#64) 2064
  wp_block
  iApply (wpOps_run_opaque R75)
  iSplitL [hsretU hpb0 hw22 hekH hcapRk hrkBuf hmkBuf hpbTail hheap ha0_0 hu200 ha0_208 ha0_228 hu232 ha0_248]
  · dsimp only [R75]; iFrame!
  iIntros %K' %hK'
  wp_steps
  v2_load_d hptrRk, pbPtr + 0x48#64, leBytes64 ptrRk, 7, hptrRk_len
  v2_load_d hptrRk, pbPtr + 0x48#64, leBytes64 ptrRk, 5, hptrRk_len
  v2_load_d h48p, pbPtr + 0x10#64, src48, 0, h48
  iApply (wpOps_loadPair64_pair (dq := .full) (pbPtr + 0x50#64) (pbPtr + 0x58#64)
    (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) (leBytes64 (BitVec.ofNat 64 capMk))
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iSplitL [hlenRk]; · iExact hlenRk
  iSplitL [hcapMk]; · iExact hcapMk
  iIntros [hlenRk hcapMk]; wp_steps
  v2_load_d hptrRk, pbPtr + 0x48#64, leBytes64 ptrRk, 1, hptrRk_len
  v2_load_d hptrRk, pbPtr + 0x48#64, leBytes64 ptrRk, 0, hptrRk_len
  iApply (wpOps_loadPair64_pair (dq := .full) (pbPtr + 0x60#64) (pbPtr + 0x68#64)
    (leBytes64 ptrMk) (leBytes64 (BitVec.ofNat 64 a.macKey.length))
    (leBytes64_length _) (leBytes64_length _) (by rw [BitVec.add_assoc]; apply bv64_add_eq_of_eq; decide))
  iSplit
  · v2_addr_eq
  iSplitL [hptrMk]; · iExact hptrMk
  iSplitL [hlenMk]; · iExact hlenMk
  iIntros [hptrMk hlenMk]; wp_steps
  rw [alloca1_sub8_eq]; wp_steps
  rw [hK']; iIntros hR75; dsimp only [R75]
  iDestruct hR75 as [hsretU [hpb0 [hw22 [hekH [hcapRk [hrkBuf [hmkBuf [hpbTail [hheap [ha0_0 [hu200 [ha0_208 [ha0_228 [hu232 ha0_248]]]]]]]]]]]]]]
  simp only [list_headD_eq_getD0]
  rw [zext64_zext32_8, u64_reassemble_0680 ptrRk]
  iMod (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 w22)) with [hw22] as hw22u
  iMod (ptsTo_uninit_of_full (pbPtr + 0x40#64) (leBytes64 (BitVec.ofNat 64 capRk))) with [hcapRk] as hu40
  iMod (ptsTo_uninit_of_full (pbPtr + 0x48#64) (leBytes64 ptrRk)) with [hptrRk] as hu48
  iMod (ptsTo_uninit_of_full (pbPtr + 0x50#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) with [hlenRk] as hu50
  iMod (ptsTo_uninit_of_full (pbPtr + 0x58#64) (leBytes64 (BitVec.ofNat 64 capMk))) with [hcapMk] as hu58
  iMod (ptsTo_uninit_of_full (pbPtr + 0x60#64) (leBytes64 ptrMk)) with [hptrMk] as hu60
  iMod (ptsTo_uninit_of_full (pbPtr + 0x68#64) (leBytes64 (BitVec.ofNat 64 a.macKey.length))) with [hlenMk] as hu68
  iMod (ptsTo_uninit_of_full (pbPtr + 0x70#64) (leBytes64 u.epoch)) with [hepPB] as hu70
  iDestruct (uninit_merge2 pbPtr 8 8) with [hpb0 hw22u] as hpb0_16
  have hmt : (ptsToUninit (pbPtr + 0x40#64) 8 ∗ ptsToUninit (pbPtr + 0x48#64) 8 ∗
      ptsToUninit (pbPtr + 0x50#64) 8 ∗ ptsToUninit (pbPtr + 0x58#64) 8 ∗
      ptsToUninit (pbPtr + 0x60#64) 8 ∗ ptsToUninit (pbPtr + 0x68#64) 8 ∗
      ptsToUninit (pbPtr + 0x70#64) 8 ∗ ptsToUninit (pbPtr + 0x78#64) 104) ⊢
      ptsToUninit (pbPtr + 0x40#64) 0xa0 := by
    apply Entails.of_eq; symm
    rw [uninit_off_split pbPtr 0x40 8 152, uninit_off_split pbPtr 0x48 8 144,
      uninit_off_split pbPtr 0x50 8 136, uninit_off_split pbPtr 0x58 8 128,
      uninit_off_split pbPtr 0x60 8 120, uninit_off_split pbPtr 0x68 8 112,
      uninit_off_split pbPtr 0x70 8 104]
  iDestruct (hmt) with [hu40 hu48 hu50 hu58 hu60 hu68 hu70 hpbTail] as hpbTail'
  dsimp only [spqrStatesFromPb_ir_75]
  wp_branch hbr
  · have hrk0 : a.rootKey.length = 0 := nat_eq_zero_of_ofNat64_beq (by omega) hbr
    simp only [optAllocPhysCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hneedP hneedS
    have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
        physAvail - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingCt2 := by
      simp only [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
        inlineAuthPhysCost, optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
    have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
        slotsAvail - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingCt2 := by
      simp only [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
        inlineAuthSlotsCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
    wp_steps; dsimp only [spqrStatesFromPb_ir_240]; wp_jump
    rw [zext64_1_32]
    iMod (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)) with [hrkBuf] as hrkOld
    iApply (arm10_b241 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a 1#64 ptrRk ptrMk w22 src48
      capRk capMk physAvail slotsAvail hab hsret h48 hpb huc hauth hmk_max hrk_le hrk63 hrk_ne
      hmk_le hmk63 hmk_ne hmk_bnd hneedP hneedS hpa_fin hsa_fin)
    simp only [List.getD_eq_getElem?_getD]; iFrame!; iApply (clonedVecBuf_empty m a.rootKey hrk0); iFrame!
  · have hrkNz : a.rootKey.length ≠ 0 := fun h => by simp [h] at hbr
    have hcrkNz : capRk ≠ 0 := by omega
    have hrkToNat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
    have hneedP_rk : mallocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingCt2 ≤ physAvail := by
      rw [optAllocPhysCost, ite_eq_right (fun h => absurd h hrkNz)] at hneedP; exact hneedP
    have hneedS_rk : mallocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingCt2 ≤ slotsAvail := by
      rw [optAllocSlotsCost, ite_eq_right (fun h => absurd h hrkNz)] at hneedS; exact hneedS
    simp only [hcrkNz, ↓reduceIte]; iDestruct hrkBuf as [hrkPts [hrkRem hrkBlk]]
    wp_steps
    iDestruct (shimV2_fnSpecAt deps) with [#hctx] as #hshim
    wp_call; dsimp only [shimV2Spec, CallSpec.fn0_void]; iSplitL []; · iPureIntro
    iIntros _hshimPost
    wp_steps
    iDestruct (allocV2_fnSpecAt deps physAvail slotsAvail) with [#hctx] as #halloc
    wp_call; dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    rw [zext64_1_32, hrkToNat]
    iSplitL [hheap]
    · iSplitL []
      · iPureIntro; exact ⟨by omega, hrk_max, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      · iFrame!
    iIntros %dstRk [%hdstP [hdstU [hdstBlk hheap]]]
    obtain ⟨hdstNe, _, _, hdstBnd⟩ := hdstP
    wp_steps; dsimp only [spqrStatesFromPb_ir_76]
    wp_branch hnull
    · exfalso; exact hdstNe (beq_iff_eq.mp hnull)
    · clear hnull
      wp_steps
      iDestruct (memcpyV2_fnSpecAt deps .full a.rootKey) with [#hctx] as #hmemcpy
      wp_call; dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
      rw [hrkToNat]
      iSplitL [hdstU hrkPts]
      · iSplitL []; · iPureIntro; exact ⟨rfl, hdstBnd, by omega⟩
        iFrame!
      iIntros %_r1 [hdstPts [hrkPts %_r2]]
      wp_steps; dsimp only [spqrStatesFromPb_ir_77]; wp_jump
      have hrec := reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)
      simp only [hcrkNz, ↓reduceIte] at hrec
      iMod (hrec) with [hrkPts hrkRem hrkBlk] as [hrkOldU hrkOldB]
      have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
          physAvail - mallocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingCt2 := by
        simp only [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
          inlineAuthPhysCost]; rw [optAllocPhysCost, ite_eq_right (fun h => absurd h hrkNz)]; omega
      have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
          slotsAvail - mallocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingCt2 := by
        simp only [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
          inlineAuthSlotsCost]; rw [optAllocSlotsCost, ite_eq_right (fun h => absurd h hrkNz)]; omega
      iApply (arm10_b241 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a dstRk ptrRk ptrMk w22 src48
        capRk capMk (physAvail - mallocPhysCost a.rootKey.length) (slotsAvail - mallocSlotsCost a.rootKey.length)
        hab hsret h48 hpb huc hauth hmk_max hrk_le hrk63 hrk_ne hmk_le hmk63 hmk_ne hmk_bnd
        (by omega) (by omega) hpa_fin hsa_fin)
      simp only [hcrkNz, ↓reduceIte, List.getD_eq_getElem?_getD]; iFrame!
      iApply (clonedVecBuf_nonempty m dstRk a.rootKey hrkNz hdstNe hdstBnd (by omega)); iFrame!

/-- Arm 10 (`Ct2Sampled`, `B73`, 32 blocks) entry proof on `spqrStatesFromPbIR`. -/
theorem wp_arm10_ct2Sampled (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hpb_bnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct2Sampled v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt2SampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x78#64) 104 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 73 [.i64 pbPtr, .i64 sretPtr] := by
  set a0 := allocaBase 0
  dsimp only [ChunkedCt2SampledPBOwn]
  iStart as [#hctx hsretU hpb0 [%_h1 [hsndPB hucPB]] hpbTail hheap ha0 ha1]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 8#64) v.sendingCt2) with [hsndPB] as
    ⟨%w22, %src48, %h48P, hw22, h48p, hekH⟩
  obtain ⟨_, h48⟩ := h48P
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  dsimp only [OptUnchunkedCt2SentPBOwn]
  rcases huc : v.uc with _ | u
  · dsimp only
    iDestruct hucPB as ⟨%t48, %htP, hw40, ht48p⟩
    obtain ⟨_, ht48⟩ := htP; dsimp only [ptsToU64]
    wp_steps; dsimp only [spqrStatesFromPb_ir_73]
    wp_branch hbr
    · clear hbr
      iMod (ptsTo_uninit_of_full (pbPtr + 0x40#64) (leBytes64 nicheMinus2Word)) with [hw40] as hw40u
      iMod (by simpa [ht48] using ptsTo_uninit_of_full (pbPtr + 0x48#64) t48) with [ht48p] as ht48u
      have hm : (ptsToUninit (pbPtr + 0x40#64) 8 ∗ ptsToUninit (pbPtr + 0x48#64) 48 ∗
          ptsToUninit (pbPtr + 0x78#64) 104) ⊢ ptsToUninit (pbPtr + 0x40#64) 0xa0 := by
        apply Entails.of_eq; symm
        rw [uninit_off_split pbPtr 0x40 8 152, uninit_off_split pbPtr 0x48 48 104]
      iDestruct (hm) with [hw40u ht48u hpbTail] as hpbTail'
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm10_b88 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail w22 src48 hpb_bnd hsret h48 herr)
      iFrame!
    · exfalso; revert hbr; decide
  · dsimp only [UnchunkedCt2SentPBOwn, OptProtoAuthenticatorOwn]
    iDestruct hucPB as [%_h2 [hauthPB hepPB]]
    rcases hauth : u.auth with _ | a
    · dsimp only
      iDestruct hauthPB as ⟨%t40, %htP, hw40, ht40p⟩
      obtain ⟨_, ht40⟩ := htP; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      wp_steps; dsimp only [spqrStatesFromPb_ir_73]
      wp_branch hbr
      · exfalso; revert hbr; decide
      · clear hbr
        wp_steps; dsimp only [spqrStatesFromPb_ir_74]
        wp_branch hbr
        · clear hbr
          iMod (ptsTo_uninit_of_full (pbPtr + 0x40#64) (leBytes64 vecNoneNicheWord)) with [hw40] as hw40u
          iMod (by simpa [ht40] using ptsTo_uninit_of_full (pbPtr + 0x48#64) t40) with [ht40p] as ht40u
          iMod (ptsTo_uninit_of_full (pbPtr + 0x70#64) (leBytes64 u.epoch)) with [hepPB] as hepu
          have hm : (ptsToUninit (pbPtr + 0x40#64) 8 ∗ ptsToUninit (pbPtr + 0x48#64) 40 ∗
              ptsToUninit (pbPtr + 0x70#64) 8 ∗ ptsToUninit (pbPtr + 0x78#64) 104) ⊢
              ptsToUninit (pbPtr + 0x40#64) 0xa0 := by
            apply Entails.of_eq; symm
            rw [uninit_off_split pbPtr 0x40 8 152, uninit_off_split pbPtr 0x48 40 112,
              uninit_off_split pbPtr 0x70 8 104]
          iDestruct (hm) with [hw40u ht40u hepu hpbTail] as hpbTail'
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
              huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
              Bind.bind, Except.bind, Functor.map, Except.map]
          iApply (arm10_b88 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail w22 src48 hpb_bnd hsret h48 herr)
          iFrame!
        · exfalso; revert hbr; decide
    · simp only [V1StateAuthMaxOk, hpb, huc, OptAuthMaxOk, hauth] at hmax
      obtain ⟨hrk_max, hmk_max⟩ := hmax
      have hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingCt2 ≤ physAvail := by
        simpa [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth, inlineAuthPhysCost, Nat.add_assoc] using hphys
      have hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingCt2 ≤ slotsAvail := by
        simpa [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth, inlineAuthSlotsCost, Nat.add_assoc] using hslots
      dsimp only [ProtoAuthenticatorOwn, SpqrByteVecOwn, ptsToU64]
      iDestruct hauthPB as [%_h3 [hrkOwn hmkOwn]]
      iDestruct hrkOwn as ⟨%capRk, %ptrRk, %hrkP, hcapRk, hptrRk, hlenRk, hrkBuf⟩
      iDestruct hmkOwn as ⟨%capMk, %ptrMk, %hmkP, hcapMk, hptrMk, hlenMk, hmkBuf⟩
      obtain ⟨_, hrk_le, hrk63, hrk_ne, hrk_bnd⟩ := hrkP
      obtain ⟨_, hmk_le, hmk63, hmk_ne, hmk_bnd⟩ := hmkP
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      wp_steps; dsimp only [spqrStatesFromPb_ir_73]
      wp_branch hbr
      · exfalso; exact ofNat64_ne_nicheMinus2 hrk63 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
      · clear hbr
        wp_steps; dsimp only [spqrStatesFromPb_ir_74]
        wp_branch hbr
        · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 (by have := (addPState_eq_iff _ _).mp hbr; bv_omega)
        · clear hbr
          iApply (arm10_b75 deps allocaBase pbPtr sretPtr pb v physAvail slotsAvail u a ptrRk ptrMk w22 src48 capRk capMk
            hab hsret h48 hpb huc hauth hrk_max hmk_max hrk_le hrk63 hrk_ne hrk_bnd hmk_le hmk63 hmk_ne hmk_bnd hneedP hneedS)
          iFrame!

end Arm10

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
