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
# SPQR v1.6.0 `States::from_pb` V2 Group 6: Arm 7 (`Ct1Sampled`)

Proves Arm 7 (`Ct1Sampled`, entry block `B44`, untagged) of `States::from_pb` on `VDec.V2` + `IPM` + `ABI.V2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AbiVal CallSpec)
open VDec.IR (Val AllocaBaseBoundsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolyDecoder PolynomialEncoder PolynomialDecoder
  V1State States StatesResult pbToProtoPolyEncoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
  ENCAPSULATION_KEY_SIZE encoderFromPbStateDecode decoderFromPbStateDecode
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn SpqrErrorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
  polyEncoderFromPb_isOk polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn UnchunkedCt1SentOwn Ct1SentResultOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  OptAuthMaxOk SpqrStatesFromPbDeps SpqrStatesFromPbPlacement V1StateAuthMaxOk add_ofNat_bound
  ct1SentFromPbAtom leBytes64_length pack_byteVec_hdr ptsTo_leBytes64_pair
  unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optEncPhys optEncSlots
  pack_spqrErr_3u64 statesFromPbPhysNeed statesFromPbSlotsNeed unpack_spqrErr_3u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyDecoder_u64Done pack_polyEncoderTag64_at_000 sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap PolyEncCoreHeap ProtoPolyEncHeap extract_polySlice_from_core388 polyEncPolys
  polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  OptEncHeap merge_pts_off polyEncOut_err_to_uninit polyEncTag64_ne_two unpack_optPolyEncPB
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  Ct1SentPBHeap OptDecHeap polyDecOut_err_to_uninit repack_unchunkedCt1SentPB unpack_optPolyDecPB
  unpack_unchunkedCt1SentPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  BaseErr Ct1SentUcParts P0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn V2SretWritten W0
  addPState_eq_false_of_lt63 bfi_lsr8_reassemble_v2 bfi_two_trunc8_v2 bfi_zero_trunc8_v2
  copy23_q16_u8_ov15 copy24_b1_q16_u8 ct1SentFromPbV2Spec ct1SentFromPbV2_fnSpecAt
  dropCt1SentV2_fnSpecAt dropPbCt1EkV2_fnSpecAt dropPoly16V2_fnSpecAt dropPolyEncV2_fnSpecAt
  dropProtoPolyEncV2_fnSpecAt headD_readSlice1_eq_trunc8 leBytes128_length leBytes128_word128_exact
  leBytes32_length mkOk429Regs mul24_shl_eq ofNat64_beq_zero_false ofNat64_bne_zero_true
  pack_err_3u64_md_p pack_err_3u64_sd_p polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt
  polyEncFromPbV2Spec polyEncFromPbV2_fnSpecAt polyEncoderTag64_to_own readSlice_append_right
  subPState32_eq_false subPState64_ne_true_of_ne uninit_merge2 unpack_ct1SentUcOwn_v2
  unpack_optDecHeap_some unpack_polyDecFromPb_ok v2_copy23_take23 v2_dec400_readSlice_mid
  v2_leBytes32_getD0_readSlice1 v2_merge_enc392_b24_368 v2_merge_s250_24_8_L
  v2_pack_optDecHeap_some v2_pack_protoPolyDec_copy v2_pack_protoPolyEnc_copy v2_polyDec_merge_400
  v2_polyEnc_merge_392 v2_repack_optPolyEnc_some v2_split_dec32_16_8_8 v2_split_dec400_32_368
  v2_split_enc392_24_368 v2_sretBytes008_190_of_enc392 v2_stage_merge_s360
  v2_x28_take7_of_readSlice wpOpsG_append wpOps_frame_opaque wp_err_443 wp_ok_429
  writeSlice_length_eq ws_s360_hi_take15
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPb_ir_122 spqrStatesFromPb_ir_123 spqrStatesFromPb_ir_124
  spqrStatesFromPb_ir_125 spqrStatesFromPb_ir_126 spqrStatesFromPb_ir_127 spqrStatesFromPb_ir_196
  spqrStatesFromPb_ir_197 spqrStatesFromPb_ir_198 spqrStatesFromPb_ir_234 spqrStatesFromPb_ir_235
  spqrStatesFromPb_ir_320 spqrStatesFromPb_ir_321 spqrStatesFromPb_ir_322 spqrStatesFromPb_ir_323
  spqrStatesFromPb_ir_324 spqrStatesFromPb_ir_325 spqrStatesFromPb_ir_326 spqrStatesFromPb_ir_327
  spqrStatesFromPb_ir_328 spqrStatesFromPb_ir_329 spqrStatesFromPb_ir_330 spqrStatesFromPb_ir_331
  spqrStatesFromPb_ir_332 spqrStatesFromPb_ir_333 spqrStatesFromPb_ir_337 spqrStatesFromPb_ir_338
  spqrStatesFromPb_ir_339 spqrStatesFromPb_ir_344 spqrStatesFromPb_ir_345 spqrStatesFromPb_ir_346
  spqrStatesFromPb_ir_347 spqrStatesFromPb_ir_44 spqrStatesFromPb_ir_45 spqrStatesFromPb_ir_459
  spqrStatesFromPb_ir_46 spqrStatesFromPb_ir_460 spqrStatesFromPb_ir_461 spqrStatesFromPb_ir_462
  spqrStatesFromPb_ir_463 spqrStatesFromPb_ir_464 spqrStatesFromPb_ir_465 spqrStatesFromPb_ir_466
  spqrStatesFromPb_ir_467 spqrStatesFromPb_ir_468 spqrStatesFromPb_ir_47 spqrStatesFromPb_ir_48
  spqrStatesFromPb_ir_496 spqrStatesFromPb_ir_497
)
/-! ## Arm 7 (`Ct1Sampled`, entry `B44`, untagged) -/

section Arm7

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

/-- 16-word `UnchunkedCt1Sent` staging block at `a0 + 1272..1400`. -/
private abbrev Arm7Uc1272 (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1272 (BitVec.ofNat 64 up.capRk) ∗ W0 a0 1280 up.bufRk ∗ W0 a0 1288 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
  W0 a0 1296 (BitVec.ofNat 64 up.capMk) ∗ W0 a0 1304 up.bufMk ∗ W0 a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗ W0 a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗ W0 a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1 ∗
  W0 a0 1384 (BitVec.ofNat 64 uc.ct1.length) ∗ W0 a0 1392 uc.epoch

/-- Remaining 4-field `Ct1Sent` drop-staging words at `a0 + 1304..1384` (after `rk` and len slots are forgotten). -/
private abbrev Arm7DropStack (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1304 up.bufMk ∗ U0 a0 1312 8 ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗ U0 a0 1336 8 ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗ U0 a0 1360 8 ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1

/-- Reclaim `Arm7Uc1272` into `U0 a0 1272 32 ∗ Arm7DropStack a0 uc up ∗ U0 a0 1384 16`. -/
private theorem arm7_uc1272_to_drop (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) :
    Arm7Uc1272 a0 uc up ⊢ |==> (U0 a0 1272 32 ∗ Arm7DropStack a0 uc up ∗ U0 a0 1384 16) := by
  dsimp only [Arm7Uc1272, Arm7DropStack]; v2_unfold
  iStart as [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]]
  v2_forget64 h1272, (a0 + 1272#64) => u1272; v2_forget64 h1280, (a0 + 1280#64) => u1280
  v2_forget64 h1288, (a0 + 1288#64) => u1288; v2_forget64 h1296, (a0 + 1296#64) => u1296
  v2_forget64 h1312, (a0 + 1312#64) => u1312; v2_forget64 h1336, (a0 + 1336#64) => u1336
  v2_forget64 h1360, (a0 + 1360#64) => u1360; v2_forget64 h1384, (a0 + 1384#64) => u1384
  v2_forget64 h1392, (a0 + 1392#64) => u1392
  v2_merge_uo [u1272 u1280 u1288 u1296], a0, 1272, [8, 8, 8, 8] => u0
  v2_merge_uo [u1384 u1392], a0, 1384, [8, 8] => uhi
  iModIntro; iFrame!

omit [SepPersistent ctx] in
private theorem arm7_pack_ok_v2 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (capDec0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 encPad4 decMid376 : List (BitVec 8)) (wDecDone : BitVec 64)
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hcore : core388.length = 388) (hencPad4 : encPad4.length = 4) (hdecMid : decMid376.length = 376)
    (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hx20 : rb.x20 = polyEncTag64 enc)
    (henc_bytes : leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = core388 ++ encPad4)
    (hx5 : rb.x5 = BitVec.ofNat 64 up.capRk) (hx11 : rb.x11 = up.bufRk)
    (hwf0 : wf0 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx24 : rb.x24 = BitVec.ofNat 64 up.capMk) (hw918 : w918 = up.bufMk)
    (hx10 : rb.x10 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hwc0 : wc0 = BitVec.ofNat 64 up.capHdr) (hx26 : rb.x26 = up.bufHdr)
    (hx22 : rb.x22 = BitVec.ofNat 64 uc.hdr.length)
    (hx2 : rb.x2 = BitVec.ofNat 64 up.capEs) (hx27 : rb.x27 = up.bufEs)
    (hx14 : rb.x14 = BitVec.ofNat 64 uc.es.length)
    (hwd8 : wd8 = BitVec.ofNat 64 up.capCt1) (hx17 : rb.x17 = up.bufCt1)
    (hv4 : leBytes128 rb.simd.v4 = leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch)
    (hwa8 : wa8 = BitVec.ofNat 64 capDec0)
    (hb94_0 : [b94.getD 0 0#8] = readSlice decMid376 0 1)
    (hs250_lo : s250.take 23 = readSlice decMid376 1 23)
    (hs100_eq : s100 = readSlice decMid376 24 328)
    (hs770_eq : s770 = readSlice decMid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDecDone))
    (hwDone : wDecDone.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (V2SretWritten c.sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec capDec0 decMid376)) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) c.pb) := by
  rw [hres]
  dsimp only [StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
    Ct1SentUcParts.liveHeaps, V2SretWritten, spqrAuthApi] at *
  have hp_enc := pack_polyEncoderTag64_at_000 m.Block c.sretPtr rb bbc s250 s360 enc core388 encPad4
    c.hsret hs250 hs360 hcore hencPad4 hx20 henc_bytes
  have hm200 : ptsTo (c.sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsToU64 (c.sretPtr + 0x200#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗ ptsToU64 (c.sretPtr + 0x208#64) .full uc.epoch) := by
    rw [hv4, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  have hm218 : ptsTo (c.sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) =
      ptsTo (c.sretPtr + 0x218#64) .full (readSlice decMid376 0 24) := by
    rw [hb94_0, hs250_lo, readSlice_adj_append decMid376 0 1 23 (by omega)]
  have hm378 : ptsTo (c.sretPtr + 0x378#64) .full s770 =
      (ptsTo (c.sretPtr + 0x378#64) .full (readSlice decMid376 352 24) ∗
        ptsToU64 (c.sretPtr + 0x390#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 (c.sretPtr + 0x398#64) .full wDecDone) := by
    have hl24 : (readSlice decMid376 352 24).length = 24 := readSlice_length (by omega)
    rw [hs770_eq, ptsTo_append (by rw [hl24]; simp), hl24, ptsTo_leBytes64_pair]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hm_dec_mid : (ptsTo (c.sretPtr + 0x218#64) .full (readSlice decMid376 0 24) ∗
      ptsTo (c.sretPtr + 0x230#64) .full s100 ∗ ptsTo (c.sretPtr + 0x378#64) .full (readSlice decMid376 352 24)) =
      ptsTo (c.sretPtr + 0x218#64) .full decMid376 := by
    rw [hs100_eq,
      merge_pts_off (base := c.sretPtr) (o1 := 0x230) (o2 := 0x378) (n1 := 328) (n2 := 24) _ _
        (readSlice_length (by omega)) (readSlice_length (by omega)),
      readSlice_adj_append decMid376 24 328 24 (by omega),
      merge_pts_off (base := c.sretPtr) (o1 := 0x218) (o2 := 0x230) (n1 := 24) (n2 := 352) _ _
        (readSlice_length (by omega)) (readSlice_length (by omega)),
      readSlice_adj_append decMid376 0 24 352 (by omega),
      show readSlice decMid376 0 376 = decMid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hdecMid)]]
  have hp_rk := pack_byteVec_hdr m (c.sretPtr + 0x190#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have hp_mk := pack_byteVec_hdr m (c.sretPtr + 0x1a8#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have hp_hdr := pack_byteVec_hdr m (c.sretPtr + 0x1c0#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
  have hp_es := pack_byteVec_hdr m (c.sretPtr + 0x1d8#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
  have hp_ct1 := pack_byteVec_hdr m (c.sretPtr + 0x1f0#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  have hp_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x210#64) dec capDec0 decMid376 wa8 (BitVec.ofNat 64 dec.ptsNeeded) wDecDone (add_ofNat_bound c.hsret (by decide)) hdecMid hwa8 rfl hwDone
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
  iStart as [[s000 [s008 [s010 [s018 [s020 [s028 [s030 [s038 [s040 [s048 [s050 [s058 [s060 [s068 [s078 [s088 [s090 [s0a8 [s190 [s198 [s1a0 [s1a8 [s1b0 [s1b8 [s1c0 [s1c8 [s1d0 [s1d8 [s1e0 [s1e8 [s1f0 [s1f8 [s200 [s210 [s218 [s230 s378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [hcoreE [[hrkB [hmkB [hhdrB [hesB hctB]]]] hcoreD]]]
  rw [hm200, hm218, hm378]
  iDestruct s200 as [s200a s208a]; iDestruct s378 as [s378a [s390a s398a]]
  rw [hx5, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17]
  iCombine s218 s230 s378a as sdecMid; simp only [sepConj_assoc]; rw [hm_dec_mid]
  iDestruct (hp_rk) with [s190 s198 s1a0 hrkB] as hrkOwn
  iDestruct (hp_mk) with [s1a8 s1b0 s1b8 hmkB] as hmkOwn
  iDestruct (hp_hdr) with [s1c0 s1c8 s1d0 hhdrB] as hhdrOwn
  iDestruct (hp_es) with [s1d8 s1e0 s1e8 hesB] as hesOwn
  iDestruct (hp_ct1) with [s1f0 s1f8 s200a hctB] as hctOwn
  iDestruct (hp_dec) with [s210 sdecMid s390a s398a hcoreD] as hdecOwn
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iSplitL []; · iPureIntro; exact c.hsret
  iSplitR [hrkOwn hmkOwn hhdrOwn hesOwn hctOwn s208a hdecOwn]
  · iApply (hp_enc); iFrame!
  · iFrame [hdecOwn]
    iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
    iFrame [hhdrOwn hesOwn hctOwn s208a]
    iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
    iFrame!

private theorem arm7_err_339 (x21 x23 x26 x24 : BitVec 64) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (c.base pa sa ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 339 [.i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hR ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs16 hs32]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_339]; wp_jump
  iApply (wp_err_443 c.deps _ c.pbPtr c.sretPtr c.pb err c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!; iApply (hpack); iFrame!

private theorem arm7_drop_dec_331 (v : V1State.Chunked.Ct1Sampled)
    (dCap x21 x23 x26 x24 : BitVec 64) (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 331 [.i64 dCap, .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hR hdecH ha0 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_331]
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_forget hd32, (c.pbPtr + 0xc0#64), h32 => hd32u
    iDestruct (uninit_merge2 c.pbPtr 0xc0 32) with [hpbLo hd32u] as hpbAll
    iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    have hsp32 : ptsTo (c.pbPtr + 0xc0#64) .full dec32 =
        (ptsTo (c.pbPtr + 0xc0#64) .full (leBytes64 bufD) ∗
         ptsTo (c.pbPtr + 0xc8#64) .full (leBytes64 (BitVec.ofNat 64 d.pts.length)) ∗
         ptsTo (c.pbPtr + 0xd0#64) .full (dec32.drop 16)) := by
      have hcat : leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++ dec32.drop 16 = dec32 := by
        rw [show leBytes64 bufD = readSlice dec32 0 8 by rw [← hd0]; exact leBytes64_word64_readSlice8 dec32 0 (by omega),
          show leBytes64 (BitVec.ofNat 64 d.pts.length) = readSlice dec32 8 8 by rw [← hd8]; exact leBytes64_word64_readSlice8 dec32 8 (by omega),
          readSlice_adj_append dec32 0 8 8 (by omega)]
        unfold readSlice; rw [List.drop_zero, List.take_append_drop]
      conv_lhs => rw [← hcat]
      rw [List.append_assoc, ptsTo_append (by simp [h32]), ptsTo_append (by simp [h32]), leBytes64_length, leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [hsp32]; iDestruct hd32 as [hdBuf [hdLen hdTail]]
    wp_steps
    v2_loadPair64_p hdBuf, hdLen, c.pbPtr + 0xc0#64, c.pbPtr + 0xc8#64, bufD, (BitVec.ofNat 64 d.pts.length)
    dsimp only [spqrStatesFromPb_ir_332]
    v2_forget64 hdBuf, (c.pbPtr + 0xc0#64) => ud0; v2_forget64 hdLen, (c.pbPtr + 0xc8#64) => ud8
    v2_forget hdTail, (c.pbPtr + 0xd0#64), (show (dec32.drop 16).length = 16 by simp [h32]) => ud16
    v2_merge_u [hpbLo ud0 ud8 ud16], c.pbPtr, [0xc0, 8, 8, 16] => hpbAll
    have h337 : (c.base pa sa ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        (if capD = 0 then emp else ptsToUninit bufD (24 * capD) ∗ m.Block bufD (24 * capD))) ⊢
        c.wp 337 [.i64 (BitVec.ofNat 64 capD), .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 bufD] := by
      v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hR ha0 ha1 hbufD]
      wp_steps; dsimp only [spqrStatesFromPb_ir_337]
      by_cases hc : capD = 0
      · simp only [hc, ↓reduceIte]; iDestruct hbufD as _; wp_br_t
        iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
      · simp only [hc, ↓reduceIte]; iDestruct hbufD as [hu hblk]
        wp_br_false (ofNat64_beq_zero_false (by omega) hc)
        iCombine hsretU hpbAll hR ha0 ha1 as hK338
        wp_steps; rw [mul24_shl_eq capD]
        v2_dealloc hctx, c.deps, bufD, (24 * capD), pa, sa, hu, hblk, hheap, hneD
        wp_steps; dsimp only [spqrStatesFromPb_ir_338]; wp_jump
        iDestruct hK338 as [[[[hsretU hpbAll] hR] ha0] ha1]
        iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
    v2_drop_nested_loop c.deps, m, d, capD, bufD, hleD, hnest, pa, sa, spqrStatesFromPb_ir_333,
      334, 335, 336, 337, [.i64 (BitVec.ofNat 64 capD), .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 bufD],
      (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8), h337

private theorem arm7_err_198 (v : V1State.Chunked.Ct1Sampled)
    (epb : PolynomialEncoder) (dCap x21 x23 x26 x24 : BitVec 64)
    (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ProtoPolyEncoderOwn m.Block (c.pbPtr + 0x80#64) .full (pbToProtoPolyEncoder epb) ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 198 [.i64 (c.pbPtr + 0x80#64), .i64 dCap, .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heOwn hpbB8 hd32 hheap hR hdecH ha0 ha1]
  iCombine hsretU hpb0 hpbB8 hd32 hR hdecH ha0 ha1 as hK198
  wp_steps
  v2_drop_glue hctx, (dropProtoPolyEncV2_fnSpecAt c.deps (c.pbPtr + 0x80#64) (pbToProtoPolyEncoder epb) pa sa), heOwn, hheap, (add_ofNat_bound hpbBnd (by decide))
  iIntros ⟨%pa1, %hpa1, heOwn, hheap⟩
  wp_steps; dsimp only [spqrStatesFromPb_ir_198]; wp_jump
  iDestruct hK198 as [[[[[[[hsretU hpb0] hpbB8] hd32] hR] hdecH] ha0] ha1]
  v2_merge_u [hpb0 heOwn hpbB8], c.pbPtr, [0x80, 0x38, 8] => hpbLo
  iApply (arm7_drop_dec_331 c v dCap x21 x23 x26 x24 dec32 err R_wit pa1 sa ⟨hok.1, by omega, hok.2.2⟩ h32 hpack); v2_frame!

private theorem arm7_err_197 (v : V1State.Chunked.Ct1Sampled)
    (encCap dCap x21 : BitVec 64) (enc48 dec32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hok : c.errOk err pa sa)
    (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpack : ∀ x26 x24 : BitVec 64,
      (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 (c.a0 + 856#64) 56 55)) ∗
       ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 197 [.i64 c.pbPtr, .i64 dCap, .i64 x21, .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heCap he48 hpbB8 hd32 hheap hencH hdecH ha0 ha1]
  have hpk (x26 x24 : BitVec 64) : (emp ∗
      ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 (c.a0 + 856#64) 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
    iStart as [_ [a [b d]]]; iApply (hpack x26 x24); iFrame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_197]
  cases henc : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
    v2_forget64 heCap, (c.pbPtr + 0x80#64) => ue0; v2_forget he48, (c.pbPtr + 0x88#64), h48 => ue8
    v2_merge_u [hpb0 ue0 ue8 hpbB8], c.pbPtr, [0x80, 8, 48, 8] => hpbLo
    iApply (arm7_drop_dec_331 c v dCap x21 (c.a0 + 856#64) _ _ dec32 err emp pa sa hok h32 (hpk _ _))
    v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc63)
    have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound hpbBnd (by decide)) hc63 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    iDestruct (hre) with [heCap he48 hcoreE] as heOwn
    iApply (arm7_err_198 c v epb dCap x21 (c.a0 + 856#64) _ _ dec32 err emp pa sa hpbBnd hok h32 (hpk _ _))
    v2_frame!

private theorem arm7_err_322 (v : V1State.Chunked.Ct1Sampled) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (dCap : BitVec 64) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 1304 ∗ Arm7DropStack c.a0 uc up ∗ U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 322 [.i64 (BitVec.ofNat 64 up.capMk), .i64 dCap, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.pbPtr] := by
  dsimp only [Arm7DropStack]; v2_unfold
  iStart as [#hctx hsretU hpbLo hd32 hheap hmkD hhdrD hesD hctD hdecH hg0 [h1304 [hg1312 [h1320 [h1328 [hg1336 [h1344 [h1352 [hg1360 [h1368 h1376]]]]]]]]] hg1384 ha1]
  iCombine hsretU hpbLo hd32 hdecH ha1 as hB
  v2_hide hB => B, hBeq
  have h330 : (ctx ∗ m.Heap pa sa ∗ B ∗ ptsToUninit c.a0 2312) ⊢
      c.wp 330 [.i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk), .i64 c.pbPtr] := by
    rw [hBeq]; clear hBeq; v2_unfold; iStart as [#hctx hheap [[[[hsretU hpbLo] hd32] hdecH] ha1] ha0]
    wp_steps; dsimp only [spqrStatesFromPb_ir_330]; wp_jump
    iApply (arm7_drop_dec_331 c v dCap 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) dec32 .stateDecode emp pa sa hok h32
      (by iStart as [_ [a [b d]]]; iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64))); iFrame!)); v2_frame!
  iCombine hctD h1368 h1376 hg1384 as hT1368
  v2_hide hT1368 => T1368, hT1368_eq
  have h328 : (ctx ∗ m.Heap pa sa ∗ B ∗ ptsToUninit c.a0 1368 ∗ T1368) ⊢
      c.wp 328 [.i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk), .i64 c.pbPtr] := by
    rw [hT1368_eq]; clear hT1368_eq; v2_unfold; iStart as [#hctx hheap hB hg0 [[[hctD h1368] h1376] hg1384]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_328]; v2_forget64 h1368, (c.a0 + 1368#64) => u1368
    v2_opt_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hctD, hheap, up.ct63, up.ct_ne, spqrStatesFromPb_ir_329 => (
      v2_forget64 h1376, (c.a0 + 1376#64) => u1376; v2_merge_u [hg0 u1368 u1376 hg1384], c.a0, [1368, 8, 8, 928] => ha0
      iApply (h330); v2_frame!)
  iCombine hesD h1344 h1352 hg1360 hT1368 as hT1344
  v2_hide hT1344 => T1344, hT1344_eq
  have h326 : (ctx ∗ m.Heap pa sa ∗ B ∗ ptsToUninit c.a0 1344 ∗ T1344) ⊢
      c.wp 326 [.i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk), .i64 c.pbPtr] := by
    rw [hT1344_eq]; clear hT1344_eq; v2_unfold; iStart as [#hctx hheap hB hg0 [[[[hesD h1344] h1352] hg1360] hT1368]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_326]; v2_forget64 h1344, (c.a0 + 1344#64) => u1344
    v2_opt_dealloc hctx, c.deps, up.bufEs, up.capEs, pa, sa, hesD, hheap, up.es63, up.es_ne, spqrStatesFromPb_ir_327 => (
      v2_forget64 h1352, (c.a0 + 1352#64) => u1352; v2_merge_u [hg0 u1344 u1352 hg1360], c.a0, [1344, 8, 8, 8] => hg0_1368
      iApply (h328); v2_frame!)
  iCombine hhdrD h1320 h1328 hg1336 hT1344 as hT1320
  v2_hide hT1320 => T1320, hT1320_eq
  have h324 : (ctx ∗ m.Heap pa sa ∗ B ∗ ptsToUninit c.a0 1320 ∗ T1320) ⊢
      c.wp 324 [.i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk), .i64 c.pbPtr] := by
    rw [hT1320_eq]; clear hT1320_eq; v2_unfold; iStart as [#hctx hheap hB hg0 [[[[hhdrD h1320] h1328] hg1336] hT1344]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_324]; v2_forget64 h1320, (c.a0 + 1320#64) => u1320
    v2_opt_dealloc hctx, c.deps, up.bufHdr, up.capHdr, pa, sa, hhdrD, hheap, up.hdr63, up.hdr_ne, spqrStatesFromPb_ir_325 => (
      v2_forget64 h1328, (c.a0 + 1328#64) => u1328; v2_merge_u [hg0 u1320 u1328 hg1336], c.a0, [1320, 8, 8, 8] => hg0_1344
      iApply (h326); v2_frame!)
  wp_steps; dsimp only [spqrStatesFromPb_ir_322]
  v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmkD, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_323 => (
    v2_forget64 h1304, (c.a0 + 1304#64) => u1304; v2_merge_u [hg0 u1304 hg1312], c.a0, [1304, 8, 8] => hg0_1320
    iApply (h324); v2_frame!)

private theorem arm7_err_320 (v : V1State.Chunked.Ct1Sampled) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (dCap : BitVec 64) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ up.liveHeaps ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 1304 ∗ Arm7DropStack c.a0 uc up ∗ U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 320 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufRk,
        .i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hlive hdecH hg0 hds hg1384 ha1]
  iMod (up.reclaimHeaps) with [hlive] as hdrop
  dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_320]
  iCombine hsretU hpbLo hd32 hmkD hhdrD hesD hctD hdecH hg0 hds hg1384 ha1 as hK
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrkD, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_321 => (
    iDestruct hK as [[[[[[[[[[[hsretU hpbLo] hd32] hmkD] hhdrD] hesD] hctD] hdecH] hg0] hds] hg1384] ha1]
    iApply (arm7_err_322 c v uc up dCap dec32 pa sa hok h32); v2_frame!)

private theorem arm7_err_463 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (pa1 sa : Nat)
    (hok : c.errOk .stateDecode pa1 sa) :
    (c.base pa1 sa ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 1320 ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ U0 c.a0 1336 8 ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ U0 c.a0 1360 8 ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 463 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hhdrD hesD hctD hg0 h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384_all ha1]
  iCombine hsretU hpb ha1 as hB
  v2_hide hB => B, hBeq
  have h497 : (ctx ∗ m.Heap pa1 sa ∗ B ∗ ptsToUninit c.a0 2312) ⊢
      c.wp 497 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
    rw [hBeq]; clear hBeq; v2_unfold; iStart as [#hctx hheap [[hsretU hpb] ha1] ha0]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_497]; wp_steps; wp_jump
    iApply (arm7_err_339 c 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) .stateDecode emp pa1 sa hok
      (by iStart as [_ [a [b d]]]; iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64))); iFrame!)); v2_frame!
  iCombine hctD h1368 h1376 hg1384_all as hT1368
  v2_hide hT1368 => T1368, hT1368_eq
  have h467 : (ctx ∗ m.Heap pa1 sa ∗ B ∗ ptsToUninit c.a0 1368 ∗ T1368) ⊢
      c.wp 467 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
    rw [hT1368_eq]; clear hT1368_eq; v2_unfold; iStart as [#hctx hheap hB hg0 [[[hctD h1368] h1376] hg1384]]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_467]; wp_steps; v2_forget64 h1368, (c.a0 + 1368#64) => u1368
    v2_opt_dealloc_hi hctx, c.deps, up.bufCt1, up.capCt1, pa1, sa, hctD, hheap, up.ct63, up.ct_ne, spqrStatesFromPb_ir_468 => (
      v2_forget64 h1376, (c.a0 + 1376#64) => u1376; v2_merge_u [hg0 u1368 u1376 hg1384], c.a0, [1368, 8, 8, 928] => ha0
      iApply (h497); v2_frame!)
  iCombine hesD h1344 h1352 hg1360 hT1368 as hT1344
  v2_hide hT1344 => T1344, hT1344_eq
  have h465 : (ctx ∗ m.Heap pa1 sa ∗ B ∗ ptsToUninit c.a0 1344 ∗ T1344) ⊢
      c.wp 465 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
    rw [hT1344_eq]; clear hT1344_eq; v2_unfold; iStart as [#hctx hheap hB hg0 [[[[hesD h1344] h1352] hg1360] hT1368]]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_465]; wp_steps; v2_forget64 h1344, (c.a0 + 1344#64) => u1344
    v2_opt_dealloc_hi hctx, c.deps, up.bufEs, up.capEs, pa1, sa, hesD, hheap, up.es63, up.es_ne, spqrStatesFromPb_ir_466 => (
      v2_forget64 h1352, (c.a0 + 1352#64) => u1352; v2_merge_u [hg0 u1344 u1352 hg1360], c.a0, [1344, 8, 8, 8] => hg0_1368
      iApply (h467); v2_frame!)
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_463]; wp_steps; v2_forget64 h1320, (c.a0 + 1320#64) => u1320
  v2_opt_dealloc_hi hctx, c.deps, up.bufHdr, up.capHdr, pa1, sa, hhdrD, hheap, up.hdr63, up.hdr_ne, spqrStatesFromPb_ir_464 => (
    v2_forget64 h1328, (c.a0 + 1328#64) => u1328; v2_merge_u [hg0 u1320 u1328 hg1336], c.a0, [1320, 8, 8, 8] => hg0_1344
    iApply (h465); v2_frame!)

private theorem arm7_err_459 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (hcore : core388.length = 388) (hpad4 : pad4.length = 4) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 152 ∗
      W0 c.a0 192 up.bufRk ∗ U0 c.a0 200 1104 ∗ Arm7DropStack c.a0 uc up ∗
      U0 c.a0 1384 24 ∗ P0 c.a0 1408 (core388 ++ pad4) ∗ U0 c.a0 1800 512 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 459 [.i64 (BitVec.ofNat 64 up.capMk), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  dsimp only [Arm7DropStack]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hlive hg0 h32 hg40 h192 hg200 [h1304 [hg1312 [h1320 [h1328 [hg1336 [h1344 [h1352 [hg1360 [h1368 h1376]]]]]]]]] hg1384 henc392 hg1800 ha1]
  iMod (up.reclaimHeaps) with [hlive] as hdrop
  dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
  have hspE : ptsTo (c.a0 + 1408#64) .full (core388 ++ pad4) =
      (ptsTo (c.a0 + 1408#64) .full core388 ∗ ptsTo (c.a0 + 1796#64) .full pad4) := by
    rw [ptsTo_append (by simp [hcore, hpad4]), hcore, BitVec.add_assoc]; rfl
  rw [hspE]; iDestruct henc392 as [hcP hp4]
  iDestruct (extract_polySlice_from_core388 m.Block (c.a0 + 1408#64) enc core388 (add_ofNat_bound c.hab0 (by decide)) hcore) with [hcP hcoreE] as [%h16 [hpoly hidx]]
  v2_forget hidx, ((c.a0 + 1408#64) + 0x180#64), (leBytes32_length _) => hidxU
  v2_forget hp4, (c.a0 + 1796#64), hpad4 => hp4U
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iCombine hsretU hpb hrkD hmkD hhdrD hesD hctD hg0 h32 hg40 h192 hg200 h1304 hg1312 h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384 hidxU hp4U hg1800 ha1 as hK459
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_459]; wp_steps
  v2_drop_glue hctx, (dropPoly16V2_fnSpecAt c.deps (c.a0 + 1408#64) (polyEncPolys enc) pa sa h16), hpoly, hheap, (add_ofNat_bound c.hab0 (by decide))
  iIntros ⟨%pa1, %hpa1, hpoly, hheap⟩
  iDestruct hK459 as [[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hrkD] hmkD] hhdrD] hesD] hctD] hg0] h32] hg40] h192] hg200] h1304] hg1312] h1320] h1328] hg1336] h1344] h1352] hg1360] h1368] h1376] hg1384] hidxU] hp4U] hg1800] ha1]
  wp_steps
  v2_forget64 h32, (c.a0 + 32#64) => u32; v2_forget64 h192, (c.a0 + 192#64) => u192
  v2_merge_u [hg0 u32 hg40 u192 hg200], c.a0, [32, 8, 152, 8, 1104] => hg0_1304
  v2_merge_uo [hg1384 hpoly hidxU hp4U hg1800], c.a0, 1384, [24, 384, 4, 4, 512] => hg1384_all
  iCombine hsretU hpb ha1 hhdrD hesD hctD h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384_all as hT1320
  v2_hide hT1320 => T1320, hT1320_eq
  iCombine hmkD h1304 hg1312 hT1320 as hT1304
  v2_hide hT1304 => T1304, hT1304_eq
  have h461 : (ctx ∗ m.Heap pa1 sa ∗ ptsToUninit c.a0 1304 ∗ T1304) ⊢
      c.wp 461 [.i64 (BitVec.ofNat 64 up.capMk), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
    rw [hT1304_eq]; clear hT1304_eq; v2_unfold; iStart as [#hctx hheap hg0 [[[hmkD h1304] hg1312] hT1320]]
    wp_block_hi; dsimp only [spqrStatesFromPb_ir_461]; wp_steps
    v2_opt_dealloc_hi hctx, c.deps, up.bufMk, up.capMk, pa1, sa, hmkD, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_462 => (
      v2_forget64 h1304, (c.a0 + 1304#64) => u1304; v2_merge_u [hg0 u1304 hg1312], c.a0, [1304, 8, 8] => hg0_1320
      rw [hT1320_eq]; clear hT1320_eq
      iDestruct hT1320 as [[[[[[[[[[[[[[hsretU hpb] ha1] hhdrD] hesD] hctD] h1320] h1328] hg1336] h1344] h1352] hg1360] h1368] h1376] hg1384_all]
      iApply (arm7_err_463 c uc up pa1 sa ⟨hok.1, by omega, hok.2.2⟩); v2_frame!)
  v2_opt_dealloc_hi hctx, c.deps, up.bufRk, up.capRk, pa1, sa, hrkD, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_460 => (
    iApply (h461); v2_frame!)

private theorem arm7_err_496 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (hcore : core388.length = 388) (hpad4 : pad4.length = 4) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗
      ptsToUninit c.a0 1272 ∗ Arm7Uc1272 c.a0 uc up ∗
      W0 c.a0 1400 (polyEncTag64 enc) ∗ P0 c.a0 1408 (core388 ++ pad4) ∗
      U0 c.a0 1800 512 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 496 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
  dsimp only [Arm7Uc1272]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hlive hg0 [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]] h1400 h1408 hg1800 ha1]
  have hencP := polyEncoderTag64_to_own m (c.a0 + 1400#64) enc core388 pad4 (add_ofNat_bound c.hab0 (by decide)) hcore hpad4
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hencP
  iDestruct (hencP) with [h1400 h1408 hcoreE] as hencOwn
  dsimp only [Ct1SentUcParts.liveHeaps]; iDestruct hlive as [hrkB [hmkB [hhdrB [hesB hctB]]]]
  have hp_rk := pack_byteVec_hdr m (c.a0 + 1272#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hab0 (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have hp_mk := pack_byteVec_hdr m (c.a0 + 1296#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hab0 (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have hp_hdr := pack_byteVec_hdr m (c.a0 + 1320#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hab0 (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
  have hp_es := pack_byteVec_hdr m (c.a0 + 1344#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hab0 (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
  have hp_ct1 := pack_byteVec_hdr m (c.a0 + 1368#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hab0 (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp_rk hp_mk hp_hdr hp_es hp_ct1
  iDestruct (hp_rk) with [h1272 h1280 h1288 hrkB] as hrkOwn
  iDestruct (hp_mk) with [h1296 h1304 h1312 hmkB] as hmkOwn
  iDestruct (hp_hdr) with [h1320 h1328 h1336 hhdrB] as hhdrOwn
  iDestruct (hp_es) with [h1344 h1352 h1360 hesB] as hesOwn
  iDestruct (hp_ct1) with [h1368 h1376 h1384 hctB] as hctOwn
  have hucOwn : (SpqrByteVecOwn m.Block (c.a0 + 1272#64) .full uc.auth.rootKey ∗
      SpqrByteVecOwn m.Block (c.a0 + 1296#64) .full uc.auth.macKey ∗ SpqrByteVecOwn m.Block (c.a0 + 1320#64) .full uc.hdr ∗
      SpqrByteVecOwn m.Block (c.a0 + 1344#64) .full uc.es ∗ SpqrByteVecOwn m.Block (c.a0 + 1368#64) .full uc.ct1 ∗
      ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) ⊢ UnchunkedCt1SentOwn m.Block (c.a0 + 1272#64) .full uc := by
    dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iStart as [a1 [a2 [a3 [a4 [a5 a6]]]]]
    iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
    iFrame [a3 a4 a5 a6]; iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
    iFrame!
  iDestruct (hucOwn) with [hrkOwn hmkOwn hhdrOwn hesOwn hctOwn h1392] as hucP
  iCombine hsretU hpb hg0 hg1800 ha1 as hK496
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_496]; wp_steps
  v2_drop_glue hctx, (dropPolyEncV2_fnSpecAt c.deps (c.a0 + 1400#64) enc pa sa), hencOwn, hheap, (add_ofNat_bound c.hab0 (by decide))
  iIntros ⟨%pa1, %hpa1, hencOwn, hheap⟩
  wp_steps
  v2_drop_glue hctx, (dropCt1SentV2_fnSpecAt c.deps (c.a0 + 1272#64) uc pa1 sa), hucP, hheap, (add_ofNat_bound c.hab0 (by decide))
  iIntros ⟨%pa2, %hpa2, hucP, hheap⟩
  wp_steps; wp_jump
  iDestruct hK496 as [[[[hsretU hpb] hg0] hg1800] ha1]
  v2_merge_u [hg0 hucP hencOwn hg1800], c.a0, [1272, 128, 400, 512] => ha0
  wp_block_hi; dsimp only [spqrStatesFromPb_ir_497]; wp_steps; wp_jump
  iApply (arm7_err_339 c 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) .stateDecode emp pa2 sa ⟨hok.1, by omega, hok.2.2⟩
    (by iStart as [_ [a [b d]]]; iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64))); iFrame!)); v2_frame!

private theorem arm7_ok_347_reclaim_gaps (a0 : BitVec 64)
    (v0 v32 v64 v72 v80 v88 v96 v104 v112 v120 v128 v144 v152 v168 v192 v200 v216 v224 v240 v1328 : BitVec 64)
    (v8 v40 : BitVec 128) (d328 s770 enc392 : List (BitVec 8))
    (hd328 : d328.length = 328) (hs770 : s770.length = 40) (henc392 : enc392.length = 392) :
    ((ptsTo a0 .full (leBytes64 v0) ∗ ptsTo (a0 + 8#64) .full (leBytes128 v8) ∗ ptsToUninit (a0 + 24#64) 8 ∗
      ptsTo (a0 + 32#64) .full (leBytes64 v32) ∗ ptsTo (a0 + 40#64) .full (leBytes128 v40) ∗ ptsToUninit (a0 + 56#64) 8 ∗
      ptsTo (a0 + 64#64) .full (leBytes64 v64) ∗ ptsTo (a0 + 72#64) .full (leBytes64 v72)) ∗
     (ptsTo (a0 + 80#64) .full (leBytes64 v80) ∗ ptsTo (a0 + 88#64) .full (leBytes64 v88) ∗
      ptsTo (a0 + 96#64) .full (leBytes64 v96) ∗ ptsTo (a0 + 104#64) .full (leBytes64 v104) ∗
      ptsTo (a0 + 112#64) .full (leBytes64 v112) ∗ ptsTo (a0 + 120#64) .full (leBytes64 v120) ∗
      ptsTo (a0 + 128#64) .full (leBytes64 v128) ∗ ptsToUninit (a0 + 136#64) 4) ∗
     (ptsTo (a0 + 144#64) .full (leBytes64 v144) ∗ ptsTo (a0 + 152#64) .full (leBytes64 v152) ∗
      ptsTo (a0 + 168#64) .full (leBytes64 v168) ∗ ptsToUninit (a0 + 176#64) 4 ∗
      ptsTo (a0 + 192#64) .full (leBytes64 v192) ∗ ptsTo (a0 + 200#64) .full (leBytes64 v200) ∗
      ptsTo (a0 + 216#64) .full (leBytes64 v216) ∗ ptsTo (a0 + 224#64) .full (leBytes64 v224) ∗
      ptsTo (a0 + 240#64) .full (leBytes64 v240) ∗ ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 848#64) 8) ∗
     (ptsTo (a0 + 904#64) .full d328 ∗ ptsTo (a0 + 1232#64) .full s770 ∗ ptsToUninit (a0 + 1272#64) 56 ∗
      ptsTo (a0 + 1328#64) .full (leBytes64 v1328) ∗ ptsToUninit (a0 + 1336#64) 72 ∗
      ptsTo (a0 + 1408#64) .full enc392 ∗ ptsToUninit (a0 + 1800#64) 96 ∗ ptsToUninit (a0 + 1936#64) 376)) ⊢ |==> V2OkStageGaps a0 := by
  iStart as [[h0 [h8 [hg24 [h32 [h40u [hg56 [h64u h72u]]]]]]] [[h80u [h88 [h96 [h104 [h112 [h120 [h128 hg136]]]]]]] [[h144u [h152 [h168 [hg176a [h192 [h200 [h216u [h224 [h240 [hg576 hg848]]]]]]]]]] [hd328 [hs770_src [hg1272 [h1328 [hg1336 [henc392 [hg1800a hg1936]]]]]]]]]]
  v2_forget64 h0, a0 => u0; v2_forget128 h8, (a0 + 8#64) => u8; v2_forget64 h32, (a0 + 32#64) => u32
  v2_forget128 h40u, (a0 + 40#64) => u40; v2_forget64 h64u, (a0 + 64#64) => u64; v2_forget64 h72u, (a0 + 72#64) => u72
  v2_forget64 h80u, (a0 + 80#64) => u80; v2_forget64 h88, (a0 + 88#64) => u88; v2_forget64 h96, (a0 + 96#64) => u96
  v2_forget64 h104, (a0 + 104#64) => u104; v2_forget64 h112, (a0 + 112#64) => u112; v2_forget64 h120, (a0 + 120#64) => u120
  v2_forget64 h128, (a0 + 128#64) => u128; v2_forget64 h144u, (a0 + 144#64) => u144; v2_forget64 h152, (a0 + 152#64) => u152
  v2_forget64 h168, (a0 + 168#64) => u168; v2_forget64 h192, (a0 + 192#64) => u192; v2_forget64 h200, (a0 + 200#64) => u200
  v2_forget64 h216u, (a0 + 216#64) => u216; v2_forget64 h224, (a0 + 224#64) => u224; v2_forget64 h240, (a0 + 240#64) => u240
  v2_forget hd328, (a0 + 904#64), hd328 => u904; v2_forget hs770_src, (a0 + 1232#64), hs770 => u1232
  v2_forget64 h1328, (a0 + 1328#64) => u1328; v2_forget henc392, (a0 + 1408#64), henc392 => u1408
  v2_merge_u [u0 u8 hg24 u32 u40 hg56 u64 u72], a0, [8, 16, 8, 8, 16, 8, 8, 8] => hgap0a
  v2_merge_uo [u80 u88 u96 u104 u112 u120 u128 hg136], a0, 80, [8, 8, 8, 8, 8, 8, 8, 4] => hgap0b
  iDestruct (uninit_merge2 a0 80 60) with [hgap0a hgap0b] as hgap0
  v2_merge_uo [u144 u152], a0, 144, [8, 8] => hgap144; v2_merge_uo [u168 hg176a], a0, 168, [8, 4] => hgap168
  v2_merge_uo [u192 u200], a0, 192, [8, 8] => hgap192; v2_merge_uo [u216 u224], a0, 216, [8, 8] => hgap216
  v2_merge_uo [u904 u1232 hg1272 u1328 hg1336 u1408 hg1800a], a0, 904, [328, 40, 56, 8, 72, 392, 96] => hgap904
  dsimp only [V2OkStageGaps]; simp only [Nat.reduceAdd]; iModIntro; iFrame!

private theorem arm7_ok_347_merge_s770 (a0 : BitVec 64) (s770 : List (BitVec 8)) (hs770_len : s770.length = 40) :
    ((ptsTo (a0 + 1896#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 0 16) 0)) ∗
      ptsTo (a0 + 1912#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 16 16) 0))) ∗
      ptsTo (a0 + 1928#64) .full (leBytes64 (word64OfBytesLE (readSlice s770 32 8) 0))) ⊢
      ptsTo (a0 + 1896#64) .full s770 := by
  rw [leBytes128_word128_readSlice16 s770 0 (by omega), leBytes128_word128_readSlice16 s770 16 (by omega),
    leBytes64_word64_readSlice8 s770 32 (by omega)]
  apply Entails.of_eq
  rw [sepConj_assoc,
    merge_pts_off (base := a0) (o1 := 1912) (o2 := 1928) (n1 := 16) (n2 := 8) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append s770 16 16 8 (by omega),
    merge_pts_off (base := a0) (o1 := 1896) (o2 := 1912) (n1 := 16) (n2 := 24) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append s770 0 16 24 (by omega),
    show readSlice s770 0 40 = s770 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hs770_len)]]

private theorem arm7_ok_347_split_a0 (a0 : BitVec 64) :
    (ptsToUninit (a0 + 40#64) 48 ∗ ptsToUninit (a0 + 176#64) 8 ∗ ptsToUninit (a0 + 248#64) 336 ∗
      ptsToUninit (a0 + 616#64) 224 ∗ ptsToUninit (a0 + 1800#64) 512) ⊢
      (ptsToUninit (a0 + 40#64) 16 ∗ ptsToUninit (a0 + 56#64) 8 ∗ ptsToUninit (a0 + 64#64) 8 ∗
       ptsToUninit (a0 + 72#64) 8 ∗ ptsToUninit (a0 + 80#64) 8) ∗
      (ptsToUninit (a0 + 176#64) 4 ∗ ptsToUninit (a0 + 180#64) 4) ∗
      (ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8) ∗
      (ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗ ptsToUninit (a0 + 648#64) 16 ∗
       ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗ ptsToUninit (a0 + 696#64) 16 ∗
       ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗ ptsToUninit (a0 + 744#64) 16 ∗
       ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗ ptsToUninit (a0 + 792#64) 16 ∗
       ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16) ∗
      (ptsToUninit (a0 + 1800#64) 96 ∗ ptsToUninit (a0 + 1896#64) 16 ∗ ptsToUninit (a0 + 1912#64) 16 ∗
       ptsToUninit (a0 + 1928#64) 8 ∗ ptsToUninit (a0 + 1936#64) 376) := by
  v2_unfold; iStart as [hg40 [hg176 [hg248 [hg616 hg1800]]]]
  v2_split_uo hg40, a0, 40, [16, 8, 8, 8, 8] => [h40u [hg56 [h64u [h72u h80u]]]]
  v2_split_uo hg176, a0, 176, [4, 4] => [hg176a h180u]
  v2_split_uo hg248, a0, 248, [328, 8] => [hs100u hg576]
  v2_split_uo hg616, a0, 616, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] => [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u [h760u [h776u [h792u [h808u h824u]]]]]]]]]]]]]
  v2_split_uo hg1800, a0, 1800, [96, 16, 16, 8, 376] => [hg1800a [h1896u [h1912u [h1928u hg1936]]]]
  iFrame!

omit [SepPersistent ctx] in
private theorem arm7_ok_347_pack_sret (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (cap0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 pad4 mid376 enc392 b94 s250lo u250m s360 s770 : List (BitVec 8)) (wDone : BitVec 64)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hs770_def : s770 = readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone))
    (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 0 1)
    (hs250lo_len : s250lo.length = 24) (hs250lo_t23 : s250lo.take 23 = readSlice mid376 1 23)
    (hu250m : u250m.length = 8) (hs360_len : s360.length = 48)
    (hs360_lo : s360.take 23 = readSlice enc392 137 23)
    (hs360_hi : (s360.drop 32).take 15 = readSlice enc392 113 15) :
    let s250 := s250lo ++ u250m ++ readSlice enc392 160 232
    let rb := mkOk429Regs
      (word64OfBytesLE (readSlice enc392 8 8) 0)
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice enc392 89 4) 0) |||
        BitVec.zeroExtend 64
          (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice enc392 93 2) 0) |||
            BitVec.zeroExtend 32 ((readSlice enc392 95 1).headD 0#8) <<< 16) <<< 32)
      (word64OfBytesLE (readSlice enc392 64 8) 0)
      (word64OfBytesLE (readSlice enc392 72 8) 0)
      (BitVec.ofNat 64 up.capEs) up.bufEs
      (polyEncTag64 enc) (word64OfBytesLE (readSlice enc392 0 8) 0)
      (word128OfBytesLE (readSlice enc392 96 16) 0)
      (word64OfBytesLE (readSlice enc392 16 8) 0)
      (word64OfBytesLE (readSlice enc392 24 8) 0)
      (word64OfBytesLE (readSlice enc392 32 8) 0)
      (word64OfBytesLE (readSlice enc392 40 8) 0)
      (word64OfBytesLE (readSlice enc392 48 8) 0)
      (word64OfBytesLE (readSlice enc392 56 8) 0)
      (word64OfBytesLE (readSlice enc392 128 8) 0)
      (BitVec.ofNat 64 up.capRk) up.bufRk (BitVec.ofNat 64 up.capMk)
      (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.es.length)
      (word64OfBytesLE (readSlice enc392 80 8) 0)
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 88 1).headD 0#8)))
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 112 1).headD 0#8)))
      up.bufHdr (BitVec.ofNat 64 uc.hdr.length) up.bufCt1
      (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0)
    (V2SretWritten c.sretPtr rb b94 (BitVec.ofNat 64 cap0)
      (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
      (BitVec.ofNat 64 up.capHdr) (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
      (readSlice mid376 24 328) s250 s360 s770 up.bufMk ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) c.pb) := by
  intro s250 rb
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hs250_len : s250.length = 0x108 := by simp [s250, hs250lo_len, hu250m, readSlice_length (by omega : 160 + 232 ≤ enc392.length)]
  have hs250_lo' : s250.take 23 = readSlice mid376 1 23 := by
    dsimp only [s250]; rw [List.append_assoc, List.take_append_of_le_length (by omega), hs250lo_t23]
  have hs250_d : s250.drop 32 = readSlice enc392 160 232 := by
    dsimp only [s250]; rw [List.drop_append, List.drop_of_length_le (by simp [hs250lo_len, hu250m]),
      show (s250lo ++ u250m).length = 32 by simp [hs250lo_len, hu250m], Nat.sub_self, List.drop_zero, List.nil_append]
  have h8_q : leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0) =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch := leBytes128_word128_exact _ (by simp)
  exact arm7_pack_ok_v2 c uc up cap0 enc dec core388 pad4 mid376 wDone rb b94
    (BitVec.ofNat 64 cap0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
    (BitVec.ofNat 64 up.capHdr) (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
    (readSlice mid376 24 328) s250 s360 s770 up.bufMk
    hcore hpad4 hmid hs250_len hs360_len hres rfl
    (by
      rw [henc392_def]
      exact v2_sretBytes008_190_of_enc392 rb enc392 s250 s360 henc392_len hs250_d hs360_lo hs360_hi
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (v2_x28_take7_of_readSlice enc392 88 (by omega)) rfl rfl rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb, mkOk429Regs]; exact h8_q) rfl hb94_0 hs250_lo' rfl hs770_def hwDone

private theorem arm7_ok_347 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (cap0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 pad4 mid376 enc392 dec368 : List (BitVec 8)) (wDone : BitVec 64)
    (b94 s250lo u250m s360 : List (BitVec 8)) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec368_def : readSlice mid376 24 328 ++ (readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)) = dec368)
    (hb94_len : b94.length = 4) (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 0 1)
    (hs250lo_len : s250lo.length = 24) (hs250lo_t23 : s250lo.take 23 = readSlice mid376 1 23)
    (hu250m : u250m.length = 8) (hs360_len : s360.length = 48)
    (hs360_lo : s360.take 23 = readSlice enc392 137 23)
    (hs360_hi : (s360.drop 32).take 15 = readSlice enc392 113 15)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsTo c.a0 .full (leBytes64 (word64OfBytesLE (readSlice enc392 128 8) 0)) ∗
      P0 c.a0 8 (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗ U0 c.a0 24 8 ∗
      W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 48 ∗ W0 c.a0 88 up.bufEs ∗
      W0 c.a0 96 (word64OfBytesLE (readSlice enc392 0 8) 0) ∗ W0 c.a0 104 (word64OfBytesLE (readSlice enc392 24 8) 0) ∗
      W0 c.a0 112 up.bufCt1 ∗ W0 c.a0 120 (word64OfBytesLE (readSlice enc392 72 8) 0) ∗
      W0 c.a0 128 (word64OfBytesLE (readSlice enc392 64 8) 0) ∗ U0 c.a0 136 4 ∗ P0 c.a0 140 b94 ∗
      U0 c.a0 144 8 ∗ W0 c.a0 152 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 160 (BitVec.ofNat 64 cap0) ∗
      W0 c.a0 168 (word64OfBytesLE (readSlice enc392 32 8) 0) ∗ U0 c.a0 176 8 ∗ W0 c.a0 184 (BitVec.ofNat 64 up.capHdr) ∗
      W0 c.a0 192 up.bufRk ∗ W0 c.a0 200 (BitVec.ofNat 64 uc.auth.macKey.length) ∗ W0 c.a0 208 (BitVec.ofNat 64 up.capCt1) ∗
      U0 c.a0 216 8 ∗ W0 c.a0 224 (BitVec.ofNat 64 uc.es.length) ∗ W0 c.a0 232 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
      W0 c.a0 240 (word64OfBytesLE (readSlice enc392 16 8) 0) ∗ U0 c.a0 248 336 ∗ P0 c.a0 584 s250lo ∗
      P0 c.a0 608 u250m ∗ U0 c.a0 616 224 ∗ W0 c.a0 840 (word64OfBytesLE (readSlice enc392 384 8) 0) ∗
      U0 c.a0 848 8 ∗ P0 c.a0 856 s360 ∗ P0 c.a0 904 dec368 ∗ U0 c.a0 1272 56 ∗ W0 c.a0 1328 up.bufHdr ∗
      U0 c.a0 1336 72 ∗ P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 512 ∗ ptsTo c.a1 .full (leBytes64 up.bufMk)) ⊢
      c.wp 347 [.i64 (word64OfBytesLE (readSlice enc392 40 8) 0),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 88 1).headD 0#8))),
        .i64 (word64OfBytesLE (readSlice enc392 80 8) 0),
        .v128 (word128OfBytesLE (readSlice enc392 256 16) 0), .i64 (BitVec.zeroExtend 64 0x148#32),
        .i64 (word64OfBytesLE (readSlice enc392 8 8) 0), .i64 c.sretPtr, .i64 (polyEncTag64 enc),
        .i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 uc.hdr.length)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  have hab0 : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  dsimp only [StatesV2Ctx.base, BaseErr, StatesV2Ctx.wp, StatesV2Ctx.a0, StatesV2Ctx.a1, U0, W0, P0]
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hlive hcoreD h0 h8 hg24 h32 hg40 h88 h96 h104 h112 h120 h128 hg136 h140 h144u h152 h160 h168 hg176 h184 h192 h200 h208 h216u h224 h232 h240 hg248 h584 h608 hg616 h840 hg848 h856 hdec368 hg1272 h1328 hg1336 henc392 hg1800 ha1]
  iDestruct (arm7_ok_347_split_a0 (allocaBase 0)) with [hg40 hg176 hg248 hg616 hg1800] as
    [[h40u [hg56 [h64u [h72u h80u]]]] [[hg176a h180u] [[hs100u hg576] [[h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u [h760u [h776u [h792u [h808u h824u]]]]]]]]]]]]] [hg1800a [h1896u [h1912u [h1928u hg1936]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  set s770 := readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
  have hs770_len : s770.length = 40 := by simp [s770, readSlice_length (by omega : 352 + 24 ≤ mid376.length)]
  have hspDec368 : ptsTo (allocaBase 0 + 904#64) .full dec368 =
      (ptsTo (allocaBase 0 + 904#64) .full (readSlice mid376 24 328) ∗ ptsTo (allocaBase 0 + 1232#64) .full s770) := by
    rw [← hdec368_def, ptsTo_append (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length), hs770_len]),
      readSlice_length (by omega : 24 + 328 ≤ mid376.length)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hspDec368]; iDestruct hdec368 as [hd328 hs770_src]
  have h8_q : leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch =
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0) :=
    (leBytes128_word128_exact _ (by simp)).symm
  rw [h8_q]
  iCombine hsretU hpb hheap hcoreE hlive hcoreD hg24 hg56 hg136 h140 h160 hg176a h184 h208 hg576 h584 h608 h840 hg848 h856 hg1272 hg1336 hg1800a hg1936 ha1 as hK347
  v2_block spqrStatesFromPb_ir_347
  iApply (wpOps_frame_opaque); iFrame [hK347]; iIntros %K347 %hK347
  v2_auto_steps
  v2_memcpy hctx, deps, (readSlice mid376 24 328), hs100u, hd328, (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length)]), (add_ofNat_bound hab0 (by decide) (by decide)), (add_ofNat_bound hab0 (by decide) (by decide))
  iIntros %_mc [hs100P [hd328 %_hmc]]
  v2_auto_steps
  rw [hK347]; clear hK347; iIntros hK347
  v2_term spqrStatesFromPb_ir_347; v2_jump_fast
  try simp only [Nat.reduceAdd]
  try rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  try rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iDestruct hK347 as [[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hheap] hcoreE] hlive] hcoreD] hg24] hg56] hg136] h140] h160] hg176a] h184] h208] hg576] h584] h608] h840] hg848] h856] hg1272] hg1336] hg1800a] hg1936] ha1]
  iCombine h584 h608 h616u h632u as hs250_1; iCombine h648u h664u h680u h696u as hs250_2
  iCombine h712u h728u h744u h760u as hs250_3; iCombine h776u h792u h808u h824u h840 as hs250_4
  simp only [sepConj_assoc]
  iCombine hs250_3 hs250_4 as hs250_34; iCombine hs250_2 hs250_34 as hs250_234; iCombine hs250_1 hs250_234 as hs250_all
  iDestruct (v2_merge_s250_24_8_L (allocaBase 0) s250lo u250m enc392 160 hs250lo_len hu250m (by omega)) with [hs250_all] as hs250P
  iCombine h1896u h1912u h1928u as hs770_raw
  iDestruct (arm7_ok_347_merge_s770 (allocaBase 0) s770 hs770_len) with [hs770_raw] as hs770P
  iCombine h0 h8 hg24 h32 h40u hg56 h64u h72u as hrg1; iCombine h80u h88 h96 h104 h112 h120 h128 hg136 as hrg2
  iCombine h144u h152 h168 hg176a h192 h200 h216u h224 h240 hg576 hg848 as hrg3
  iCombine hd328 hs770_src hg1272 h1328 hg1336 henc392 hg1800a hg1936 as hrg4
  simp only [sepConj_assoc]
  iCombine hrg3 hrg4 as hrg34; iCombine hrg2 hrg34 as hrg234; iCombine hrg1 hrg234 as hrgAll
  iMod (arm7_ok_347_reclaim_gaps (allocaBase 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (readSlice mid376 24 328) s770 enc392 (readSlice_length (by omega)) hs770_len henc392_len) with [hrgAll] as hgaps
  set s250 := s250lo ++ u250m ++ readSlice enc392 160 232
  have hs250_len : s250.length = 0x108 := by simp [s250, hs250lo_len, hu250m, readSlice_length (by omega : 160 + 232 ≤ enc392.length)]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (BitVec.ofNat 64 cap0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
    (BitVec.ofNat 64 up.capHdr) (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
    (readSlice mid376 24 328) s250 s360 s770 up.bufMk
    (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pb physAvail slotsAvail pa sa hab hsret hb94_len (leBytes32_length _)
    (readSlice_length (by omega)) hs250_len hs360_len hs770_len hpa hsa ?_)
  · iSplitL []; · iExact #hctx
    iFrame [hsretU hpb hheap hcoreE hlive hcoreD hgaps]
    dsimp only [V2OkStageOwn]; iFrame [h140 h160 h180u h184 h208 h232 hs100P hs250P h856 hs770P ha1]
  · exact arm7_ok_347_pack_sret ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ uc up cap0 enc dec
      core388 pad4 mid376 enc392 b94 s250lo u250m s360 s770 wDone hres hcore hpad4 hmid hwDone henc392_def rfl
      hb94_0 hs250lo_len hs250lo_t23 hu250m hs360_len hs360_lo hs360_hi

private theorem arm7_ok_346_split_a0 (a0 : BitVec 64) :
    (ptsToUninit a0 32 ∗ ptsToUninit (a0 + 40#64) 152 ∗ ptsToUninit (a0 + 200#64) 1104) ⊢
      (ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 16 ∗ ptsToUninit (a0 + 24#64) 8) ∗
      (ptsToUninit (a0 + 40#64) 48 ∗ ptsToUninit (a0 + 88#64) 8 ∗ ptsToUninit (a0 + 96#64) 8 ∗
       ptsToUninit (a0 + 104#64) 8 ∗ ptsToUninit (a0 + 112#64) 8 ∗ ptsToUninit (a0 + 120#64) 8 ∗
       ptsToUninit (a0 + 128#64) 8 ∗ ptsToUninit (a0 + 136#64) 4 ∗ ptsToUninit (a0 + 140#64) 4 ∗
       ptsToUninit (a0 + 144#64) 8 ∗ ptsToUninit (a0 + 152#64) 8 ∗ ptsToUninit (a0 + 160#64) 8 ∗
       ptsToUninit (a0 + 168#64) 8 ∗ ptsToUninit (a0 + 176#64) 8 ∗ ptsToUninit (a0 + 184#64) 8) ∗
      (ptsToUninit (a0 + 200#64) 8 ∗ ptsToUninit (a0 + 208#64) 8 ∗ ptsToUninit (a0 + 216#64) 8 ∗
       ptsToUninit (a0 + 224#64) 8 ∗ ptsToUninit (a0 + 232#64) 8 ∗ ptsToUninit (a0 + 240#64) 8 ∗
       ptsToUninit (a0 + 248#64) 336 ∗ ptsToUninit (a0 + 584#64) 24 ∗ ptsToUninit (a0 + 608#64) 8 ∗
       ptsToUninit (a0 + 616#64) 224 ∗ ptsToUninit (a0 + 840#64) 8 ∗ ptsToUninit (a0 + 848#64) 8 ∗
       ptsToUninit (a0 + 856#64) 24 ∗ ptsToUninit (a0 + 880#64) 8 ∗ ptsToUninit (a0 + 888#64) 16 ∗
       ptsToUninit (a0 + 904#64) 368 ∗ ptsToUninit (a0 + 1272#64) 32) := by
  v2_unfold; iStart as [hg0 [hg40 hg200]]
  v2_split_u hg0, a0, [8, 16, 8] => [h0u [h8u hg24]]
  v2_split_uo hg40, a0, 40, [48, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 8] => [hg40a [h88u [h96u [h104u [h112u [h120u [h128u [hg136 [h140u [h144u [h152u [h160u [h168u [hg176 h184u]]]]]]]]]]]]]]
  v2_split_uo hg200, a0, 200, [8, 8, 8, 8, 8, 8, 336, 24, 8, 224, 8, 8, 24, 8, 16, 368, 32] => [h200u [h208u [h216u [h224u [h232u [h240u [hg248 [h584u [h608u [hg616 [h840u [hg848 [h856u [h880u [h888u [h904u hg1272a]]]]]]]]]]]]]]]]
  iFrame!

private theorem arm7_ok_346_reclaim (a0 : BitVec 64)
    (w1304 w1312 w1320 w1336 w1344 w1352 w1360 w1368 w1376 : BitVec 64)
    (b1384 dec32 dec368 : List (BitVec 8))
    (h16 : b1384.length = 16) (h32 : dec32.length = 32) (h368 : dec368.length = 368) :
    ((ptsToUninit (a0 + 1272#64) 32 ∗ ptsTo (a0 + 1304#64) .full (leBytes64 w1304) ∗
      ptsTo (a0 + 1312#64) .full (leBytes64 w1312) ∗ ptsTo (a0 + 1320#64) .full (leBytes64 w1320)) ∗
     (ptsTo (a0 + 1336#64) .full (leBytes64 w1336) ∗ ptsTo (a0 + 1344#64) .full (leBytes64 w1344) ∗
      ptsTo (a0 + 1352#64) .full (leBytes64 w1352) ∗ ptsTo (a0 + 1360#64) .full (leBytes64 w1360) ∗
      ptsTo (a0 + 1368#64) .full (leBytes64 w1368) ∗ ptsTo (a0 + 1376#64) .full (leBytes64 w1376) ∗
      ptsTo (a0 + 1384#64) .full b1384 ∗ ptsToUninit (a0 + 1400#64) 8) ∗
     (ptsToUninit (a0 + 1800#64) 96 ∗ ptsTo (a0 + 1896#64) .full dec32 ∗
      ptsTo (a0 + 1928#64) .full dec368 ∗ ptsToUninit (a0 + 2296#64) 16)) ⊢
      |==> (ptsToUninit (a0 + 1272#64) 56 ∗ ptsToUninit (a0 + 1336#64) 72 ∗ ptsToUninit (a0 + 1800#64) 512) := by
  iStart as [[hg1272a [h1304 [h1312 h1320]]] [[h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 hg1400]]]]]]] [hg1800 [hdec32 [hdec368 hg2296]]]]]
  v2_forget64 h1304, (a0 + 1304#64) => u1304; v2_forget64 h1312, (a0 + 1312#64) => u1312
  v2_forget64 h1320, (a0 + 1320#64) => u1320; v2_forget64 h1336, (a0 + 1336#64) => u1336
  v2_forget64 h1344, (a0 + 1344#64) => u1344; v2_forget64 h1352, (a0 + 1352#64) => u1352
  v2_forget64 h1360, (a0 + 1360#64) => u1360; v2_forget64 h1368, (a0 + 1368#64) => u1368
  v2_forget64 h1376, (a0 + 1376#64) => u1376; v2_forget h1384, (a0 + 1384#64), h16 => u1384
  v2_forget hdec32, (a0 + 1896#64), h32 => u1896; v2_forget hdec368, (a0 + 1928#64), h368 => u1928
  v2_merge_uo [hg1272a u1304 u1312 u1320], a0, 1272, [32, 8, 8, 8] => hg1272_56
  v2_merge_uo [u1336 u1344 u1352 u1360 u1368 u1376 u1384 hg1400], a0, 1336, [8, 8, 8, 8, 8, 8, 16, 8] => hg1336_72
  v2_merge_uo [hg1800 u1896 u1928 hg2296], a0, 1800, [96, 32, 368, 16] => hg1800_512
  iModIntro; iFrame!

private theorem arm7_ok_346_pure (cap0 ptsN : Nat) (mid376 enc392 dec400 u250lo u360lo u360m u360hi : List (BitVec 8))
    (wDone : BitVec 64)
    (hmid : mid376.length = 376) (henc : enc392.length = 392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone = dec400)
    (hu250lo : u250lo.length = 24) (hu360lo : u360lo.length = 24) (hu360m : u360m.length = 8) (hu360hi : u360hi.length = 16) :
    let b584 := writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice (dec400.take 32) 9 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice (dec400.take 32) 24 8) 0))
    let b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice enc392 152 8) 0))
    let b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice enc392 120 8) 0))
    (readSlice mid376 24 328 ++ (readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone)) = readSlice dec400 32 368) ∧
    ([(leBytes32 (BitVec.zeroExtend 32 ((readSlice (dec400.take 32) 8 1).headD 0#8))).getD 0 0#8] = readSlice mid376 0 1) ∧
    b584.length = 24 ∧ b584.take 23 = readSlice mid376 1 23 ∧
    b856.length = 24 ∧ b888.length = 16 ∧
    (b856 ++ u360m ++ b888).length = 48 ∧
    (b856 ++ u360m ++ b888).take 23 = readSlice enc392 137 23 ∧
    ((b856 ++ u360m ++ b888).drop 32).take 15 = readSlice enc392 113 15 := by
  intro b584 b856 b888
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  have hdec32_sl : ∀ o n, o + n ≤ 32 → readSlice (dec400.take 32) o n = readSlice dec400 o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hrm : ∀ o n, o + n ≤ 376 → readSlice dec400 (8 + o) n = readSlice mid376 o n := fun o n ho => by
    rw [← hdec400_def]; exact v2_dec400_readSlice_mid cap0 ptsN mid376 wDone hmid o n ho
  have hdec368_eq : readSlice dec400 32 368 =
      readSlice mid376 24 328 ++ (readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone)) := by
    rw [← hdec400_def, List.append_assoc, List.append_assoc,
      readSlice_append_right (by rw [leBytes64_length]; omega), leBytes64_length, show 32 - 8 = 24 from rfl]
    unfold readSlice; rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp [hmid]),
      show (mid376.drop 352).take 24 = mid376.drop 352 from List.take_of_length_le (by simp [hmid]),
      show mid376.drop 352 = (mid376.drop 24).drop 328 by rw [List.drop_drop]]
    simp only [← List.append_assoc, List.take_append_drop]
  have hb94_0 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice (dec400.take 32) 8 1).headD 0#8))).getD 0 0#8] = readSlice mid376 0 1 := by
    rw [hdec32_sl 8 1 (by decide), hrm 0 1 (by decide)]; exact v2_leBytes32_getD0_readSlice1 mid376 0 (by omega)
  have h584p : b584.length = 24 ∧ b584.take 23 = readSlice mid376 1 23 := by
    dsimp only [b584]
    rw [hdec32_sl 9 16 (by decide), hdec32_sl 24 8 (by decide), hrm 1 16 (by decide), hrm 16 8 (by decide)]
    exact v2_copy23_take23 u250lo mid376 1 hu250lo (by omega)
  have h856p : b856.length = 24 ∧ b856.take 23 = readSlice enc392 137 23 := by
    dsimp only [b856]; exact v2_copy23_take23 u360lo enc392 137 hu360lo (by omega)
  have h888p : b888.length = 16 ∧ b888.take 15 = readSlice enc392 113 15 := by
    dsimp only [b888]
    rw [leBytes64_word64_readSlice8 enc392 113 (by omega), leBytes64_word64_readSlice8 enc392 120 (by omega)]
    exact ws_s360_hi_take15 u360hi enc392 113 hu360hi (by omega)
  refine ⟨hdec368_eq.symm, hb94_0, h584p.1, h584p.2, h856p.1, h888p.1, by simp [h856p.1, hu360m, h888p.1], ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact h856p.2
  · rw [List.drop_append, List.drop_of_length_le (by simp [h856p.1, hu360m]),
      show (b856 ++ u360m).length = 32 by simp [h856p.1, hu360m], Nat.sub_self, List.drop_zero, List.nil_append]
    exact h888p.2

private theorem arm7_ok_346 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (cap0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 pad4 mid376 enc392 dec400 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = dec400)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 152 ∗ W0 c.a0 192 up.bufRk ∗
      U0 c.a0 200 1104 ∗ W0 c.a0 1304 up.bufMk ∗ W0 c.a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ W0 c.a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ W0 c.a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      P0 c.a0 1384 (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗ U0 c.a0 1400 8 ∗
      P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 96 ∗ P0 c.a0 1896 dec400 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 346 [.i64 (BitVec.ofNat 64 cap0), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .i64 c.sretPtr, .i64 (polyEncTag64 enc), .i64 (BitVec.ofNat 64 up.capMk)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  have hab0 : (allocaBase 0).toNat + 2312 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  dsimp only [StatesV2Ctx.base, BaseErr, StatesV2Ctx.wp, StatesV2Ctx.a0, StatesV2Ctx.a1, U0, W0, P0]
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hlive hcoreD hg0 h32 hg40 h192 hg200 h1304 h1312 h1320 h1328 h1336 h1344 h1352 h1360 h1368 h1376 h1384 hg1400 henc392 hg1800 hdec400 hg2296 ha1]
  iDestruct (arm7_ok_346_split_a0 (allocaBase 0)) with [hg0 hg40 hg200] as
    [[h0u [h8u hg24]] [[hg40a [h88u [h96u [h104u [h112u [h120u [h128u [hg136 [h140u [h144u [h152u [h160u [h168u [hg176 h184u]]]]]]]]]]]]]]
      [h200u [h208u [h216u [h224u [h232u [h240u [hg248 [h584u [h608u [hg616 [h840u [hg848 [h856u [h880u [h888u [h904u hg1272a]]]]]]]]]]]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  iMaterialize h584u as ⟨%u250lo, %hu250lo, h584⟩; iMaterialize h608u as ⟨%u250m, %hu250m, h608⟩
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩; iMaterialize h880u as ⟨%u360m, %hu360m, h880⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  have hdec_sp := v2_split_dec400_32_368 (allocaBase 0 + 1896#64) dec400 hdec400_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec_sp
  rw [hdec_sp]; iDestruct hdec400 as [hdec32 hdec368]
  have h1384_q : leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch =
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0) :=
    (leBytes128_word128_exact _ (by simp)).symm
  rw [h1384_q]
  iCombine hsretU hpb hheap hcoreE hlive hcoreD hg24 h32 hg40a hg136 h144u hg176 h192 h216u hg248 h608 hg616 hg848 h880 hg1272a h1328 hg1400 hg1800 hg2296 as hK346
  v2_block spqrStatesFromPb_ir_346
  iApply (wpOps_frame_opaque); iFrame [hK346]; iIntros %K346 %hK346
  v2_auto_steps
  v2_memcpy hctx, deps, (readSlice dec400 32 368), h904u, hdec368, (by simp [readSlice_length (by omega : 32 + 368 ≤ dec400.length)]), (add_ofNat_bound hab0 (by decide) (by decide)), (add_ofNat_bound hab0 (by decide) (by decide))
  iIntros %_mc [h904P [hdec368 %_hmc]]
  v2_auto_steps
  rw [hK346]; clear hK346; iIntros hK346
  v2_term spqrStatesFromPb_ir_346; v2_jump_fast
  try rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iDestruct hK346 as [[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hheap] hcoreE] hlive] hcoreD] hg24] h32] hg40a] hg136] h144u] hg176] h192] h216u] hg248] h608] hg616] hg848] h880] hg1272a] h1328] hg1400] hg1800] hg2296]
  rw [← h1384_q]
  iCombine hg1272a h1304 h1312 h1320 as hr1
  iCombine h1336 h1344 h1352 h1360 h1368 h1376 h1384 hg1400 as hr2
  iCombine hg1800 hdec32 hdec368 hg2296 as hr3
  simp only [sepConj_assoc]
  iCombine hr2 hr3 as hr23; iCombine hr1 hr23 as hrAll
  iMod (arm7_ok_346_reclaim (allocaBase 0) _ _ _ _ _ _ _ _ _
    (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) (dec400.take 32) (readSlice dec400 32 368)
    (by simp) (by simp [hdec400_len]) (readSlice_length (by omega : 32 + 368 ≤ dec400.length))) with [hrAll] as [hg1272_56 [hg1336_72 hg1800_512]]
  obtain ⟨hdec368_eq, hb94_0, h584l, h584t, h856l, h888l, hs360l, hs360_lo, hs360_hi⟩ :=
    arm7_ok_346_pure cap0 dec.ptsNeeded mid376 enc392 dec400 u250lo u360lo u360m u360hi wDone
      hmid henc392_len hdec400_def hu250lo hu360lo hu360m hu360hi
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice enc392 152 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice enc392 120 8) 0))
  iDestruct (v2_stage_merge_s360 (allocaBase 0) b856 u360m b888 h856l hu360m h888l) with [h856 h880 h888] as hs360P
  iApply (arm7_ok_347 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ uc up cap0 enc dec core388 pad4 mid376 enc392 (readSlice dec400 32 368) wDone _ _ u250m (b856 ++ u360m ++ b888)
    pa sa hres hcore hpad4 hmid hwDone henc392_def hdec368_eq (leBytes32_length _) hb94_0 h584l h584t hu250m
    hs360l hs360_lo hs360_hi hpa hsa)
  dsimp only [StatesV2Ctx.base, BaseErr, StatesV2Ctx.a0, StatesV2Ctx.a1, U0, W0, P0]
  simp only [sepConj_assoc]
  iSplitL []; · iExact #hctx
  iFrame [hsretU hpb hheap hcoreE hlive hcoreD h0u h8u hg24 h32 hg40a h88u h96u h104u h112u]
  iFrame [h120u h128u hg136 h140u h144u h152u h160u h168u hg176 h184u h192 h200u h208u h216u h224u]
  iFrame [h232u h240u hg248 h584 h608 hg616 h840u hg848 hs360P h904P hg1272_56 h1328 hg1336_72 henc392 hg1800_512 ha1]

private theorem arm7_b345_dec (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (d : PolynomialDecoder)
    (core388 pad4 enc392 dec32 : List (BitVec 8)) (dCap : BitVec 64) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (henc_c : v.sendingCt1 = some epb) (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdec_c : v.receivingEk = some d) (hpts240 : d.ptsNeeded = 0x240#32)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (henc392_def : core388 ++ pad4 = enc392) (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingEk) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ OptDecHeap m.Block (some d) dCap dec32 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 152 ∗ W0 c.a0 192 up.bufRk ∗
      U0 c.a0 200 1072 ∗ Arm7Uc1272 c.a0 uc up ∗ W0 c.a0 1400 (polyEncTag64 enc) ∗ P0 c.a0 1408 enc392 ∗
      U0 c.a0 1800 512 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 345 [.i64 c.pbPtr, .i64 dCap, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .i64 c.sretPtr, .i64 (BitVec.ofNat 64 up.capMk), .i64 (polyEncTag64 enc)] := by
  v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hcoreE hlive hdecH hg0 h32 hg40 h192 hg200 huc1272 h1400 henc392 hg1800 ha1]
  iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
  rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, _, ht25⟩
  v2_split_uo hg1800, c.a0, 1800, [56, 8, 24, 8, 400, 16] => [hg1800a [h1856u [h1864u [h1888u [h1896u hg2296]]]]]
  iMaterialize h1864u as ⟨%u24, %hu24, h1864⟩
  have hu24_1 : (writeSlice u24 0 [(readSlice dec32 0 1).headD 0#8]).length = 24 := (writeSlice_length_eq (by simp [hu24])).trans hu24
  have hu24_2 : (writeSlice (writeSlice u24 0 [(readSlice dec32 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice dec32 1 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24_1, leBytes128_length]; decide)).trans hu24_1
  iCombine hsretU hpbLo hcoreE hlive hg0 h32 hg40 h192 hg200 huc1272 h1400 henc392 hg1800a hg2296 ha1 as hK345
  iCombine hK345 hheap hnest h1896u as hK345a
  wp_block; rw [(List.take_append_drop 10 spqrStatesFromPb_ir_345.ops).symm]; iApply (wpOpsG_append _ _)
  iCombine hK345a h1888u as hF1; iApply (wpOps_frame_opaque); iFrame [hF1]; iIntros %KP1 %hKP1
  conv => arg -1; pattern (spqrStatesFromPb_ir_345.ops.take 10); dsimp only [spqrStatesFromPb_ir_345, List.take]
  wp_steps
  v2_load_s hd32, c.pbPtr + 0xc0#64, dec32, 0; v2_loadQ_s hd32, c.pbPtr + 0xc0#64, dec32, 1
  v2_store_s h1864, c.a0 + 1864#64, u24, 0
  rw [hKP1]; clear hKP1; iIntros [hK345a h1888u]
  have hspD32 := v2_split_dec32_16_8_8 (c.pbPtr + 0xc0#64) dec32 h32
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspD32
  rw [hspD32]; iDestruct hd32 as [hd16 [hd24 hd32b]]
  rw [(List.take_append_drop 11 (spqrStatesFromPb_ir_345.ops.drop 10)).symm]; iApply (wpOpsG_append _ _)
  iCombine hK345a h1856u hd16 as hF2; iApply (wpOps_frame_opaque); iFrame [hF2]; iIntros %KP2 %hKP2
  conv => arg -1; pattern ((spqrStatesFromPb_ir_345.ops.drop 10).take 11); dsimp only [spqrStatesFromPb_ir_345, List.drop, List.take]
  wp_steps
  v2_loadPair64_p hd24, hd32b, c.pbPtr + 0xd0#64, c.pbPtr + 0xd8#64, (word64OfBytesLE (readSlice dec32 16 8) 0), (word64OfBytesLE (readSlice dec32 24 8) 0)
  v2_storeQ_s h1864, c.a0 + 1864#64, writeSlice u24 0 _, 1
  v2_store_s h1864, c.a0 + 1864#64, writeSlice (writeSlice u24 0 _) 1 _, 16
  rw [hKP2]; clear hKP2; iIntros [[hK345a h1856u] hd16]
  iDestruct hK345a as [[[hK345 hheap] hnest] h1896u]
  have hpkD := v2_pack_protoPolyDec_copy m (c.a0 + 1856#64) d capD bufD u24 dec32 (add_ofNat_bound c.hab0 (by decide)) hc59 hu24 h32 ht25
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkD
  iDestruct (hpkD) with [h1856u h1864 h1888u hnest] as hdec1856
  v2_forget hd16, (c.pbPtr + 0xc0#64), (show (dec32.take 16).length = 16 by simp [h32]) => ud0
  v2_forget64 hd24, (c.pbPtr + 0xd0#64) => ud16; v2_forget64 hd32b, (c.pbPtr + 0xd8#64) => ud24
  conv => arg -1; pattern ((spqrStatesFromPb_ir_345.ops.drop 10).drop 11); dsimp only [spqrStatesFromPb_ir_345, List.drop]
  wp_steps
  obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
  simp only [hdec_c, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
  iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1856#64) (pbToProtoPolyDecoder d) decRes pa sa) with [#hctx] as #hcallDec
  wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [h1896u hdec1856 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), hpa_ge, hsa_ge⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hpa1, hdecOut, h1856_40, hheap⟩
  iDestruct hK345 as [[[[[[[[[[[[[[hsretU hpbLo] hcoreE] hlive] hg0] h32] hg40] h192] hg200] huc1272] h1400] henc392] hg1800a] hg2296] ha1]
  v2_merge_u [hpbLo ud0 ud16 ud24], c.pbPtr, [0xc0, 16, 8, 8] => hpbAll
  cases decRes with
  | error errP =>
    dsimp only [PolyDecoderFromPbOutOwn]; iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_345; wp_br_t
    have herr_un := polyDecOut_err_to_uninit (c.a0 + 1896#64) errP
    dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at herr_un
    iCombine herrB herrRest as herrBR; iCombine hneg1 herrBR as herrAll; iMod (herr_un) with [herrAll] as u1896
    v2_forget64 h32, (c.a0 + 32#64) => u32; v2_forget64 h192, (c.a0 + 192#64) => u192
    v2_merge_u [hg0 u32 hg40 u192 hg200], c.a0, [32, 8, 152, 8, 1072] => hg0_1272
    v2_merge_uo [hg1800a h1856_40 u1896 hg2296], c.a0, 1800, [56, 40, 400, 16] => hg1800_512
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
        decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    rw [← henc392_def]
    iApply (arm7_err_496 c uc up enc core388 pad4 pa1 sa1 ⟨herr_pb, by omega, by omega⟩ hcore hpad4); v2_frame!
  | ok dec =>
    iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcoreD⟩
    rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_345; wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
    simp only [Nat.reduceAdd]
    have hdec400_m := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
    dsimp only [ptsToU64] at hdec400_m; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec400_m
    iDestruct (hdec400_m) with [hcap0P hmidP hptsP hdoneP] as hdec400
    dsimp only [Arm7Uc1272]; v2_unfold
    iDestruct huc1272 as [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]]
    v2_forget64 h1272, (c.a0 + 1272#64) => u1272; v2_forget64 h1280, (c.a0 + 1280#64) => u1280
    v2_forget64 h1288, (c.a0 + 1288#64) => u1288; v2_forget64 h1296, (c.a0 + 1296#64) => u1296
    v2_forget64 h1400, (c.a0 + 1400#64) => u1400
    v2_merge_uo [hg200 u1272 u1280 u1288 u1296], c.a0, 200, [1072, 8, 8, 8, 8] => hg200_1104
    v2_merge_uo [hg1800a h1856_40], c.a0, 1800, [56, 40] => hg1800_96
    have hm1384 : (ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗ ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) =
        ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) := by
      rw [ptsTo_append (by simp), leBytes64_length]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iCombine h1384 h1392 as h1384P; rw [hm1384]
    have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
        decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm7_ok_346 c uc up cap0 enc dec core388 pad4 mid376 enc392 _ wDone pa1 sa1 hres_pb hcore hpad4 hmid_len hwDone henc392_def rfl (by omega) (by omega)); v2_frame!

private theorem arm7_b344_enc (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 enc392 dec32 : List (BitVec 8)) (dCap : BitVec 64) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (henc_c : v.sendingCt1 = some epb) (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (henc392_def : core388 ++ pad4 = enc392) (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingEk) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 1232 ∗ Arm7Uc1272 c.a0 uc up ∗
      U0 c.a0 1400 504 ∗ P0 c.a0 1904 enc392 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 344 [.i64 up.bufRk, .i64 dCap, .i64 (polyEncTag64 enc), .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hcoreE hlive hdecH hg0 h32 hg40 huc1272 hg1400 hencSrc hg2296 ha1]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  v2_split_uo hg40, c.a0, 40, [152, 8, 704, 24, 344] => [hg40a [h192u [hg200 [h904u hg928]]]]
  v2_split_uo hg1400, c.a0, 1400, [8, 24, 368, 104] => [h1400u [h1408u [h1432u hg1800a]]]
  iMaterialize h904u as ⟨%u24s, %hu24s, h904⟩; iMaterialize h1408u as ⟨%u24d, %hu24d, h1408⟩
  have hspE := v2_split_enc392_24_368 (c.a0 + 1904#64) enc392 henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE
  rw [hspE]; iDestruct hencSrc as [henc24 henc368]
  have ht24 : (enc392.take 24).length = 24 := by simp [henc392_len]
  have h904_1 : (writeSlice u24s 0 (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24s, leBytes128_length]; decide)).trans hu24s
  have h1408_1 : (writeSlice u24d 0 [(readSlice (enc392.take 24) 0 1).headD 0#8]).length = 24 :=
    (writeSlice_length_eq (by simp [hu24d])).trans hu24d
  have hov := copy23_q16_u8_ov15 u24s (enc392.take 24) hu24s (by omega)
  iCombine hsretU hpbLo hd32 hheap hcoreE hlive hdecH hg0 h32 hg40a hg200 hg928 huc1272 hg1800a hg2296 ha1 as hK344
  wp_block; iApply (wpOps_frame_opaque); iFrame [hK344]; iIntros %K344 %hK344
  rw [(List.take_append_drop 21 spqrStatesFromPb_ir_344.ops).symm]; iApply (wpOpsG_append _ _)
  iCombine h1400u h1408 as h1400_8; iApply (wpOps_frame_opaque); iFrame [h1400_8]; iIntros %KP1 %hKP1
  conv => arg -1; pattern (spqrStatesFromPb_ir_344.ops.take 21); dsimp only [spqrStatesFromPb_ir_344, List.take]
  wp_steps
  v2_loadQ_s henc24, c.a0 + 1904#64, enc392.take 24, 1; v2_load_s henc24, c.a0 + 1904#64, enc392.take 24, 16
  v2_load_s henc24, c.a0 + 1904#64, enc392.take 24, 0
  v2_storeQ_s h904, c.a0 + 904#64, u24s, 0; v2_store_s h904, c.a0 + 904#64, writeSlice u24s 0 _, 15
  have h368l : (readSlice enc392 24 368).length = 368 := readSlice_length (by omega)
  v2_memcpy hctx, c.deps, (readSlice enc392 24 368), h1432u, henc368, (by rw [h368l]; rfl), (add_ofNat_bound c.hab0 (by decide) (by decide)), (add_ofNat_bound c.hab0 (by decide) (by decide))
  iIntros %_mc [h1432P [henc368 %_hmc]]; wp_steps
  rw [hKP1]; clear hKP1; iIntros [h1400u h1408]
  generalize hb904_def : writeSlice (writeSlice u24s 0 (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0)) = b904
  rw [hb904_def] at hov
  conv => arg -1; pattern (spqrStatesFromPb_ir_344.ops.drop 21); dsimp only [spqrStatesFromPb_ir_344, List.drop]
  wp_steps
  v2_loadQ_s h904, c.a0 + 904#64, b904, 0; v2_load_s h904, c.a0 + 904#64, b904, 15
  v2_store_s h1408, c.a0 + 1408#64, u24d, 0; v2_storeQ_s h1408, c.a0 + 1408#64, writeSlice u24d 0 _, 1
  have h1408_2 : (writeSlice (writeSlice u24d 0 [(readSlice (enc392.take 24) 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice b904 0 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [h1408_1, leBytes128_length]; decide)).trans h1408_1
  v2_store_s h1408, c.a0 + 1408#64, writeSlice (writeSlice u24d 0 _) 1 _, 16
  rw [hK344]; clear hK344; iIntros hK344
  iDestruct hK344 as [[[[[[[[[[[[[[[hsretU hpbLo] hd32] hheap] hcoreE] hlive] hdecH] hg0] h32] hg40a] hg200] hg928] huc1272] hg1800a] hg2296] ha1]
  rw [hov.2.1, hov.2.2]
  have hm1408 := v2_merge_enc392_b24_368 (c.a0 + 1408#64) u24d enc392 hu24d henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1408
  iDestruct (hm1408) with [h1408 h1432P] as henc1408
  v2_forget h904, (c.a0 + 904#64), hov.1 => u904
  v2_forget henc24, (c.a0 + 1904#64), ht24 => u1904; v2_forget henc368, (c.a0 + 1928#64), h368l => u1928
  v2_merge_uo [hg200 u904 hg928], c.a0, 200, [704, 24, 344] => hg200_1072
  v2_merge_uo [hg1800a u1904 u1928 hg2296], c.a0, 1800, [104, 24, 368, 16] => hg1800_512
  v2_term spqrStatesFromPb_ir_344
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_forget hd32, (c.pbPtr + 0xc0#64), h32 => ud32; iDestruct (uninit_merge2 c.pbPtr 0xc0 32) with [hpbLo ud32] as hpbAll
    iMod (arm7_uc1272_to_drop c.a0 uc up) with [huc1272] as [u1272 [hds u1384]]
    v2_forget64 h1400u, (c.a0 + 1400#64) => u1400
    v2_merge_uo [hg200_1072 u1272], c.a0, 200, [1072, 32] => hg200_1104
    v2_merge_uo [u1384 u1400], c.a0, 1384, [16, 8] => hg1384_24
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        hdec_c, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
        decoderFromPbStateDecode, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hdec_c, optDecPhys, optDecSlots, Nat.sub_zero] at hpa_sub hsa_sub
    rw [← henc392_def]
    iApply (arm7_err_459 c uc up enc core388 pad4 pa sa ⟨herr_pb, hpa_sub, hsa_sub⟩ hcore hpad4); v2_frame!
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
    iApply (arm7_b345_dec c v u uc up epb enc d core388 pad4 enc392 dec32 (BitVec.ofNat 64 capD) pa sa hpb huc hct1Res henc_c hencRes hdec_c (by simpa [hdec_c] using hdecOk) hcore hpad4 henc392_def h32 hpa_ge hsa_ge hpa_sub hsa_sub); v2_frame!

private theorem arm7_b125_enc (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (epb : PolynomialEncoder)
    (capE : Nat) (dCap : BitVec 64) (enc48 dec32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (henc_c : v.sendingCt1 = some epb) (hc63 : capE < 2 ^ 63)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpa_ge : optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk ≤ pa)
    (hsa_ge : optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - (optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - (optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 capE)) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ up.liveHeaps ∗ ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capE (enc48.take 44) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit c.a0 1272 ∗ Arm7Uc1272 c.a0 uc up ∗
      U0 c.a0 1400 912 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 125 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 capE), .i64 (BitVec.ofNat 64 up.capRk), .i64 up.bufRk,
        .i64 dCap, .i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heCap he48 hpbB8 hd32 hheap hlive hcoreE hdecH hg0a huc1272 hg1400_912 ha1]
  v2_split_u hg0a, c.a0, [32, 8, 1232] => [hg0b [h32u hg40]]
  v2_split_uo hg1400_912, c.a0, 1400, [400, 8, 24, 16, 8, 40, 400, 16] => [hg1400a [h1800u [h1808u [h1832u [h1848u [hg1856 [h1896u hg2296]]]]]]]
  iMaterialize h1808u as ⟨%u24e, %hu24e, h1808⟩
  have hu24e_1 : (writeSlice u24e 0 [(readSlice enc48 0 1).headD 0#8]).length = 24 := (writeSlice_length_eq (by simp [hu24e])).trans hu24e
  have hu24e_2 : (writeSlice (writeSlice u24e 0 [(readSlice enc48 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice enc48 1 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hu24e_1, leBytes128_length]; decide)).trans hu24e_1
  iCombine hsretU hpb0 heCap hpbB8 hd32 hlive hdecH hg0b hg40 huc1272 hg1400a hg1856 hg2296 ha1 as hK125
  iCombine hK125 hheap hcoreE h1896u as hK125a
  wp_block; rw [(List.take_append_drop 31 spqrStatesFromPb_ir_125.ops).symm]; iApply (wpOpsG_append _ _)
  iApply (wpOps_frame_opaque); iFrame [hK125a]; iIntros %K125 %hK125
  conv => arg -1; pattern (spqrStatesFromPb_ir_125.ops.take 31); dsimp only [spqrStatesFromPb_ir_125, List.take]
  wp_steps
  v2_loadQ_s he48, c.pbPtr + 0x88#64, enc48, 24; v2_load_s he48, c.pbPtr + 0x88#64, enc48, 0
  v2_load_s he48, c.pbPtr + 0x88#64, enc48, 40; v2_loadQ_s he48, c.pbPtr + 0x88#64, enc48, 1
  v2_store_s h1808, c.a0 + 1808#64, u24e, 0; v2_load_s he48, c.pbPtr + 0x88#64, enc48, 16
  v2_storeQ_s h1808, c.a0 + 1808#64, writeSlice u24e 0 _, 1
  v2_store_s h1808, c.a0 + 1808#64, writeSlice (writeSlice u24e 0 _) 1 _, 16
  rw [hK125]; clear hK125; iIntros [[[hK125 hheap] hcoreE] h1896u]
  have hpkE := v2_pack_protoPolyEnc_copy m (c.a0 + 1800#64) epb capE u24e enc48 (add_ofNat_bound c.hab0 (by decide)) hc63 hu24e h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkE
  iDestruct (hpkE) with [h1800u h1808 h1832u h1848u hcoreE] as henc1800
  v2_forget he48, (c.pbPtr + 0x88#64), h48 => ue8
  conv => arg -1; pattern (spqrStatesFromPb_ir_125.ops.drop 31); dsimp only [spqrStatesFromPb_ir_125, List.drop]
  wp_steps
  obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  simp only [henc_c, optEncPhys, optEncSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
  iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1800#64) (pbToProtoPolyEncoder epb) encRes pa sa) with [#hctx] as #hcallEnc
  wp_call; dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [h1896u henc1800 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hencRes, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hpa1, hencOut, h1800_56, hheap⟩
  iDestruct hK125 as [[[[[[[[[[[[[hsretU hpb0] heCap] hpbB8] hd32] hlive] hdecH] hg0b] hg40] huc1272] hg1400a] hg1856] hg2296] ha1]
  v2_forget64 heCap, (c.pbPtr + 0x80#64) => ue0
  v2_merge_u [hpb0 ue0 ue8 hpbB8], c.pbPtr, [0x80, 8, 48, 8] => hpbLo
  cases encRes with
  | error errP =>
    dsimp only [PolyEncoderFromPbOutOwn]; iDestruct hencOut as [%_hb400 [htag2 [herrB herrRest]]]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_125; wp_br_f
    have herr_un := polyEncOut_err_to_uninit (c.a0 + 1896#64) errP
    dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at herr_un
    iCombine herrB herrRest as herrBR; iCombine htag2 herrBR as herrAll; iMod (herr_un) with [herrAll] as u1896
    iMod (arm7_uc1272_to_drop c.a0 uc up) with [huc1272] as [u1272 [hds u1384]]
    v2_merge_uo [u1384 hg1400a h1800_56 hg1856 u1896 hg2296], c.a0, 1384, [16, 400, 56, 40, 400, 16] => hg1384_928
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        henc_c, huc, hct1Res, encoderFromPbStateDecode, spqrPolyApi, hencRes,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingEk with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
    iMod (up.reclaimHeaps) with [hlive] as hdrop
    dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
    wp_steps; dsimp only [spqrStatesFromPb_ir_126]
    v2_forget64 h32u, (c.a0 + 32#64) => u32; v2_merge_u [hg0b u32 hg40 u1272], c.a0, [32, 8, 1232, 32] => hg0_1304
    by_cases hc : up.capRk = 0
    · simp only [hc, ↓reduceIte]; iDestruct hrkD as _; wp_br_f
      wp_steps; dsimp only [spqrStatesFromPb_ir_127]; wp_jump
      iApply (arm7_err_322 c v uc up dCap dec32 pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32); v2_frame!
    · simp only [hc, ↓reduceIte]; iDestruct hrkD as [hu hblk]
      wp_br_true (ofNat64_bne_zero_true up.rk63 hc)
      iCombine hsretU hpbLo hd32 hmkD hhdrD hesD hctD hdecH hg0_1304 hds hg1384_928 ha1 as hK321
      wp_steps; v2_dealloc hctx, c.deps, up.bufRk, up.capRk, pa1, sa1, hu, hblk, hheap, up.rk_ne
      wp_steps; dsimp only [spqrStatesFromPb_ir_321]; wp_jump
      iDestruct hK321 as [[[[[[[[[[[hsretU hpbLo] hd32] hmkD] hhdrD] hesD] hctD] hdecH] hg0_1304] hds] hg1384_928] ha1]
      iApply (arm7_err_322 c v uc up dCap dec32 pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32); v2_frame!
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as ⟨%core388, %pad4, %heP, htagP, hcoreP, hpadP, hcoreE'⟩
    rcases heP with ⟨_, hcoreL, hpadL⟩; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_125
    wp_br_true (subPState64_ne_true_of_ne (by intro h; have hne := polyEncTag64_ne_two enc; simp [h] at hne))
    v2_forget64 htagP, (c.a0 + 1896#64) => u1896
    v2_merge_uo [hg1400a h1800_56 hg1856 u1896], c.a0, 1400, [400, 56, 40, 8] => hg1400_504
    have hmE := v2_polyEnc_merge_392 (c.a0 + 1904#64) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmE
    iCombine hcoreP hpadP as henc392P; simp only [Nat.reduceAdd]; rw [hmE]
    iApply (arm7_b344_enc c v u uc up epb enc core388 pad4 (core388 ++ pad4) dec32 dCap pa1 sa1 hpb huc hct1Res henc_c hencRes hdecOk hcoreL hpadL rfl h32 (by omega) (by omega) (by omega) (by omega)); v2_frame!

private theorem arm7_b124_enc (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (encCap dCap : BitVec 64) (enc48 dec32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpa_ge : optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk ≤ pa)
    (hsa_ge : optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - (optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - (optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ up.liveHeaps ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit c.a0 1928 ∗
      W0 c.a0 1928 up.bufMk ∗ W0 c.a0 1936 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 1944 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1952 up.bufHdr ∗ W0 c.a0 1960 (BitVec.ofNat 64 uc.hdr.length) ∗
      W0 c.a0 1968 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1976 up.bufEs ∗ W0 c.a0 1984 (BitVec.ofNat 64 uc.es.length) ∗
      W0 c.a0 1992 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 2000 up.bufCt1 ∗ W0 c.a0 2008 (BitVec.ofNat 64 uc.ct1.length) ∗
      W0 c.a0 2016 uc.epoch ∗ U0 c.a0 2024 288 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 124 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk),
        .i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capRk), .i64 dCap, .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heCap he48 hpbB8 hd32 hheap hlive hencH hdecH hg0 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 h2000 h2008 h2016 hg2024 ha1]
  v2_split_u hg0, c.a0, [1272, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 528] => [hg0a [h1272u [h1280u [h1288u [h1296u [h1304u [h1320u [h1336u [h1352u [h1368u [h1384u hg1400]]]]]]]]]]]
  have pair16 (o : Nat) (a b : BitVec 64) :
      (ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes64 a) ∗ ptsTo (c.a0 + BitVec.ofNat 64 (o + 8)) .full (leBytes64 b)) =
      ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0)) := by
    rw [leBytes128_word128_exact _ (by simp), ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h1928 h1936 as hp0; rw [pair16 1928]; iCombine h1944 h1952 as hp1; rw [pair16 1944]
  iCombine h1960 h1968 as hp2; rw [pair16 1960]; iCombine h1976 h1984 as hp3; rw [pair16 1976]
  iCombine h1992 h2000 as hp4; rw [pair16 1992]; iCombine h2008 h2016 as hp5; rw [pair16 2008]
  iCombine hsretU hpb0 he48 hpbB8 hd32 hheap hlive hencH hdecH hg0a hg1400 hg2024 ha1 as hK124
  wp_block; iApply (wpOps_frame_opaque); iFrame [hK124]; iIntros %K124 %hK124
  conv => arg -1; pattern spqrStatesFromPb_ir_124.ops; dsimp only [spqrStatesFromPb_ir_124]
  wp_steps
  rw [hK124]; clear hK124; iIntros hK124
  iDestruct hK124 as [[[[[[[[[[[[hsretU hpb0] he48] hpbB8] hd32] hheap] hlive] hencH] hdecH] hg0a] hg1400] hg2024] ha1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [← pair16 1304, ← pair16 1320, ← pair16 1336, ← pair16 1352, ← pair16 1368, ← pair16 1384]
  iDestruct h1304u as [h1304 h1312]; iDestruct h1320u as [h1320 h1328]; iDestruct h1336u as [h1336 h1344]
  iDestruct h1352u as [h1352 h1360]; iDestruct h1368u as [h1368 h1376]; iDestruct h1384u as [h1384 h1392]
  v2_forget128 hp0, (c.a0 + 1928#64) => u1928; v2_forget128 hp1, (c.a0 + 1944#64) => u1944
  v2_forget128 hp2, (c.a0 + 1960#64) => u1960; v2_forget128 hp3, (c.a0 + 1976#64) => u1976
  v2_forget128 hp4, (c.a0 + 1992#64) => u1992; v2_forget128 hp5, (c.a0 + 2008#64) => u2008
  v2_merge_uo [hg1400 u1928 u1944 u1960 u1976 u1992 u2008 hg2024], c.a0, 1400, [528, 16, 16, 16, 16, 16, 16, 288] => hg1400_912
  v2_term spqrStatesFromPb_ir_124
  cases henc_c : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
    v2_forget64 heCap, (c.pbPtr + 0x80#64) => ue0; v2_forget he48, (c.pbPtr + 0x88#64), h48 => ue8
    v2_merge_u [hpb0 ue0 ue8 hpbB8], c.pbPtr, [0x80, 8, 48, 8] => hpbLo
    v2_forget64 h1272u, (c.a0 + 1272#64) => u1272; v2_forget64 h1280u, (c.a0 + 1280#64) => u1280
    v2_forget64 h1288u, (c.a0 + 1288#64) => u1288; v2_forget64 h1296u, (c.a0 + 1296#64) => u1296
    v2_forget64 h1312, (c.a0 + 1312#64) => u1312; v2_forget64 h1336, (c.a0 + 1336#64) => u1336
    v2_forget64 h1360, (c.a0 + 1360#64) => u1360; v2_forget64 h1384, (c.a0 + 1384#64) => u1384
    v2_forget64 h1392, (c.a0 + 1392#64) => u1392
    v2_merge_u [hg0a u1272 u1280 u1288 u1296], c.a0, [1272, 8, 8, 8, 8] => hg0_1304
    v2_merge_uo [u1384 u1392 hg1400_912], c.a0, 1384, [8, 8, 912] => hg1384_928
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        henc_c, huc, hct1Res, encoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingEk with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
    iApply (arm7_err_320 c v uc up dCap dec32 pa sa ⟨herr_pb, by omega, by omega⟩ h32); dsimp only [Arm7DropStack]; v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc63)
    iApply (arm7_b125_enc c v u uc up epb capE dCap enc48 dec32 pa sa hpb huc hct1Res henc_c hc63 hdecOk h48 h32 hpa_ge hsa_ge hpa_sub hsa_sub)
    dsimp only [Arm7Uc1272]; v2_frame!

private theorem arm7_b123_uc (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (capHdr : Nat) (encCap dCap : BitVec 64) (mid120 enc48 dec32 : List (BitVec 8))
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc : v.uc = some u) (_hc63 : capHdr < 2 ^ 63)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (h120 : mid120.length = 120) (h48 : enc48.length = 48) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToU64 c.pbPtr .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap c.physAvail c.slotsAvail ∗ Ct1SentPBHeap m.Block u capHdr mid120 ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 123 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 capHdr), .i64 dCap, .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hmid120P heCap he48 hpbB8 hd32 hheap hucPBH hencH hdecH ha0 ha1]
  have hmax_u : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ := by
    rcases hmax with h | h; · left; simpa [V1StateAuthMaxOk, hpb, huc] using h
    · exact Or.inr h
  v2_split_u ha0, c.a0, [248, 8, 24, 16, 16, 16, 16, 16, 16, 1520, 128, 288] => [hg0 [h248u [h256u [h280u [h296u [h312u [h328u [h344u [h360u [hg376 [h1896u hg2024]]]]]]]]]]]
  iMaterialize h256u as ⟨%d24, %hd24, h256⟩
  have hd24_1 : (writeSlice d24 0 [(readSlice mid120 0 1).headD 0#8]).length = 24 := (writeSlice_length_eq (by simp [hd24])).trans hd24
  have hd24_2 : (writeSlice (writeSlice d24 0 [(readSlice mid120 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))).length = 24 :=
    (writeSlice_length_eq (by rw [hd24_1, leBytes128_length]; decide)).trans hd24_1
  iCombine hsretU hpb0 heCap he48 hpbB8 hd32 hheap hucPBH hencH hdecH hg0 hg376 h1896u hg2024 ha1 as hK123
  wp_block; rw [(List.take_append_drop 34 spqrStatesFromPb_ir_123.ops).symm]; iApply (wpOpsG_append _ _)
  iApply (wpOps_frame_opaque); iFrame [hK123]; iIntros %K123 %hK123
  conv => arg -1; pattern (spqrStatesFromPb_ir_123.ops.take 34); dsimp only [spqrStatesFromPb_ir_123, List.take]
  wp_steps
  v2_loadPairQ_s hmid120P, c.pbPtr + 8#64, mid120, 56; v2_load_s hmid120P, c.pbPtr + 8#64, mid120, 0
  v2_storePairQ_d h312u, h328u, c.a0 + 312#64, c.a0 + 328#64
  v2_loadPairQ_s hmid120P, c.pbPtr + 8#64, mid120, 88; v2_store_s h256, c.a0 + 256#64, d24, 0
  v2_load_s hmid120P, c.pbPtr + 8#64, mid120, 16
  v2_storePairQ_d h344u, h360u, c.a0 + 344#64, c.a0 + 360#64
  v2_loadPairQ_s hmid120P, c.pbPtr + 8#64, mid120, 24
  v2_storePairQ_d h280u, h296u, c.a0 + 280#64, c.a0 + 296#64
  v2_loadQ_s hmid120P, c.pbPtr + 8#64, mid120, 1
  v2_storeQ_s h256, c.a0 + 256#64, writeSlice d24 0 _, 1
  v2_store_s h256, c.a0 + 256#64, writeSlice (writeSlice d24 0 _) 1 _, 16
  rw [hK123]; clear hK123; iIntros hK123
  iDestruct hK123 as [[[[[[[[[[[[[[hsretU hpb0] heCap] he48] hpbB8] hd32] hheap] hucPBH] hencH] hdecH] hg0] hg376] h1896u] hg2024] ha1]
  dsimp only [ptsToU64]
  v2_forget64 hpb0, c.pbPtr => upb0; v2_forget hmid120P, (c.pbPtr + 8#64), h120 => upb8
  iDestruct (uninit_merge2 c.pbPtr 8 120) with [upb0 upb8] as hpb0_80
  have h256_eq : writeSlice (writeSlice (writeSlice d24 0 [(readSlice mid120 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    rw [headD_readSlice1_eq_trunc8 mid120 (by omega), copy24_b1_q16_u8 d24 mid120 hd24 (by omega)]; rfl
  rw [h256_eq, leBytes128_word128_readSlice16 mid120 24 (by omega), leBytes128_word128_readSlice16 mid120 40 (by omega),
    leBytes128_word128_readSlice16 mid120 56 (by omega), leBytes128_word128_readSlice16 mid120 72 (by omega),
    leBytes128_word128_readSlice16 mid120 88 (by omega), leBytes128_word128_readSlice16 mid120 104 (by omega)]
  have hm_mid120 : (ptsTo (c.a0 + 256#64) .full (readSlice mid120 0 24) ∗ ptsTo (c.a0 + 280#64) .full (readSlice mid120 24 16) ∗
      ptsTo (c.a0 + 296#64) .full (readSlice mid120 40 16) ∗ ptsTo (c.a0 + 312#64) .full (readSlice mid120 56 16) ∗
      ptsTo (c.a0 + 328#64) .full (readSlice mid120 72 16) ∗ ptsTo (c.a0 + 344#64) .full (readSlice mid120 88 16) ∗
      ptsTo (c.a0 + 360#64) .full (readSlice mid120 104 16)) ⊢ ptsTo (c.a0 + 256#64) .full mid120 := by
    apply Entails.of_eq
    have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 120 := by decide) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
          ptsTo (c.a0 + BitVec.ofNat 64 o2) .full (readSlice mid120 (a1 + n1) n2)) =
          ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append mid120 a1 n1 n2 (by omega)]
    rw [mstep 344 360 88 16 16, mstep 328 344 72 16 32, mstep 312 328 56 16 48,
      mstep 296 312 40 16 64, mstep 280 296 24 16 80, mstep 256 280 0 24 96,
      show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h120)]]
  iDestruct (hm_mid120) with [h256 h280u h296u h312u h328u h344u h360u] as h256_all
  have hrUc := repack_unchunkedCt1SentPB m.Block (c.a0 + 248#64) u capHdr mid120 (add_ofNat_bound c.hab0 (by decide))
  dsimp only [ptsToU64] at hrUc; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrUc
  iDestruct (hrUc) with [h248u h256_all hucPBH] as huc248
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = ct1SentFromPbPhysNeed c.deps u + optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc, ct1SentFromPbPhysNeed, optCallAuthPhys]; cases u.auth <;> rfl
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = ct1SentFromPbSlotsNeed c.deps u + optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc, ct1SentFromPbSlotsNeed, optCallAuthSlots]; cases u.auth <;> rfl
  conv => arg -1; pattern (spqrStatesFromPb_ir_123.ops.drop 34); dsimp only [spqrStatesFromPb_ir_123, List.drop]
  wp_steps
  iDestruct (ct1SentFromPbV2_fnSpecAt c.deps hpl hct1 (c.a0 + 1896#64) (c.a0 + 248#64) u c.physAvail c.slotsAvail hmax_u) with [#hctx] as #hcallCt1
  wp_call; dsimp only [ct1SentFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  iSplitL [h1896u huc248 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hbud1, hct1Out, h248_128, hheap⟩
  v2_merge_u [hg0 h248_128 hg376], c.a0, [248, 128, 1520] => hg0_1896
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic msg => dsimp only [Ct1SentResultOwn]; iDestruct hct1Out as %hfalse; exact False.elim hfalse
    | err err =>
      dsimp only [Ct1SentResultOwn]; iDestruct hct1Out as ⟨%tail96, %_hb128, hneg1, herrOwn, hrest96⟩
      iDestruct (StatesFromPbCommon.unpack_spqrErr_3u64 ((c.a0 + 1896#64) + 8#64) err) with [herrOwn] as ⟨%w0, %w1, %w2, hw0, hw1, hw2, hwit⟩
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      wp_steps; v2_term spqrStatesFromPb_ir_123; wp_br_t
      v2_forget64 hneg1, (c.a0 + 1896#64) => u1896; v2_forget64 hw0, (c.a0 + 1904#64) => u1904
      v2_forget64 hw1, (c.a0 + 1912#64) => u1912; v2_forget64 hw2, (c.a0 + 1920#64) => u1920
      v2_forget hrest96, (c.a0 + 1928#64), _hb128.2 => u1928
      v2_merge_u [hg0_1896 u1896 u1904 u1912 u1920 u1928 hg2024], c.a0, [1896, 8, 8, 8, 8, 96, 288] => ha0_all
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      have hpackE : (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err ∗
          ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (w0.truncate 32)) (w0 >>> 8#64) 56 55)) ∗
          ptsTo (c.sretPtr + 16#64) .full (leBytes64 w1) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 w2)) ⊢
          SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
        have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0 w1 w2 err (add_ofNat_bound c.hsret (by decide))
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
        rw [show w0 >>> 8#64 = w0 >>> 8 from rfl, bfi_lsr8_reassemble_v2 w0]; iStart as [hw [a [b d]]]; iApply (hp); iFrame!
      wp_steps; dsimp only [spqrStatesFromPb_ir_234]
      cases henc_c : v.sendingCt1 with
      | none =>
        dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_f
        wp_steps; dsimp only [spqrStatesFromPb_ir_235]; wp_jump
        v2_forget64 heCap, (c.pbPtr + 0x80#64) => ue0; v2_forget he48, (c.pbPtr + 0x88#64), h48 => ue8
        v2_merge_u [hpb0_80 ue0 ue8 hpbB8], c.pbPtr, [0x80, 8, 48, 8] => hpbLo
        iApply (arm7_drop_dec_331 c v dCap _ _ w1 w2 dec32 err (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err) pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32 hpackE); v2_frame!
      | some epb =>
        dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63E, rfl⟩
        have hbr : Arm64.ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 capE) 1#64) = true := by
          have h := addPState_eq_false_of_lt63 hc63E
          simp only [Arm64.ConditionHolds] at h ⊢; revert h
          cases (AtomSep.addPState (BitVec.ofNat 64 capE) 1#64).z <;> decide
        wp_br_true hbr
        have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound hpbBnd (by decide)) hc63E h48
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
        iDestruct (hre) with [heCap he48 hcoreE] as heOwn
        iApply (arm7_err_198 c v epb dCap _ _ w1 w2 dec32 err (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err) pa1 sa1 hpbBnd ⟨herr_pb, by omega, by omega⟩ h32 hpackE); v2_frame!
  | ok uc =>
    dsimp only [Ct1SentResultOwn]
    iDestruct (unpack_ct1SentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hct1Out] as ⟨%up, h0, h8, h16, h24, h32u, h40, h48u, h56, h64, h72, h80, h88, h96, h104, h112, h120, hlive⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    wp_steps; v2_term spqrStatesFromPb_ir_123
    wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    v2_forget64 h0, (c.a0 + 1896#64) => u1896; v2_forget64 h8, (c.a0 + 1904#64) => u1904
    v2_forget64 h16, (c.a0 + 1912#64) => u1912; v2_forget64 h24, (c.a0 + 1920#64) => u1920
    v2_merge_u [hg0_1896 u1896 u1904 u1912 u1920], c.a0, [1896, 8, 8, 8, 8] => hg0_1928
    iApply (arm7_b124_enc c v u uc up encCap dCap enc48 dec32 pa1 sa1 hpb huc hct1_res hdecOk h48 h32 (by omega) (by omega) (by omega) (by omega)); v2_frame!

end Arm7

abbrev Arm7UcPBHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option V1State.Unchunked.Ct1Sent)
    (w0 : BitVec 64) (mid120 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some u => ∃ₛ capHdr : Nat, ⌜w0 = BitVec.ofNat 64 capHdr ∧ capHdr < 2 ^ 63⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120

theorem unpack_arm7_uc_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64) (opt : Option V1State.Unchunked.Ct1Sent) :
    OptUnchunkedCt1SentPBOwn m.Block pbPtr .full opt ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜w0 ≠ nicheMinus2Word ∧ 11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat ∧ mid120.length = 120⌝ ∗
        ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m opt w0 mid120 := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    iStart as ⟨%tail, %hp, hnic, htlP⟩; rcases hp with ⟨_hb, htl⟩
    iExists vecNoneNicheWord; iExists tail
    iSplitL []; · iPureIntro; exact ⟨by decide, by decide, htl⟩
    · iFrame!
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    iStart as huc
    iDestruct (unpack_unchunkedCt1SentPB m.Block pbPtr u) with [huc] as ⟨%capHdr, %mid120, %hp, h0, hmid, hH⟩
    rcases hp with ⟨_, hc63, h120⟩
    iExists (BitVec.ofNat 64 capHdr); iExists mid120
    have hne2 : BitVec.ofNat 64 capHdr ≠ nicheMinus2Word := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, nicheMinus2Word] at this; omega
    have hge11 : 11 ≤ (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat := by
      have hbit : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
        rw [BitVec.getLsbD_xor, show (BitVec.ofNat 64 capHdr).getLsbD 63 = false by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capHdr < 2 ^ 64)]
          exact Nat.testBit_lt_two_pow hc63]; rfl
      by_contra hlt
      have hbf := Nat.testBit_lt_two_pow (show (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat < 2 ^ 63 by omega)
      have hgt : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat.testBit 63 = true := by simpa [BitVec.getLsbD] using hbit
      rw [hbf] at hgt; exact Bool.false_ne_true hgt
    iSplitL []; · iPureIntro; exact ⟨hne2, hge11, h120⟩
    · iFrame!; iExists capHdr; iSplitL []; · iPureIntro; exact ⟨rfl, hc63⟩
      iExact hH

/-- Top-level V2 theorem for Arm 7 (`Ct1Sampled`, entry block `B44`, untagged). -/
theorem wp_arm7_ct1Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (v : V1State.Chunked.Ct1Sampled) (w0 : BitVec 64) (mid120 : List (BitVec 8))
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpbBnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Sampled v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (h120 : mid120.length = 120) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
      OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 44 [.i64 pbPtr, .i64 w0, .i64 sretPtr] := by
  let c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hmid120P hucH hencPB hdecPB hheap ha0 ha1]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x80#64) v.sendingCt1) with [hencPB] as ⟨%encCap, %enc48, %h48, heCap, he48, hencH⟩
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0xb8#64) v.receivingEk) with [hdecPB] as ⟨%dCap, %dec32, %h32, hdCap, hd32, hdecH⟩
  dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have h122 : (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) →
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
        ptsTo (pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (pbPtr + 0x88#64) .full enc48 ∗
        ptsToUninit (pbPtr + 0xb8#64) 8 ∗ ptsTo (pbPtr + 0xc0#64) .full dec32 ∗
        m.Heap physAvail slotsAvail ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
        OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      c.wp 122 [.i64 w0, .i64 pbPtr, .i64 dCap, .i64 sretPtr] := by
    intro hdecOk
    iStart as [#hctx hsretU hpb0 hmid120P hucH heCap he48 hpbB8 hd32 hheap hencH hdecH ha0 ha1]
    wp_steps; dsimp only [spqrStatesFromPb_ir_122]
    cases huc : v.uc with
    | none =>
      dsimp only [Arm7UcPBHeap, huc]; iDestruct hucH as %hw0; subst hw0; wp_br_t
      wp_steps; dsimp only [spqrStatesFromPb_ir_196]; wp_jump
      dsimp only [ptsToU64]; v2_forget64 hpb0, pbPtr => upb0; v2_forget hmid120P, (pbPtr + 8#64), h120 => upb8
      iDestruct (uninit_merge2 pbPtr 8 120) with [upb0 upb8] as hpb0_80
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      iApply (arm7_err_197 c v encCap dCap 0#64 enc48 dec32 .stateDecode physAvail slotsAvail hpbBnd ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
        (fun x26 x24 => pack_err_3u64_sd_p sretPtr _ x26 x24 hsret (by simpa using bfi_zero_trunc8_v2 (allocaBase 0 + 856#64)))); v2_frame!
    | some u =>
      dsimp only [Arm7UcPBHeap]; iDestruct hucH as ⟨%capHdr, %hp, hucPBH⟩; rcases hp with ⟨hw0, hc63⟩; subst hw0
      wp_br_false (addPState_eq_false_of_lt63 hc63)
      iApply (arm7_b123_uc c hpl hct1 v u capHdr encCap dCap mid120 enc48 dec32 hpbBnd hpb hmax hpa_ge hsa_ge huc hc63 hdecOk h120 h48.2 h32.2); v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_44]
  v2_forget64 hdCap, (pbPtr + 0xb8#64) => hpbB8
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    rw [hdNone] at h122
    iApply (h122 (by simp [hdec_c])); dsimp only [ptsToU64]; iFrame!; rw [hdec_c]; dsimp only [OptDecHeap]; iPureIntro; exact rfl
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, hpts_sl, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_ops spqrStatesFromPb_ir_45; v2_load_s hd32, pbPtr + 0xc0#64, dec32, 16
    have hpts_eq : word32OfBytesLE (readSlice dec32 16 4) 0 = d.ptsNeeded := by
      rw [hpts_sl]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _
    rw [hpts_eq]; v2_term spqrStatesFromPb_ir_45
    by_cases hpts240 : d.ptsNeeded = 0x240#32
    · rw [hpts240]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
      iApply (h122 (by simp [hdec_c, hpts240])); dsimp only [ptsToU64]; rw [hdec_c]; iFrame!
    · wp_br_false (subPState32_eq_false hpts240)
      have hptsNe : d.ptsNeeded.toNat ≠ 576 := fun h => hpts240 (BitVec.eq_of_toNat_eq (by simpa using h))
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, ENCAPSULATION_KEY_SIZE, hptsNe, Bind.bind, Except.bind, Functor.map, Except.map]
      wp_steps; dsimp only [spqrStatesFromPb_ir_46]
      cases huc : v.uc with
      | none =>
        dsimp only [Arm7UcPBHeap]; iDestruct hucH as %hw0; subst hw0; wp_br_t
        wp_steps; dsimp only [spqrStatesFromPb_ir_48]; wp_jump
        v2_forget64 hpb0, pbPtr => upb0; v2_forget hmid120P, (pbPtr + 8#64), h120 => upb8
        iDestruct (uninit_merge2 pbPtr 8 120) with [upb0 upb8] as hpb0_80
        iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
        iApply (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode physAvail slotsAvail hpbBnd ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p sretPtr _ x26 x24 hsret (by simpa using bfi_two_trunc8_v2 (allocaBase 0 + 856#64)))); rw [hdec_c]; v2_frame!
      | some u =>
        dsimp only [Arm7UcPBHeap]; iDestruct hucH as ⟨%capHdr, %hp, hucPBH⟩; rcases hp with ⟨hw0, hc63⟩; subst hw0
        wp_br_false (addPState_eq_false_of_lt63 hc63)
        have hreUc := repack_unchunkedCt1SentPB m.Block pbPtr u capHdr mid120 (by omega)
        rw [unchunkedCt1SentPB_eq_ct1SentEkRecvPB] at hreUc
        iDestruct (hreUc) with [hpb0 hmid120P hucPBH] as hucDrop
        iCombine hsretU heCap he48 hpbB8 hd32 hencH hnest ha0 ha1 as hK47
        wp_steps
        v2_drop_glue hctx, (dropPbCt1EkV2_fnSpecAt deps pbPtr { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } physAvail slotsAvail), hucDrop, hheap, (by omega)
        iIntros ⟨%pa1, %hpa1, hucDrop, hheap⟩
        wp_steps; dsimp only [spqrStatesFromPb_ir_47]; wp_jump
        wp_steps; dsimp only [spqrStatesFromPb_ir_48]; wp_jump
        iDestruct hK47 as [[[[[[[[hsretU heCap] he48] hpbB8] hd32] hencH] hnest] ha0] ha1]
        iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
        iApply (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode pa1 slotsAvail hpbBnd ⟨herr_pb, by dsimp only [c]; omega, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p sretPtr _ x26 x24 hsret (by simpa using bfi_two_trunc8_v2 (allocaBase 0 + 856#64)))); rw [hdec_c]; v2_frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6
