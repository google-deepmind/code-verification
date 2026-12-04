/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 3 Part B: `Ok` Staging & `PolyEncoder` Error Cleanup (`StatesFromPbArm3b`)

Proves `0x1330..0x1430 -> 0x26d0` (`Ok` staging and `SretWritten` packer) and `0x03e4..0x0400`
(`PolyEncoder::from_pb` error cleanup) for jump-table Arm `3` (`ct1Received`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolyEncoder V1State States
  pbToProtoPolyEncoder spqrPolyApi spqrAuthApi encoderFromPbStateDecode)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn ChunkedCt1ReceivedOwn
  StatesOwn StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok add_ofNat_bound pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 cbz_zero_of_lt cbz_ne_zero jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step
  csStatesFrame_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 PolyEncCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append x28_bytes7_eq ws_split_at15 SretWritten
  SretBelow378 SretBelow230 OkStageOwn OkStageGaps exec_ok_26d0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190 pack_tail_200 pack_polyEncoder_at_008)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in
  materialize_u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a (arm3_1330Atom codeAtomLoaded_arm3_1330
  with_cur_rb merge_pts_off ws_split_at7 slice_take15 slice_take23_off leBytes32_word32_readSlice4
  leBytes16_word16_readSlice2 byte_readSlice1 readSlice_zero_all UcParts arm3_err_12f4
  arm3_err_12e8)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by
  bv_omega

private theorem zext32_lsb8 (b : BitVec 8) :
    (BitVec.zeroExtend 32 b).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi8
  have hi32 : i < 32 := by omega
  simp [BitVec.zeroExtend, hi8, hi32]

private theorem x28_pack_lo32 (a : BitVec 32) (b : BitVec 16) (c : BitVec 8) :
    (BitVec.zeroExtend 64 a |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c <<< 16))) <<< 32).truncate 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp [BitVec.zeroExtend, BitVec.truncate, hi32]

private theorem x28_pack_mid16 (a : BitVec 32) (b : BitVec 16) (c : BitVec 8) :
    ((BitVec.zeroExtend 64 a |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c <<< 16))) <<< 32) >>> 32).truncate 16 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi16
  have hi32 : i < 32 := by omega
  have hadd64 : 32 + i < 64 := by omega
  simp [BitVec.zeroExtend, BitVec.truncate, hi16, hi32, hadd64]

private theorem x28_pack_hi8 (a : BitVec 32) (b : BitVec 16) (c : BitVec 8) :
    ((BitVec.zeroExtend 64 a |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c <<< 16))) <<< 32) >>> 48).truncate 8 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi8
  have hi16 : ¬(16 + i < 16) := by omega
  have hi24 : 16 + i < 32 := by omega
  have hn32 : ¬(48 + i < 32) := by omega
  have hge32 : 32 ≤ 48 + i := by omega
  have hadd64 : 48 + i < 64 := by omega
  have hsub : 48 + i - 32 = 16 + i := by omega
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_of_ge a (48 + i) hge32,
    hi8, hi16, hi24, hn32, hadd64, hsub]

private theorem readSlice_s360_20 {a b c d : List (BitVec 8)}
    (ha : a.length = 23) (hb : b.length = 9) (hc : c.length = 15) :
    readSlice ((a ++ b) ++ (c ++ d)) 0x20 15 = c := by
  have hab : (a ++ b).length = 0x20 := by simp [ha, hb]
  unfold readSlice
  rw [List.drop_append_of_le_length (Nat.le_of_eq hab.symm),
    List.drop_eq_nil_of_le (Nat.le_of_eq hab), List.nil_append,
    List.take_append_of_le_length (Nat.le_of_eq hc.symm),
    List.take_of_length_le (Nat.le_of_eq hc)]

/-! ## 1. `Ok` Packer & `0x1330..0x1430 -> 0x26d0` Staging -/

private theorem arm3_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (epb : PolynomialEncoder)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ct1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hek : v.sendingEk = some epb)
    (henc_res : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx20 : rb.x20 = 5#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 up.capRk) (hwf0 : wf0 = up.bufRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 up.capMk) (hx10 : rb.x10 = up.bufMk)
    (hwc0 : wc0 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx22 : rb.x22 = up.bufDk)
    (hx2 : rb.x2 = BitVec.ofNat 64 uc.dk.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1) (hx14 : rb.x14 = up.bufCt1)
    (hwd8 : wd8 = BitVec.ofNat 64 uc.ct1.length) (hx17 : rb.x17 = uc.epoch) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct1Received { uc := uc, sending_ek := enc }) := by
    simp [States.from_pb, hpb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb, huc, huc_res,
      encoderFromPbStateDecode, hek, spqrPolyApi, henc_res, Except.mapError,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4
    hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_byteVec_hdr m (sretPtr + 0x198#64) uc.auth.rootKey up.capRk up.bufRk
    (add_ofNat_bound hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
  have hmk := pack_byteVec_hdr m (sretPtr + 0x1b0#64) uc.auth.macKey up.capMk up.bufMk
    (add_ofNat_bound hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
  have hdk := pack_byteVec_hdr m (sretPtr + 0x1c8#64) uc.dk up.capDk up.bufDk
    (add_ofNat_bound hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
  have hct1 := pack_byteVec_hdr m (sretPtr + 0x1e0#64) uc.ct1 up.capCt1 up.bufCt1
    (add_ofNat_bound hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hct1
  have htail := pack_tail_200 sretPtr rb.simd.v4 wa8 b94 s100 s250 s770
    hs100 (by omega) hs770
  dsimp only [SretWritten, SretBelow378, SretBelow230, UcParts.liveHeaps,
    StatesResultOwn, StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [henc]; sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hdk]; sep_rw [hct1]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 416⌝ ∗ ptsToU64 sretPtr .full 5#64 ∗
    (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
      ((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full uc.auth.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full uc.auth.macKey) ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1c8#64) .full uc.dk ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1e0#64) .full uc.ct1 ∗
        ptsToU64 (sretPtr + 0x1f8#64) .full uc.epoch)) ∗
    ptsTo (sretPtr + 0x200#64) .full tail by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htail416
  refine pure_sepConj_intro_left ⟨hsret, htail416⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_
  refine sepConj_mono_right _ ?_
  refine pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound hsret (by decide)) Entails.rfl)

private theorem arm3_encBs_eq (rb : MachineRegs) (bbc s250 s360 encBs : List (BitVec 8))
    (henc : encBs.length = 392)
    (hx9  : leBytes64 rb.x9  = readSlice encBs 0x00 8)
    (hx12 : leBytes64 rb.x12 = readSlice encBs 0x08 8)
    (hx30 : leBytes64 rb.x30 = readSlice encBs 0x10 8)
    (hx16 : leBytes64 rb.x16 = readSlice encBs 0x18 8)
    (hx7  : leBytes64 rb.x7  = readSlice encBs 0x20 8)
    (hx13 : leBytes64 rb.x13 = readSlice encBs 0x28 8)
    (hx15 : leBytes64 rb.x15 = readSlice encBs 0x30 8)
    (hx1  : leBytes64 rb.x1  = readSlice encBs 0x38 8)
    (hx0  : leBytes64 rb.x0  = readSlice encBs 0x40 8)
    (hx3  : leBytes64 rb.x3  = readSlice encBs 0x48 8)
    (hx6  : [rb.x6.truncate 8] = readSlice encBs 0x50 1)
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice encBs 0x51 7)
    (hv3  : leBytes128 rb.simd.v3 = readSlice encBs 0x58 16)
    (hx21 : [rb.x21.truncate 8] = readSlice encBs 0x68 1)
    (hs360_20 : readSlice s360 0x20 15 = readSlice encBs 0x69 15)
    (hx4  : leBytes64 rb.x4  = readSlice encBs 0x78 8)
    (hbbc : [bbc.getD 0 0#8] = readSlice encBs 0x80 1)
    (hs360_0 : s360.take 23 = readSlice encBs 0x81 23)
    (hs250_20 : s250.drop 0x20 = readSlice encBs 0x98 0xe8)
    (hx5  : leBytes64 rb.x5  = readSlice encBs 0x180 8) :
    sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = encBs := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21,
    hs360_20, hx4, hbbc, hs360_0, hs250_20, hx5]
  simp only [← List.append_assoc]
  rw [readSlice_adj_append encBs 0x00 8 8 (by omega),
    readSlice_adj_append encBs 0x00 16 8 (by omega),
    readSlice_adj_append encBs 0x00 24 8 (by omega),
    readSlice_adj_append encBs 0x00 32 8 (by omega),
    readSlice_adj_append encBs 0x00 40 8 (by omega),
    readSlice_adj_append encBs 0x00 48 8 (by omega),
    readSlice_adj_append encBs 0x00 56 8 (by omega),
    readSlice_adj_append encBs 0x00 64 8 (by omega),
    readSlice_adj_append encBs 0x00 72 8 (by omega),
    readSlice_adj_append encBs 0x00 80 1 (by omega),
    readSlice_adj_append encBs 0x00 81 7 (by omega),
    readSlice_adj_append encBs 0x00 88 16 (by omega),
    readSlice_adj_append encBs 0x00 104 1 (by omega),
    readSlice_adj_append encBs 0x00 105 15 (by omega),
    readSlice_adj_append encBs 0x00 120 8 (by omega),
    readSlice_adj_append encBs 0x00 128 1 (by omega),
    readSlice_adj_append encBs 0x00 129 23 (by omega),
    readSlice_adj_append encBs 0x00 152 232 (by omega),
    readSlice_adj_append encBs 0x00 384 8 (by omega),
    readSlice_zero_all encBs 392 henc]

theorem arm3_ok_1330 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8))
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (epb : PolynomialEncoder)
    (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ct1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hek : v.sendingEk = some epb)
    (henc_res : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx18 : rb.x18 = polyEncTag64 enc) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk) (hx21 : rb.x21 = BitVec.ofNat 64 up.capRk)
    (hx22 : rb.x22 = up.bufDk) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hx28 : rb.x28 = BitVec.ofNat 64 uc.ct1.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1330#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full uc.epoch ∗
        ptsToUninit (sp0 + 0x80#64) 0x20 ∗
        ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
        ptsToUninit (sp0 + 0xa8#64) 0x18 ∗
        ptsToU64 (sp0 + 0xc0#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
        ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToU64 (sp0 + 0xd0#64) .full up.bufMk ∗
        ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗ ptsToU64 (sp0 + 0xf0#64) .full up.bufRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x678 ∗ ptsToUninit (sp0 + 0x770#64) 8 ∗
        ptsTo (sp0 + 0x778#64) .full (core388 ++ pad4) ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  set encBs := core388 ++ pad4
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hencBs : encBs.length = 392 := by simp [encBs, hcore, hpad4]
  have h778_bnd : (sp0 + 0x778#64).toNat + 392 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsa8 : ptsToUninit (sp0 + 0xa8#64) 0x18 =
      (ptsToUninit (sp0 + 0xa8#64) 8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4) := by
    rw [ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (sp0 + 0xa8#64) + 8#64) (m := 0x0c) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hsd8 : ptsToUninit (sp0 + 0xd8#64) 0x10 =
      (ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 8) := by
    rw [ptsToUninit_add (addr := sp0 + 0xd8#64) (m := 8) (n := 8) (by decide), BitVec.add_assoc]; rfl
  have hsf8 : ptsToUninit (sp0 + 0xf8#64) 0x678 =
      (ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
        ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗
        ptsToUninit (sp0 + 0x270#64) 0xe8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
        ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
        ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗
        ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
    rw [ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x670) (by decide),
      ptsToUninit_add (addr := (sp0 + 0xf8#64) + 8#64) (m := 0x148) (n := 0x528) (by decide),
      ptsToUninit_add (addr := ((sp0 + 0xf8#64) + 8#64) + 0x148#64) (m := 8) (n := 0x520) (by decide),
      ptsToUninit_add (addr := (((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) (m := 0x20) (n := 0x500) (by decide),
      ptsToUninit_add (addr := ((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) (m := 0xe8) (n := 0x418) (by decide),
      ptsToUninit_add (addr := (((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) + 0xe8#64) (m := 8) (n := 0x410) (by decide),
      ptsToUninit_add (addr := ((((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) + 0xe8#64) + 8#64) (m := 23) (n := 0x3f9) (by decide),
      ptsToUninit_add (addr := (((((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) + 0xe8#64) + 8#64) + 23#64) (m := 9) (n := 0x3f0) (by decide),
      ptsToUninit_add (addr := ((((((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) + 0xe8#64) + 8#64) + 23#64) + 9#64) (m := 15) (n := 0x3e1) (by decide),
      ptsToUninit_add (addr := (((((((((sp0 + 0xf8#64) + 8#64) + 0x148#64) + 8#64) + 0x20#64) + 0xe8#64) + 8#64) + 23#64) + 9#64) + 15#64) (m := 1) (n := 0x3e0) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsa8, hsd8, hsf8]
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  set u360a := u360.take 16; set u360b := u360.drop 16
  have hu360a : u360a.length = 16 := by simp [u360a, List.length_take, hu360]
  have hu360b : u360b.length = 7 := by simp [u360b, List.length_drop, hu360]
  have hu360_eq : u360 = u360a ++ u360b := (List.take_append_drop 16 u360).symm
  conv in ptsTo (sp0 + 0x360#64) _ _ => rw [hu360_eq]
  refine materialize_bytes_in (sp0 + 0x380#64) 15 (by sep_frame; exact Entails.rfl) fun u380 hu380 => ?_
  set u380a := u380.take 8; set u380b := u380.drop 8
  have hu380a : u380a.length = 8 := by simp [u380a, List.length_take, hu380]
  have hu380b : u380b.length = 7 := by simp [u380b, List.length_drop, hu380]
  have hu380_eq : u380 = u380a ++ u380b := (List.take_append_drop 8 u380).symm
  conv in ptsTo (sp0 + 0x380#64) _ _ => rw [hu380_eq]
  have hrb : rb =
      { rb with
        sp := sp0, x18 := polyEncTag64 enc, x19 := sretPtr,
        x20 := BitVec.ofNat 64 up.capMk, x21 := BitVec.ofNat 64 up.capRk, x22 := up.bufDk,
        x23 := sp0 + 0x360#64, x24 := BitVec.ofNat 64 uc.auth.rootKey.length,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1,
        x28 := BitVec.ofNat 64 uc.ct1.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx18 hx19 hx20 hx21 hx22 hx24 hx26 hx27 hx28; rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded arm3_1330Atom (shiftStatesAt pl 0x1330#64) :=
    hcode.trans codeAtomLoaded_arm3_1330
  have hven_27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode hpl
  rw [← shiftStatesAt_addr pl (id := arm3_1330Atom.id) 0x1330#64 0x0000#64 0x1330#64]
  dsimp only [sp0]
  sym_steps to 0x13a0
  rw [shiftStatesAt_addr pl (id := arm3_1330Atom.id) 0x1330#64 0x13a0#64 0x26d0#64]
  refine with_cur_rb fun rbCur hrbCur => ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x78#64) uc.epoch) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xa0#64) (BitVec.ofNat 64 uc.dk.length))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) up.bufMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) up.bufCt1) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (show ptsTo (sp0 + 0x778#64) .full encBs ⊢ |==> ptsToUninit (sp0 + 0x778#64) 392 by
      rw [← hencBs]; exact ptsTo_uninit_of_full _ _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x80 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := sp0) (m := 0x94) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x10) (by decide),
    show (sp0 + 0x94#64) + 4#64 = sp0 + 0x98#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_merge_uninit_in (sp0 + 0xc8#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  conv in ptsToUninit (sp0 + 0xc8#64) (8 + 8) => change ptsToUninit (sp0 + 0xc8#64) 0x10
  refine reaches_merge_uninit_in (sp0 + 0xe0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  conv in ptsToUninit (sp0 + 0xe0#64) (8 + 8) => change ptsToUninit (sp0 + 0xe0#64) 0x10
  refine reaches_merge_uninit_in (sp0 + 0x770#64) 8 392 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x770#64) 400 0x10 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := sp0 + 0x770#64) (m := 0x28) (n := 0x178) (by decide),
    show (sp0 + 0x770#64) + 0x28#64 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
  refine materialize_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
  refine materialize_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 => ?_
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  refine materialize_bytes_in (sp0 + 0x770#64) 0x28 (by sep_frame; exact Entails.rfl) fun s770 hs770 => ?_
  have hm_s250 :
      (ptsTo (sp0 + 0x250#64) .full u250 ∗
        ptsTo (sp0 + 0x270#64) .full (leBytes128 (word128OfBytesLE (readSlice encBs 0x98 16) 0)) ∗
        ptsTo (sp0 + 0x280#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0xa8 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0xb8 16) 0)) ∗
        ptsTo (sp0 + 0x2a0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0xc8 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0xd8 16) 0)) ∗
        ptsTo (sp0 + 0x2c0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0xe8 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0xf8 16) 0)) ∗
        ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice encBs 0x108 16) 0)) ∗
        ptsTo (sp0 + 0x2f0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0x118 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0x128 16) 0)) ∗
        ptsTo (sp0 + 0x310#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0x138 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0x148 16) 0)) ∗
        ptsTo (sp0 + 0x330#64) .full
          (leBytes128 (word128OfBytesLE (readSlice encBs 0x158 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice encBs 0x168 16) 0)) ∗
        ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice encBs 0x178 8) 0)) ⊢
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice encBs 0x98 0xe8) := by
    rw [show ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice encBs 0x178 8) 0) =
        ptsTo (sp0 + 0x350#64) .full (readSlice encBs 0x178 8) by
      unfold ptsToU64; rw [leBytes64_word64_readSlice8 encBs 0x178 (by omega)],
      leBytes128_word128_readSlice16 encBs 0x98 (by omega),
      leBytes128_word128_readSlice16 encBs 0xa8 (by omega),
      leBytes128_word128_readSlice16 encBs 0xb8 (by omega),
      leBytes128_word128_readSlice16 encBs 0xc8 (by omega),
      leBytes128_word128_readSlice16 encBs 0xd8 (by omega),
      leBytes128_word128_readSlice16 encBs 0xe8 (by omega),
      leBytes128_word128_readSlice16 encBs 0xf8 (by omega),
      leBytes128_word128_readSlice16 encBs 0x108 (by omega),
      leBytes128_word128_readSlice16 encBs 0x118 (by omega),
      leBytes128_word128_readSlice16 encBs 0x128 (by omega),
      leBytes128_word128_readSlice16 encBs 0x138 (by omega),
      leBytes128_word128_readSlice16 encBs 0x148 (by omega),
      leBytes128_word128_readSlice16 encBs 0x158 (by omega),
      leBytes128_word128_readSlice16 encBs 0x168 (by omega)]
    rw [readSlice_adj_append encBs 0xa8 16 16 (by omega),
      readSlice_adj_append encBs 0xc8 16 16 (by omega),
      readSlice_adj_append encBs 0xe8 16 16 (by omega),
      readSlice_adj_append encBs 0x118 16 16 (by omega),
      readSlice_adj_append encBs 0x138 16 16 (by omega),
      readSlice_adj_append encBs 0x158 16 16 (by omega)]
    have m8 := merge_pts_off (base := sp0) (o1 := 0x330) (o2 := 0x350) (n1 := 32) (n2 := 8)
      (readSlice encBs 0x158 32) (readSlice encBs 0x178 8)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0x158 32 8 (by omega)] at m8
    have m7 := merge_pts_off (base := sp0) (o1 := 0x310) (o2 := 0x330) (n1 := 32) (n2 := 40)
      (readSlice encBs 0x138 32) (readSlice encBs 0x158 40)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0x138 32 40 (by omega)] at m7
    have m6 := merge_pts_off (base := sp0) (o1 := 0x2f0) (o2 := 0x310) (n1 := 32) (n2 := 72)
      (readSlice encBs 0x118 32) (readSlice encBs 0x138 72)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0x118 32 72 (by omega)] at m6
    have m5 := merge_pts_off (base := sp0) (o1 := 0x2e0) (o2 := 0x2f0) (n1 := 16) (n2 := 104)
      (readSlice encBs 0x108 16) (readSlice encBs 0x118 104)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0x108 16 104 (by omega)] at m5
    have m4 := merge_pts_off (base := sp0) (o1 := 0x2c0) (o2 := 0x2e0) (n1 := 32) (n2 := 120)
      (readSlice encBs 0xe8 32) (readSlice encBs 0x108 120)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0xe8 32 120 (by omega)] at m4
    have m3 := merge_pts_off (base := sp0) (o1 := 0x2a0) (o2 := 0x2c0) (n1 := 32) (n2 := 152)
      (readSlice encBs 0xc8 32) (readSlice encBs 0xe8 152)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0xc8 32 152 (by omega)] at m3
    have m2 := merge_pts_off (base := sp0) (o1 := 0x280) (o2 := 0x2a0) (n1 := 32) (n2 := 184)
      (readSlice encBs 0xa8 32) (readSlice encBs 0xc8 184)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0xa8 32 184 (by omega)] at m2
    have m1 := merge_pts_off (base := sp0) (o1 := 0x270) (o2 := 0x280) (n1 := 16) (n2 := 216)
      (readSlice encBs 0x98 16) (readSlice encBs 0xa8 216)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append encBs 0x98 16 216 (by omega)] at m1
    have m0 := merge_pts_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 32) (n2 := 232)
      u250 (readSlice encBs 0x98 232) hu250 (readSlice_length (by omega))
    change (ptsTo (sp0 + BitVec.ofNat 64 0x250) .full u250 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x270) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x280) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2a0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2c0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2e0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2f0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x310) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x330) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x350) .full _) ⊢ _
    rw [m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact Entails.rfl
  set s360 := (readSlice encBs 0x81 23 ++ u377) ++ (readSlice encBs 0x69 15 ++ u38f)
  have hm_s360 :
      (ptsTo (sp0 + 0x360#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice encBs 0x81 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice encBs 0x90 8) 0)) 0 1) ++
            writeSlice u360b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice encBs 0x90 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x377#64) .full u377 ∗
        ptsTo (sp0 + 0x380#64) .full
          (writeSlice (leBytes64 (word64OfBytesLE (readSlice encBs 0x69 8) 0)) 7
            (readSlice (leBytes64 (word64OfBytesLE (readSlice encBs 0x70 8) 0)) 0 1) ++
            writeSlice u380b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice encBs 0x70 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x38f#64) .full u38f) ⊢
      ptsTo (sp0 + 0x360#64) .full s360 := by
    rw [leBytes128_word128_readSlice16 encBs 0x81 (by omega),
      leBytes64_word64_readSlice8 encBs 0x90 (by omega),
      leBytes64_word64_readSlice8 encBs 0x69 (by omega),
      leBytes64_word64_readSlice8 encBs 0x70 (by omega),
      ws_split_at15 (readSlice encBs 0x81 16) u360b (readSlice encBs 0x90 8)
        (readSlice_length (by omega)) hu360b (readSlice_length (by omega)),
      slice_take23_off encBs 0x81 (by omega),
      ws_split_at7 (readSlice encBs 0x69 8) u380b (readSlice encBs 0x70 8)
        (readSlice_length (by omega)) hu380b (readSlice_length (by omega)),
      slice_take15 encBs 0x69 (by omega)]
    have mA := merge_pts_off (base := sp0) (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 9)
      (readSlice encBs 0x81 23) u377 (readSlice_length (by omega)) hu377
    have mB := merge_pts_off (base := sp0) (o1 := 0x380) (o2 := 0x38f) (n1 := 15) (n2 := 1)
      (readSlice encBs 0x69 15) u38f (readSlice_length (by omega)) hu38f
    have mC := merge_pts_off (base := sp0) (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 16)
      (readSlice encBs 0x81 23 ++ u377) (readSlice encBs 0x69 15 ++ u38f)
      (by simp [readSlice_length (bs := encBs) (off := 0x81) (len := 23) (by omega), hu377])
      (by simp [readSlice_length (bs := encBs) (off := 0x69) (len := 15) (by omega), hu38f])
    change (ptsTo (sp0 + BitVec.ofNat 64 0x360) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x377) .full u377 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x380) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x38f) .full u38f) ⊢ _
    rw [← sepConj_assoc, mA, mB, mC]; exact Entails.rfl
  set s250 := u250 ++ readSlice encBs 0x98 0xe8
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice encBs 0x80 1).getD 0 0#8))
  have hs250 : s250.length = 0x108 := by
    simp [s250, hu250, readSlice_length (bs := encBs) (off := 0x98) (len := 0xe8) (by omega)]
  have hs360 : s360.length = 0x30 := by
    simp [s360, hu377, hu38f,
      readSlice_length (bs := encBs) (off := 0x81) (len := 23) (by omega),
      readSlice_length (bs := encBs) (off := 0x69) (len := 15) (by omega)]
  have hbbc : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_drop : s250.drop 0x20 = readSlice encBs 0x98 0xe8 := by
    dsimp only [s250]; rw [List.drop_append_of_le_length (Nat.le_of_eq hu250.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq hu250), List.nil_append]
  have hs360_0 : s360.take 23 = readSlice encBs 0x81 23 := by
    have h23 : (readSlice encBs 0x81 23).length = 23 := readSlice_length (by omega)
    dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq h23.symm),
      List.take_of_length_le (Nat.le_of_eq h23)]
  have hs360_20 : readSlice s360 0x20 15 = readSlice encBs 0x69 15 :=
    readSlice_s360_20 (readSlice_length (by omega)) hu377 (readSlice_length (by omega))
  have hbbc_0 : [bbc.getD 0 0#8] = readSlice encBs 0x80 1 := by
    change [(BitVec.zeroExtend 32 ((readSlice encBs 0x80 1).getD 0 0#8)).extractLsb' 0 8] = _
    rw [zext32_lsb8]; exact byte_readSlice1 encBs 0x80 (by omega)
  have htag : rbCur.x18.truncate 32 = polyEncTag32 enc := by
    subst hrbCur; dsimp only; cases hs : enc.s <;> simp [polyEncTag64, polyEncTag32, hs]
  have hx28_7 : (leBytes64 rbCur.x28).take 7 = readSlice encBs 0x51 7 := by
    rw [← x28_bytes7_eq rbCur.x28]
    have hx28_eq : rbCur.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (readSlice encBs 0x51 4) 0) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE (readSlice encBs 0x55 2) 0) |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice encBs 0x57 1).getD 0 0#8) <<< 16))) <<< 32 := by
      subst hrbCur; rfl
    rw [hx28_eq, x28_pack_lo32, x28_pack_mid16, x28_pack_hi8,
      leBytes32_word32_readSlice4 encBs 0x51 (by omega),
      leBytes16_word16_readSlice2 encBs 0x55 (by omega), byte_readSlice1 encBs 0x57 (by omega),
      readSlice_adj_append encBs 0x51 4 2 (by omega), readSlice_adj_append encBs 0x51 6 1 (by omega)]
  have hbytes : sretBytes010_190 rbCur bbc s250 s360 ++ leBytes64 rbCur.x5 = core388 ++ pad4 := by
    refine arm3_encBs_eq rbCur bbc s250 s360 encBs hencBs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx28_7 ?_ ?_
      hs360_20 ?_ hbbc_0 hs360_0 hs250_drop ?_
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x00 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x08 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x10 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x18 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x20 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x28 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x30 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x38 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x40 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x48 (by omega)
    · subst hrbCur; dsimp only; rw [zext64_trunc8]; exact byte_readSlice1 encBs 0x50 (by omega)
    · subst hrbCur; exact leBytes128_word128_readSlice16 encBs 0x58 (by omega)
    · subst hrbCur; dsimp only; rw [zext64_trunc8]; exact byte_readSlice1 encBs 0x68 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x78 (by omega)
    · subst hrbCur; exact leBytes64_word64_readSlice8 encBs 0x180 (by omega)
  refine Reaches.mono_pre
    (by
      have h920_add : ((rb0.sp - 0x980#64) + 0x920#64) + 18446744073709551608#64 =
          (rb0.sp - 0x980#64) + 0x918#64 := by rw [BitVec.add_assoc]; rfl
      subst hrbCur
      dsimp only [OkStageOwn, OkStageGaps, ptsToU32, ptsToU64, sp0, bbc] at hm_s250 hm_s360 ⊢
      try rw [h920_add]
      try rw [h920_sub]
      sep_rw [hm_s250]; sep_rw [hm_s360]; sep_perm)
    (exec_ok_26d0 deps rb0 rbCur pbPtr sretPtr pb b94 wa8 bbc
      (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.ct1.length) up.bufRk
      s100 s250 s360 s770 (BitVec.ofNat 64 up.capMk)
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps)
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa hcode_box.2 hven_27e8
      hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd hb94 hbbc hs100 hs250 hs360 hs770
      (by subst hrbCur; exact csStatesFrame_step hcsF _)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa
      (arm3_pack_ok m sretPtr uc up enc core388 pad4 rbCur b94 wa8 bbc
        (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.ct1.length) up.bufRk
        s100 s250 s360 s770 (BitVec.ofNat 64 up.capMk) pb v u epb
        hb.hsret_bnd hs100 hs250 hs360 hs770 hcore hpad4 hpb huc huc_res hek henc_res
        htag hbytes
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) rfl (by subst hrbCur; rfl)
        rfl (by subst hrbCur; rfl) rfl (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) rfl
        (by subst hrbCur; rfl)))

/-! ## 2. `PolyEncoder::from_pb` Error Cleanup (`0x03e4..0x0400`) -/

private theorem arm3_err_03f8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk)
    (hx22 : rb.x22 = up.bufDk) (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk)
    (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x03f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xd0 ∗
        ptsToU64 (sp0 + 0xd0#64) .full up.bufMk ∗ ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hd0_bnd : ((rb0.sp - 0x980#64) + 0xd0#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 up.capMk,
        x22 := up.bufDk, x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1 } := by
    cases rb; subst hsp hx19 hx20 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x03f8
  sym_branch hcond
  · have hmk0 : up.capMk = 0 := cbz_zero_of_lt up.mk63 hcond
    simp only [hmk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) up.bufMk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd8 0x10 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_12f4 deps rb0 _ pbPtr sretPtr up.bufDk up.bufCt1 up.capDk up.capCt1
      pb physAvail slotsAvail pa sa hpl hcode hb herr up.dk63 up.dk_ne up.ct63 up.ct_ne
      ?_ rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hmk_ne0 : up.capMk ≠ 0 := cbz_ne_zero hcond
    sym_steps to 0x12e8
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) up.bufMk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd8 0x10 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_12e8 deps rb0 _ pbPtr sretPtr up.bufMk up.bufDk up.bufCt1
      up.capMk up.capDk up.capCt1 pb physAvail slotsAvail pa sa hpl hcode hb herr
      hmk_ne0 up.mk_ne up.dk63 up.dk_ne up.ct63 up.ct_ne
      ?_ rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _

theorem arm3_err_03e4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk)
    (hx21 : rb.x21 = BitVec.ofNat 64 up.capRk) (hx22 : rb.x22 = up.bufDk)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x03e4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xd0 ∗
        ptsToU64 (sp0 + 0xd0#64) .full up.bufMk ∗ ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗
        ptsToU64 (sp0 + 0xf0#64) .full up.bufRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x818 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hf0_bnd : ((rb0.sp - 0x980#64) + 0xf0#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hsn_dealloc : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x03f4 (by decide)
  refine reaches_bupd_in up.reclaimHeaps (by sep_frame; exact Entails.rfl) ?_
  dsimp only [UcParts.dropHeaps]
  have hrk_ne := up.rk_ne
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 up.capMk,
        x21 := BitVec.ofNat 64 up.capRk, x22 := up.bufDk,
        x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1 } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x03e4
  sym_branch hcond
  · have hrk0 : up.capRk = 0 := cbz_zero_of_lt up.rk63 hcond
    simp only [hrk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) up.bufRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf0#64) 8 0x818 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_03f8 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail pa sa
      hpl hcode hb herr ?_ rfl rfl rfl rfl rfl rfl hpa hsa) (by simp only [Nat.reduceAdd]; sep_perm)
    exact csStatesFrame_step hcsF _
  · have hrk_ne0 : up.capRk ≠ 0 := cbz_ne_zero hcond
    simp only [hrk_ne0, ↓reduceIte]
    sym_steps to 0x03f4
    sym_call (dealloc_no_refund_ok deps up.bufRk up.capRk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) up.bufRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf0#64) 8 0x818 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_03f8 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail pa sa
      hpl hcode hb herr ?_ rfl rfl rfl rfl rfl rfl hpa hsa) (by simp only [Nat.reduceAdd]; sep_perm)
    exact csStatesFrame_step hcs1 _

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b
