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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 10 Part B: `PolyEncoder::from_pb` & `Ok` Staging (`StatesFromPbArm10b`)

Proves `0x15d0..0x1628` (`PolyEncoder::from_pb` copy and call) and `0x1ed0..0x1fd0 -> 0x26d0`
(`Ok` staging and `SretWritten` packer) for jump-table Arm `10` (`ct2Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm10b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length writeSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder
  PolynomialEncoder V1State States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolyEncoderOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyEncoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt2SentOwn ChunkedCt2SampledOwn
  StatesOwn StatesResultOwn PolyEncoderFromPbOutOwn polyErrTagByte
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 PolyEncCoreHeap
  ProtoPolyEncHeap unpack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  OkStageGaps leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
  truncate8_word32_exact4 ws_split_at15 exec_ok_26d0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190 pack_tail_1d0 pack_polyEncoder_at_008)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf pack_cloned_byteVec
  materialize_bytes_in materialize_u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a (sub15d0Atom codeAtomLoaded_sub15d0
  ok1ed0Atom codeAtomLoaded_ok1ed0 merge_pts_off polyEncTag64_ne_two polyEncTag64_trunc32
  ws_split_at7 byte_getD_readSlice1 pack_x28_bytes7 src48_slices_eq s360_arm10_eq
  OptEncHeap repack_optPolyEnc_some Arm10AuthEnv Arm10Goal ErrStackPre MidBase
  arm10_err_1c1c arm10_err_1628)

attribute [local simp]
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30

/-! ## 1. `Ok` Path Packer & `0x1ed0..0x1fd0 -> 0x26d0` -/

private theorem arm10_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct2Sampled) (u : V1State.Unchunked.Ct2Sent)
    (epb : PolynomialEncoder) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hpb : pb.innerState = some (.ct2Sampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a) (hsnd : v.sendingCt2 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hx20 : rb.x20 = 12#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 a.macKey.length) (hx10 : rb.x10 = dstMk)
    (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = u.epoch) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.ct2Sampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a },
                         sending_ct2 := enc }) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
      huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
      CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
      hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_1c8 : (sretPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_38 : (sretPtr + 0x198#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_48 : (sretPtr + 0x198#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1b0_24 : (sretPtr + 0x1b0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4
    hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (sretPtr + 0x198#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x1b0#64) dstMk a.macKey hs1b0_24
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
  have htail := pack_tail_1d0 sretPtr rb.x22 rb.x2 rb.x27 rb.x14 wd8 rb.x17
    rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  dsimp only [SretWritten, SretBelow378, SretBelow230, StatesResultOwn, StatesOwn,
    ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [henc]; sep_rw [hrk]; sep_rw [hmk]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 464⌝ ∗
      (ptsToU64 sretPtr .full 12#64 ∗
        (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
          ((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full a.rootKey ∗
            SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full a.macKey) ∗
            ptsToU64 (sretPtr + 0x1c8#64) .full u.epoch)) ∗
        ptsTo (sretPtr + 0x1d0#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl; refine pure_sepConj_intro_left ⟨hsret, htl⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hs8_1c8 ?_))
  exact sepConj_mono_right _ (pure_sepConj_intro_left hs198_38
    (sepConj_mono_left _ (pure_sepConj_intro_left hs198_48 Entails.rfl)))

private theorem split_stack_1ed0 (sp0 : BitVec 64) :
    (ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xd8#64) 0x18 ∗ ptsToUninit (sp0 + 0xf8#64) 0x678) =
    (ptsToUninit sp0 0x94 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗ ptsToUninit (sp0 + 0x98#64) 0x10 ∗
      ptsToUninit (sp0 + 0xa8#64) 8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
      ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
      ptsToUninit (sp0 + 0xe0#64) 0x10 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
      ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗
      ptsToUninit (sp0 + 0x270#64) 0xe8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
      ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
      ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗
      ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x94) (n := 0x3c) (by decide),
    ptsToUninit_add (addr := sp0 + 0xd8#64) (m := 8) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x670) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 0x38) (by decide),
    ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x148) (n := 0x528) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x98#64) (m := 0x10) (n := 0x28) (by decide),
    ptsToUninit_add (addr := sp0 + 0x248#64) (m := 8) (n := 0x520) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x20) (by decide),
    ptsToUninit_add (addr := sp0 + 0x250#64) (m := 0x20) (n := 0x500) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x0c) (n := 0x14) (by decide),
    ptsToUninit_add (addr := sp0 + 0x270#64) (m := 0xe8) (n := 0x418) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xbc#64) (m := 4) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0x358#64) (m := 8) (n := 0x410) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xc0#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x360#64) (m := 23) (n := 0x3f9) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x377#64) (m := 9) (n := 0x3f0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x380#64) (m := 15) (n := 0x3e1) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x38f#64) (m := 1) (n := 0x3e0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

private theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    ext i hi; have h32 : i < 32 := by omega
    simp [BitVec.zeroExtend, hi, h32]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

private theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [h32, hsub32, hsub64]

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem arm10_ok_1ed0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 : List (BitVec 8)) (pa sa : Nat) (hsnd : v.sendingCt2 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx18 : rb.x18 = polyEncTag64 enc)
    (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = u.epoch)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1ed0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 0x18 ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x678 ∗ ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x778#64) .full (core388 ++ pad4) ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  set src392 := core388 ++ pad4
  have h392 : src392.length = 392 := by simp [src392, hcore, hpad4]
  have h778_bnd : (sp0 + 0x778#64).toNat + 392 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h380_bnd : (sp0 + 0x380#64).toNat + 15 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h250_bnd : (sp0 + 0x250#64).toNat + 0x108 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hven27e8 := ae.env.hpl.ven_states_from_pb 0x27e8 (by decide)
  refine reaches_rw_in (Entails.of_eq (split_stack_1ed0 sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
  refine materialize_u64_in (sp0 + 0xd8#64) (by sep_frame; exact Entails.rfl) fun wd8 => ?_
  refine materialize_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
  refine materialize_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 => ?_
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  set u360a := u360.take 16; set u360b := u360.drop 16
  have hu360a : u360a.length = 16 := by simp [u360a, List.length_take, hu360]
  have hu360b : u360b.length = 7 := by simp [u360b, List.length_drop, hu360]
  have hu360_eq : u360 = u360a ++ u360b := (List.take_append_drop 16 u360).symm
  conv in ptsTo (sp0 + 0x360#64) _ _ => rw [hu360_eq]
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x380#64) 15 (by sep_frame; exact Entails.rfl) fun u380 hu380 => ?_
  set u380a := u380.take 8; set u380b := u380.drop 8
  have hu380a : u380a.length = 8 := by simp [u380a, List.length_take, hu380]
  have hu380b : u380b.length = 7 := by simp [u380b, List.length_drop, hu380]
  have hu380_eq : u380 = u380a ++ u380b := (List.take_append_drop 8 u380).symm
  conv in ptsTo (sp0 + 0x380#64) _ _ => rw [hu380_eq]
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x18 := polyEncTag64 enc, x19 := sretPtr,
        x26 := u.epoch, x27 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx18 hx19 hx26 hx27 hx29 ⊢
    rw [hsp, hx18, hx19, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded ok1ed0Atom (shiftStatesAt pl 0x1ed0#64) :=
    ae.env.hcode.trans codeAtomLoaded_ok1ed0
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8))
      (w918 : BitVec 64) =>
    exec_ok_26d0 deps rb0 rb2 pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)
      pa0 sa0 (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa ae.env.hcode hven27e8
      ae.env.hb.hsp0 ae.env.hb.hsp980 ae.env.hb.hsret_al ae.env.hb.hsret_bnd
  rw [← shiftStatesAt_addr pl (id := ok1ed0Atom.id) 0x1ed0#64 0x0000#64 0x1ed0#64]
  dsimp only [sp0] at *
  sym_steps to 0x0800
  rw [shiftStatesAt_addr pl (id := ok1ed0Atom.id) 0x1ed0#64 0x0800#64 0x26d0#64]; clear hsub
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0xc8#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h392_split : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  rw [h392_split]
  have hs770_eq : (ptsToU64 (sp0 + 0x770#64) .full (polyEncTag64 enc) ∗
      ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 (polyEncTag64 enc) ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  refine reaches_rw_in (Entails.of_eq hs770_eq) (by sep_frame; exact Entails.rfl) ?_
  have hdrop_uninit : ptsTo (sp0 + 0x798#64) .full (src392.drop 32) ⊢
      |==> ptsToUninit (sp0 + 0x798#64) 0x168 := by
    have hl : (src392.drop 32).length = 0x168 := by simp [List.length_drop, h392]
    simpa [hl] using ptsTo_uninit_of_full (sp0 + 0x798#64) (src392.drop 32)
  refine reaches_bupd_in hdrop_uninit (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x168 0x10 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hs250_merge :
      (ptsTo (sp0 + 0x250#64) .full u250 ∗
        ptsTo (sp0 + 0x270#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0)) ∗
        ptsTo (sp0 + 0x280#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0)) ∗
        ptsTo (sp0 + 0x2a0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0)) ∗
        ptsTo (sp0 + 0x2c0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0)) ∗
        ptsTo (sp0 + 0x2e0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0)) ∗
        ptsTo (sp0 + 0x2f0#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0)) ∗
        ptsTo (sp0 + 0x310#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0)) ∗
        ptsTo (sp0 + 0x330#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0)) ∗
        ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice src392 0x178 8) 0)) =
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice src392 0x98 0xe8) := by
    have h98 : (readSlice src392 0x98 16).length = 16 := readSlice_length (by omega)
    have ha8 : (readSlice src392 0xa8 32).length = 32 := readSlice_length (by omega)
    have hc8 : (readSlice src392 0xc8 32).length = 32 := readSlice_length (by omega)
    have he8 : (readSlice src392 0xe8 32).length = 32 := readSlice_length (by omega)
    have h108 : (readSlice src392 0x108 16).length = 16 := readSlice_length (by omega)
    have h118 : (readSlice src392 0x118 32).length = 32 := readSlice_length (by omega)
    have h138 : (readSlice src392 0x138 32).length = 32 := readSlice_length (by omega)
    have h158 : (readSlice src392 0x158 32).length = 32 := readSlice_length (by omega)
    have h178 : (readSlice src392 0x178 8).length = 8 := readSlice_length (by omega)
    change (ptsTo (sp0 + BitVec.ofNat 64 0x250) .full u250 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x270) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x280) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2a0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2c0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x2e0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x2f0) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x310) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x330) .full _ ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x350) .full
        (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) = _
    rw [leBytes128_word128_readSlice16 src392 0x98 (by omega),
      leBytes128_word128_readSlice16 src392 0xa8 (by omega), leBytes128_word128_readSlice16 src392 0xb8 (by omega),
      leBytes128_word128_readSlice16 src392 0xc8 (by omega), leBytes128_word128_readSlice16 src392 0xd8 (by omega),
      leBytes128_word128_readSlice16 src392 0xe8 (by omega), leBytes128_word128_readSlice16 src392 0xf8 (by omega),
      leBytes128_word128_readSlice16 src392 0x108 (by omega),
      leBytes128_word128_readSlice16 src392 0x118 (by omega), leBytes128_word128_readSlice16 src392 0x128 (by omega),
      leBytes128_word128_readSlice16 src392 0x138 (by omega), leBytes128_word128_readSlice16 src392 0x148 (by omega),
      leBytes128_word128_readSlice16 src392 0x158 (by omega), leBytes128_word128_readSlice16 src392 0x168 (by omega),
      leBytes64_word64_readSlice8 src392 0x178 (by omega),
      readSlice_adj_append src392 0xa8 16 16 (by omega), readSlice_adj_append src392 0xc8 16 16 (by omega),
      readSlice_adj_append src392 0xe8 16 16 (by omega), readSlice_adj_append src392 0x118 16 16 (by omega),
      readSlice_adj_append src392 0x138 16 16 (by omega), readSlice_adj_append src392 0x158 16 16 (by omega)]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x250) (o2 := 0x270) (n1 := 0x20) (n2 := 16) u250 _ hu250 h98,
      merge_pts_off (o1 := 0x250) (o2 := 0x280) (n1 := 0x30) (n2 := 32) _ _ (by simp [hu250, h98]) ha8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2a0) (n1 := 0x50) (n2 := 32) _ _ (by simp [hu250, h98, ha8]) hc8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2c0) (n1 := 0x70) (n2 := 32) _ _ (by simp [hu250, h98, ha8, hc8]) he8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2e0) (n1 := 0x90) (n2 := 16) _ _ (by simp [hu250, h98, ha8, hc8, he8]) h108,
      merge_pts_off (o1 := 0x250) (o2 := 0x2f0) (n1 := 0xa0) (n2 := 32) _ _ (by simp [hu250, h98, ha8, hc8, he8, h108]) h118,
      merge_pts_off (o1 := 0x250) (o2 := 0x310) (n1 := 0xc0) (n2 := 32) _ _ (by simp [hu250, h98, ha8, hc8, he8, h108, h118]) h138,
      merge_pts_off (o1 := 0x250) (o2 := 0x330) (n1 := 0xe0) (n2 := 32) _ _ (by simp [hu250, h98, ha8, hc8, he8, h108, h118, h138]) h158,
      merge_pts_off (o1 := 0x250) (o2 := 0x350) (n1 := 0x100) (n2 := 8) _ _ (by simp [hu250, h98, ha8, hc8, he8, h108, h118, h138, h158]) h178]
    simp only [List.append_assoc]
    rw [readSlice_adj_append src392 0x158 32 8 (by omega), readSlice_adj_append src392 0x138 32 40 (by omega),
      readSlice_adj_append src392 0x118 32 72 (by omega), readSlice_adj_append src392 0x108 16 104 (by omega),
      readSlice_adj_append src392 0xe8 32 120 (by omega), readSlice_adj_append src392 0xc8 32 152 (by omega),
      readSlice_adj_append src392 0xa8 32 184 (by omega), readSlice_adj_append src392 0x98 16 216 (by omega)]
  refine reaches_rw_in (Entails.of_eq hs250_merge) (by sep_frame; exact Entails.rfl) ?_
  have hs360_merge :
      (ptsTo (sp0 + 0x360#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 0 1) ++
            writeSlice u360b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x377#64) .full u377 ∗
        ptsTo (sp0 + 0x380#64) .full
          (writeSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 7
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 0 1) ++
            writeSlice u380b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x38f#64) .full u38f) =
      ptsTo (sp0 + 0x360#64) .full (((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++
        u377 ++ ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f) := by
    have h81 : (readSlice src392 0x81 16).length = 16 := readSlice_length (by omega)
    have h90 : (readSlice src392 0x90 8).length = 8 := readSlice_length (by omega)
    have h69 : (readSlice src392 0x69 8).length = 8 := readSlice_length (by omega)
    have h70 : (readSlice src392 0x70 8).length = 8 := readSlice_length (by omega)
    rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
      leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega),
      ws_split_at15 _ u360b _ h81 hu360b h90,
      ws_split_at7 _ u380b _ h69 hu380b h70]
    change (ptsTo (sp0 + BitVec.ofNat 64 0x360) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x377) .full u377 ∗
      ptsTo (sp0 + BitVec.ofNat 64 0x380) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x38f) .full u38f) = _
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 9) _ u377 (by simp [List.length_take, h81, h90]) hu377,
      merge_pts_off (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 15) _ _ (by simp [List.length_take, hu377, h81, h90]) (by simp [List.length_take, h69, h70]),
      merge_pts_off (o1 := 0x360) (o2 := 0x38f) (n1 := 47) (n2 := 1) _ u38f (by simp [List.length_take, hu377, h81, h90, h69, h70]) hu38f]
  refine reaches_rw_in (Entails.of_eq hs360_merge) (by sep_frame; exact Entails.rfl) ?_
  set s250 := u250 ++ readSlice src392 0x98 0xe8
  set s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
    ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
  set s770 := leBytes64 (polyEncTag64 enc) ++ src392.take 32
  set bbc := leBytes32 (((readSlice src392 0x80 1).getD 0 0#8).zeroExtend 32)
  have hs250_len : s250.length = 0x108 := by
    simp [s250, hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)]
  have ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_arm10_eq src392 u377 u38f h392 hu377 hu38f
  have hs770_len : s770.length = 0x28 := by simp [s770, List.length_take, h392]
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_drop : s250.drop 0x20 = readSlice src392 0x98 0xe8 := by
    simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc_0 : [bbc.getD 0 0#8] = readSlice src392 0x80 1 := by
    rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 src392 0x80 (by omega)
  refine with_cur_rb fun rbCur hrbCur => ?_
  have hbytes : sretBytes010_190 rbCur bbc s250 s360 ++ leBytes64 rbCur.x5 = core388 ++ pad4 := by
    subst hrbCur
    dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
    have hx6 : [(BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8)).truncate 8] = readSlice src392 0x50 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x50 (by omega)
    have hx21 : [(BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8)).truncate 8] = readSlice src392 0x68 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x68 (by omega)
    rw [leBytes64_word64_readSlice8 src392 0x00 (by omega), leBytes64_word64_readSlice8 src392 0x08 (by omega),
      leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
      leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
      leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
      leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
      hx6, x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega), leBytes128_word128_readSlice16 src392 0x58 (by omega),
      hx21, hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
      hbbc_0, hs360_t23, hs250_drop, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
    simp only [← List.append_assoc]
    rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
      readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
      readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
      readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
      readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
      readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
      readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
      readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
      readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
      readSlice_adj_append src392 0x00 384 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392), src392]
  exact jump_join (hok_cont rbCur b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length) wd8 dstRk
      s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
      hb94 hbbc_len hs100 hs250_len hs360_len hs770_len
      (by subst hrbCur; exact csStatesFrame_step hcsF _)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa
      (arm10_pack_ok m sretPtr dstRk dstMk a enc core388 pad4 rbCur
        b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length) wd8 dstRk
        s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length) pb v u epb
        ae.env.hb.hsret_bnd hs100 hs250_len hs360_len hs770_len hcore hpad4
        ae.env.hpb ae.huc ae.hauth hsnd hencPb
        (by subst hrbCur; rfl) (by subst hrbCur; exact polyEncTag64_trunc32 enc) hbytes
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)))
    (by dsimp only [OkStageOwn, OkStageGaps, ptsToU32, ptsToU64, sp0]; simp only [Nat.reduceAdd]; sep_perm)

/-! ## 2. `0x15d0..0x1628` (`PolyEncoder::from_pb` Copy & Dispatch) -/

private theorem arm10_after_enc_161c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder)
    (encRes : Except CryptoVerification.LibsignalSpqrV1.PolynomialError PolyEncoder) (pa3 sa3 : Nat)
    (hsnd : v.sendingCt2 = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok encRes)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx26 : rb.x26 = u.epoch) (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa3 : pa0 - statesFromPbPhysNeed deps pb ≤ pa3)
    (hsa3 : sa0 - statesFromPbSlotsNeed deps pb ≤ sa3) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x161c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 0x18 ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x678 ∗ PolyEncoderFromPbOutOwn m.Block (sp0 + 0x770#64) encRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa3 sa3)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hmk63 : a.macKey.length < 2 ^ 63 := by have := ae.hmk_max; unfold MAX_MALLOC_REQ at this; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x26 := u.epoch,
        x27 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx26 hx27 hx29 ⊢
    rw [hsp, hx19, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    sym_steps to 0x1628
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) 2#64) (by sep_frame; exact Entails.rfl) ?_
    have hu8 : ptsToU8 (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full (polyErrTagByte polyErr) ⊢
        |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x778#64) 1 := by
      rw [show ((rb0.sp - 0x980#64) + 0x770#64) + 8#64 = (rb0.sp - 0x980#64) + 0x778#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsTo_uninit_of_full _ _
    refine reaches_bupd_in hu8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 1 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 9 (0x190 - 9) (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x678 0x190 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x808 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, ae.hauth,
        CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi,
        hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm10_err_1628 ae.env _ dstRk dstMk a pa3 sa3 herr hmk63
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa3 hsa3) (by dsimp only [ErrStackPre]; sep_perm)
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64) enc)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
    have hm392 : (ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full core388 ∗
        ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 0x18c#64) .full pad4) =
        ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_rw_in (Entails.of_eq hm392) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1624; sym_branch hcond3
    · exact jump_join (arm10_ok_1ed0 ae _ dstRk dstMk epb enc core388 pad4 pa3 sa3 hsnd hencPb
          hcore hpad4 (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl hpa3 hsa3) (by sep_perm)
    · exact Bool.noConfusion ((polyEncTag64_ne_two enc).symm.trans hcond3)

theorem arm10_at_15d0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk w22 : BitVec 64) (pa2 sa2 : Nat)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = w22) (hx26 : rb.x26 = u.epoch)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x15d0#64)
      (ctx ∗ regsOwn rb ∗ MidBase m rb0 sretPtr pbPtr dstRk w22 src48 v a (statesSubStackNeed deps) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xf8#64) 0x818 ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidBase]
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hcode := ae.env.hcode; have h48 := ae.h48
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := ae.hrk_max; unfold MAX_MALLOC_REQ at this; omega
  have hmk63 : a.macKey.length < 2 ^ 63 := by have := ae.hmk_max; unfold MAX_MALLOC_REQ at this; omega
  have hp10_bnd : (pbPtr + 0x10#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.hpb_bnd (by decide)
  have he8_bnd : (sp0 + 0xe8#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h580_bnd : (sp0 + 0x580#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h589_bnd : (sp0 + 0x589#64).toNat + 23 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := w22, x26 := u.epoch,
        x27 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx22, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingCt2 with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22
    simp only [StatesFromPbCommon.optEncPhys, StatesFromPbCommon.optEncSlots, hsnd, Nat.sub_zero] at hpa_fin hsa_fin
    sym_steps to 0x15d4; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_steps to 0x1c1c
      have he8_u : ptsToU32 (sp0 + 0xe8#64) .full (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32) ⊢
          |==> ptsToUninit (sp0 + 0xe8#64) 4 := ptsTo_uninit_of_full _ _
      have hsrc_u : ptsTo (pbPtr + 0x10#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x10#64) 0x30 := by
        simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x10#64) src48
      refine reaches_bupd_in he8_u (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (sp0 + 0xd8#64) 0x10 4 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (sp0 + 0xd8#64) 0x14 4 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x10 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x40 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, ae.hauth,
          CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
          Bind.bind, Except.bind, Functor.map, Except.map]
      exact jump_join (arm10_err_1c1c ae.env _ dstRk dstMk a pa2 sa2 herr hmk63
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa_fin hsa_fin) (by dsimp only [ErrStackPre]; sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block (sp0 + 0x580#64) epb w22 src48 h580_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hw22⟩ => ?_)
    subst hw22
    simp only [StatesFromPbCommon.optEncPhys, StatesFromPbCommon.optEncSlots, hsnd] at hpa2 hsa2 hpa_fin hsa_fin
    rw [ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 0x488) (n := 0x390) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x580#64) (m := 8) (n := 0x388) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x588#64) (m := 1) (n := 0x387) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x589#64) (m := 23) (n := 0x370) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x5a0#64) (m := 16) (n := 0x360) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x5b0#64) (m := 8) (n := 0x358) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x5b8#64) (m := 0x1b8) (n := 0x1a0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x770#64) (m := 0x190) (n := 0x10) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_bytes_in (sp0 + 0x589#64) 23 (by sep_frame; exact Entails.rfl) fun u589 hu589 => ?_
    set u589a := u589.take 16; set u589b := u589.drop 16
    have hu589a : u589a.length = 16 := by simp [u589a, List.length_take, hu589]
    have hu589b : u589b.length = 7 := by simp [u589b, List.length_drop, hu589]
    have hu589_eq : u589 = u589a ++ u589b := (List.take_append_drop 16 u589).symm
    conv in ptsTo (sp0 + 0x589#64) _ _ => rw [hu589_eq]
    have hsub : ctx ⊢ CodeAtomLoaded sub15d0Atom (shiftStatesAt pl 0x15d0#64) := hcode.trans codeAtomLoaded_sub15d0
    clear hcode
    rw [← shiftStatesAt_addr pl (id := sub15d0Atom.id) 0x15d0#64 0x0000#64 0x15d0#64]
    dsimp only [ptsToU32, sp0]; sym_steps to 0x0004; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_steps to 0x000c; sym_branch hcond2
      · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond2)
      · sym_steps to 0x0048
        rw [shiftStatesAt_addr pl (id := sub15d0Atom.id) 0x15d0#64 0x0048#64 0x1618#64]; clear hsub
        have hcode := ae.env.hcode
        have h588_merge :
            (ptsToU8 (sp0 + 0x588#64) .full ((BitVec.zeroExtend 64
                (word32OfBytesLE (leBytes32 (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32)) 0)).truncate 8) ∗
              ptsTo (sp0 + 0x589#64) .full
                (writeSlice (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)) 15
                  (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 0 1) ++
                  writeSlice u589b 0
                    (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 1 7)) ∗
              ptsTo (sp0 + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
              ptsToU64 (sp0 + 0x5b0#64) .full (word64OfBytesLE (readSlice src48 40 8) 0)) =
            ptsTo (sp0 + 0x588#64) .full src48 := by
          have hb0 : (BitVec.zeroExtend 64
              (word32OfBytesLE (leBytes32 (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32)) 0)).truncate 8 =
              (readSlice src48 0 1).getD 0 0#8 := by
            rw [truncate8_word32_exact4 _ (by simp [leBytes32]), leBytes32_zext32_getD0]
          have h1 : (readSlice src48 1 16).length = 16 := readSlice_length (by omega)
          have h16 : (readSlice src48 16 8).length = 8 := readSlice_length (by omega)
          have h24 : (readSlice src48 24 16).length = 16 := readSlice_length (by omega)
          have h40 : (readSlice src48 40 8).length = 8 := readSlice_length (by omega)
          rw [hb0, leBytes128_word128_readSlice16 src48 1 (by omega),
            leBytes64_word64_readSlice8 src48 16 (by omega), leBytes128_word128_readSlice16 src48 24 (by omega),
            ws_split_at15 _ u589b _ h1 hu589b h16]
          change (ptsTo (sp0 + BitVec.ofNat 64 0x588) .full [(readSlice src48 0 1).getD 0 0#8] ∗
            ptsTo (sp0 + BitVec.ofNat 64 0x589) .full _ ∗
            ptsTo (sp0 + BitVec.ofNat 64 0x5a0) .full _ ∗
            ptsTo (sp0 + BitVec.ofNat 64 0x5b0) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) = _
          rw [leBytes64_word64_readSlice8 src48 40 (by omega)]
          simp only [← sepConj_assoc]
          rw [merge_pts_off (o1 := 0x588) (o2 := 0x589) (n1 := 1) (n2 := 23) _ _ (by simp) (by simp [List.length_take, h1, h16]),
            merge_pts_off (o1 := 0x588) (o2 := 0x5a0) (n1 := 24) (n2 := 16) _ _ (by simp [List.length_take, h1, h16]) h24,
            merge_pts_off (o1 := 0x588) (o2 := 0x5b0) (n1 := 40) (n2 := 8) _ _ (by simp [List.length_take, h1, h16, h24]) h40,
            src48_slices_eq src48 h48]
        refine reaches_rw_in (Entails.of_eq h588_merge) (by sep_frame; exact Entails.rfl) ?_
        have hpack580 : (ptsToU64 (sp0 + 0x580#64) .full (BitVec.ofNat 64 cap0) ∗
            ptsTo (sp0 + 0x588#64) .full src48 ∗
            ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
            ProtoPolyEncoderOwn m.Block (sp0 + 0x580#64) .full (pbToProtoPolyEncoder epb) := by
          refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
          refine Entails.trans ?_ (sepExists_intro _ cap0)
          exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
        refine reaches_rw_in hpack580 (by sep_frame; exact Entails.rfl) ?_
        have he8_u : ptsTo (sp0 + 0xe8#64) .full (leBytes32 (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32)) ⊢
            |==> ptsToUninit (sp0 + 0xe8#64) 4 := ptsTo_uninit_of_full _ _
        have hsrc_u : ptsTo (pbPtr + 0x10#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x10#64) 0x30 := by
          simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x10#64) src48
        refine reaches_bupd_in he8_u (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in (sp0 + 0xd8#64) 0x10 4 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in (sp0 + 0xd8#64) 0x14 4 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x10 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x40 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
        obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
        have hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
        have _hven_enc := ae.env.hpl.ven_states_from_pb 0x1618 (by decide)
        sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
          ((rb0.sp - 0x980#64) + 0x580#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2)
        have hcs_call := ‹CalleeSavedPreserved _ _›
        have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_call
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun pa3 => Reaches.exists_left fun sa3 => Reaches.mono_pre
          (show _ ⊢ ⌜pa2 - deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa3 ∧
              sa2 - deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa3⌝ ∗ _
            by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨hpa3_ge, hsa3_ge⟩ => ?_)
        have hpa3 : pa0 - statesFromPbPhysNeed deps pb ≤ pa3 := by omega
        have hsa3 : sa0 - statesFromPbSlotsNeed deps pb ≤ sa3 := by omega
        refine reaches_merge_uninit_in (sp0 + 0xf8#64) 0x488 0x38 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in (sp0 + 0xf8#64) 0x4c0 0x1b8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm10_after_enc_161c ae _ dstRk dstMk epb encRes pa3 sa3 hsnd hencPb
            (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl hpa3 hsa3)
          (by dsimp only [sp0]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm10b
