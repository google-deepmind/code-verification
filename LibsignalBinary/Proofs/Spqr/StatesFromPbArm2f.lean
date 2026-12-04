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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2e
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part F: `PolyEncoder` Relocation & `PolyDecoder::from_pb` (`StatesFromPbArm2f`)

Proves `0x22dc..0x2368` (`PolyEncoder` stack relocation and `PolyDecoder::from_pb` call) and
`0x236c..0x23c4` (`PolyDecoder` unpack and `memcpy`) for jump-table Arm `2` (`headerSent`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc
  sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder PolyDecoder
  PolynomialEncoder PolynomialDecoder PolynomialError V1State States pbToProtoPolyEncoder
  pbToProtoPolyDecoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own PolyDecoderFromPbOutOwn
  polyErrTagByte polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 forget_optNiche_none cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed optDecPhys optDecSlots CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 PolyEncCoreHeap
  unpack_polyEncoderTag64 unpack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (sub230cAtom codeAtomLoaded_sub230c
  sub236cAtom codeAtomLoaded_sub236c merge_pts_off byte_getD_readSlice1 src32_slices_eq
  OptDecHeap repack_optPolyDec_some optDec_some_pure Arm2AuthEnv VecProps IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d (LowAuthSlots EkSentSlots arm2_err_2ac8
  arm2_err_2b98)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2e (leBytes32_zext32_getD0 arm2_ok_23c8)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

/-! ## 1. `0x236c..0x23c4` (`PolyDecoder::from_pb` Branch & `memcpy`) -/

private theorem split_stack_236c (sp0 : BitVec 64) :
    (ptsToUninit sp0 0x68 ∗ ptsToUninit (sp0 + 0x70#64) 0x30 ∗
      ptsToUninit (sp0 + 0xa8#64) 0x20 ∗ ptsToUninit (sp0 + 0xe8#64) 0x418) =
    (ptsToUninit sp0 0x10 ∗ ptsToUninit (sp0 + 0x10#64) 0x10 ∗ ptsToUninit (sp0 + 0x20#64) 0x48 ∗
      ptsToUninit (sp0 + 0x70#64) 0x24 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗
      ptsToUninit (sp0 + 0x98#64) 8 ∗ ptsToUninit (sp0 + 0xa8#64) 8 ∗
      ptsToUninit (sp0 + 0xb0#64) 0x18 ∗ ptsToUninit (sp0 + 0xe8#64) 0x18 ∗
      ptsToUninit (sp0 + 0x100#64) 0x148 ∗ ptsToUninit (sp0 + 0x248#64) 8 ∗
      ptsToUninit (sp0 + 0x250#64) 23 ∗ ptsToUninit (sp0 + 0x267#64) 9 ∗
      ptsToUninit (sp0 + 0x270#64) 0x290) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x10) (n := 0x58) (by decide),
    ptsToUninit_add (addr := sp0 + 0x70#64) (m := 0x24) (n := 0x0c) (by decide),
    ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 8) (n := 0x18) (by decide),
    ptsToUninit_add (addr := sp0 + 0xe8#64) (m := 0x18) (n := 0x400) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x10#64) (m := 0x10) (n := 0x48) (by decide),
    ptsToUninit_add (addr := sp0 + 0x94#64) (m := 4) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x148) (n := 0x2b8) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x248#64) (m := 8) (n := 0x2b0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x250#64) (m := 23) (n := 0x299) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x267#64) (m := 9) (n := 0x290) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 1200000 in
private theorem arm2_after_dec_236c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk : BitVec 64) (capDk : Nat)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dpb : PolynomialDecoder) (decRes : Except PolynomialError PolyDecoder) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hsnd : v.sendingEk = some epb) (hdec : v.receivingCt1 = some dpb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecPb : PolyDecoder.fromPb (pbToProtoPolyDecoder dpb) = .ok decRes)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x710#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx27 : rb.x27 = u.epoch)
    (hx28 : rb.x28 = BitVec.zeroExtend 64 ((readSlice core388 0 1).getD 0 0#8))
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x236c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x68 ∗ ptsToU64 (sp0 + 0x68#64) .full (polyEncTag64 enc) ∗
        ptsToUninit (sp0 + 0x70#64) 0x30 ∗
        ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
        ptsToU64 (sp0 + 0xc8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗ ptsToUninit (sp0 + 0xe8#64) 0x418 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗ ptsToUninit (sp0 + 0x550#64) 0x30 ∗
        ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗ ptsTo (sp0 + 0x70c#64) .full pad4 ∗
        ptsToUninit (sp0 + 0x710#64) 0x60 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) decRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hpts_ok : dpb.ptsNeeded.toNat = 480 := by
    have hp := ae.hdec_ok; simp [hdec] at hp; rw [hp]; decide
  cases decRes with
  | error err =>
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        hdec, hpts_ok, CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, ae.huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
        CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
        CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
        CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi,
        hencPb, hdecPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by
      cases rb; dsimp only [sp0] at hsp hx19 ⊢; rw [hsp, hx19]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0] at *
    sym_steps to 0x2374; sym_branch _hbr
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x68#64) (polyEncTag64 enc))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) vecNoneNicheWord)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (ptsTo_uninit_of_full (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) [polyErrTagByte err])
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    simp only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x68 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x70 0x30 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 1 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 9 391 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x60 0x190 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x1f0 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2b98 ae _ dstRk dstMk ptrDk capDk enc core388 pad4 pa sa vdk
        herr hcore hpad4 (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [LowAuthSlots]; sep_perm)
  | ok dec =>
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.headerSent { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk },
                           sending_ek := enc, receiving_ct1 := dec }) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        hdec, hpts_ok, CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, ae.huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
        CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
        CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
        CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi,
        hencPb, hdecPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [PolyDecoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyDecoderOwn m.Block (sp0 + 0x770#64) dec)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun mid376 =>
      Reaches.exists_left fun decPad7 => Reaches.mono_pre
        (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧
          mid376.length = 376 ∧ decPad7.length = 7⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, hcap0_63, hmid, hpad7⟩ => ?_)
    set s100 := mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++
      [if dec.isComplete then 1#8 else 0#8] ++ decPad7
    have hs100_len : s100.length = 0x148 := by simp [s100, List.length_drop, hmid, hpad7]
    have hdec_split :
        (ptsTo ((sp0 + 0x770#64) + 8#64) .full mid376 ∗
          ptsToU64 ((sp0 + 0x770#64) + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToU8 ((sp0 + 0x770#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
          ptsTo ((sp0 + 0x770#64) + 0x189#64) .full decPad7) =
        (ptsTo (sp0 + 0x778#64) .full (mid376.take 64) ∗
          ptsTo (sp0 + 0x7b8#64) .full s100) := by
      have ht64 : (mid376.take 64).length = 64 := by simp [List.length_take, hmid]
      have hd312 : (mid376.drop 64).length = 312 := by simp [List.length_drop, hmid]
      symm; dsimp only [s100]; simp only [List.append_assoc]
      rw [ptsTo_append (addr := sp0 + 0x7b8#64) (bs1 := mid376.drop 64) (by simp [hd312, hpad7]), hd312,
        show (sp0 + 0x7b8#64) + BitVec.ofNat 64 312 = (sp0 + 0x770#64) + 0x180#64 by
          simp only [BitVec.add_assoc]; rfl,
        ptsTo_append (addr := (sp0 + 0x770#64) + 0x180#64)
          (bs1 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) (by simp [hpad7]), leBytes64_length,
        show ((sp0 + 0x770#64) + 0x180#64) + 8#64 = (sp0 + 0x770#64) + 0x188#64 by
          simp only [BitVec.add_assoc]; rfl,
        ptsTo_append (addr := (sp0 + 0x770#64) + 0x188#64)
          (bs1 := [if dec.isComplete then 1#8 else 0#8]) (by simp [hpad7]),
        show [if dec.isComplete then (1#8 : BitVec 8) else 0#8].length = 1 from rfl,
        show ((sp0 + 0x770#64) + 0x188#64) + BitVec.ofNat 64 1 = (sp0 + 0x770#64) + 0x189#64 by
          simp only [BitVec.add_assoc]; rfl]
      have hm := merge_pts_off (base := sp0) (o1 := 0x778) (o2 := 0x7b8) (n1 := 64) (n2 := 312)
        (mid376.take 64) (mid376.drop 64) ht64 hd312
      rw [List.take_append_drop 64 mid376] at hm
      simp only [← sepConj_assoc]
      rw [show sp0 + 0x778#64 = sp0 + BitVec.ofNat 64 0x778 from rfl,
        show sp0 + 0x7b8#64 = sp0 + BitVec.ofNat 64 0x7b8 from rfl, hm,
        show sp0 + BitVec.ofNat 64 0x778 = (sp0 + 0x770#64) + 8#64 by simp only [BitVec.add_assoc]; rfl]
      simp only [sepConj_assoc]; rfl
    refine reaches_rw_in (Entails.of_eq hdec_split) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in
      (Entails.of_eq (merge_pts_off (base := sp0) (o1 := 0x588) (o2 := 0x70c) (n1 := 388) (n2 := 4)
        core388 pad4 hcore hpad4))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (split_stack_236c sp0)) (by sep_frame; exact Entails.rfl) ?_
    refine materialize_bytes_in (sp0 + 0x250#64) 23 (by sep_frame; exact Entails.rfl) fun u250ab hu250ab => ?_
    set u250a := u250ab.take 16; set u250b := u250ab.drop 16
    have hu250a : u250a.length = 16 := by simp [u250a, List.length_take, hu250ab]
    have hu250b : u250b.length = 7 := by simp [u250b, List.length_drop, hu250ab]
    have hu250ab_eq : u250ab = u250a ++ u250b := (List.take_append_drop 16 u250ab).symm
    conv in ptsTo (sp0 + 0x250#64) _ _ => rw [hu250ab_eq]
    refine materialize_bytes_in (sp0 + 0x267#64) 9 (by sep_frame; exact Entails.rfl) fun u250c hu250c => ?_
    have hcap0_ne : (BitVec.ofNat 64 cap0 == vecNoneNicheWord) = false :=
      beq_false_of_ne (ofNat64_ne_nicheMinus1 hcap0_63)
    have _hven23c4 := ae.env.hpl.ven_states_from_pb 0x23c4 (by decide)
    have _h100_bnd : (sp0 + 0x100#64).toNat + 0x148 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have _h7b8_bnd : (sp0 + 0x7b8#64).toNat + 0x148 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have _hsn_mc : 0 ≤ statesSubStackNeed deps := Nat.zero_le _
    have hrb : rb =
        { rb with
          sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := sp0 + 0x770#64,
          x23 := sp0 + 0x360#64, x25 := sp0 + 0x710#64, x26 := BitVec.ofNat 64 capDk,
          x27 := u.epoch, x28 := BitVec.zeroExtend 64 ((readSlice core388 0 1).getD 0 0#8),
          x29 := sp0 + 0x920#64 } := by
      cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx25 hx26 hx27 hx28 hx29 ⊢
      rw [hsp, hx19, hx21, hx22, hx23, hx25, hx26, hx27, hx28, hx29]
    conv in regsOwn _ => rw [hrb]
    have hsub : ctx ⊢ CodeAtomLoaded sub236cAtom (shiftStatesAt pl 0x236c#64) :=
      hcode.trans codeAtomLoaded_sub236c
    rw [← shiftStatesAt_addr pl (id := sub236cAtom.id) 0x236c#64 0x0000#64 0x236c#64]
    have ht64 : (mid376.take 64).length = 64 := by simp [List.length_take, hmid]
    dsimp only [sp0] at *
    sym_steps to 0x0008; sym_branch hbr
    · exfalso; rw [cmn_minus1_beq_iff] at hbr; rw [hbr] at hcap0_ne; simp at hcap0_ne
    · sym_steps to 0x0058
      rw [shiftStatesAt_addr pl (id := sub236cAtom.id) 0x236c#64 0x0058#64 0x23c4#64]; clear hsub
      sym_call (deps.memcpy_ok .full s100)
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      have htake_slice : ∀ off n : Nat, off + n ≤ 64 →
          readSlice (mid376.take 64) off n = readSlice mid376 off n := fun off n hle => by
        unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hu250_merge :
          (ptsTo ((rb0.sp - 0x980#64) + 0x250#64) .full
              (writeSlice (leBytes128 (word128OfBytesLE (readSlice (mid376.take 64) 0x29 16) 0)) 15
                (readSlice (leBytes64 (word64OfBytesLE (readSlice (mid376.take 64) 0x38 8) 0)) 0 1) ++
                writeSlice u250b 0
                  (readSlice (leBytes64 (word64OfBytesLE (readSlice (mid376.take 64) 0x38 8) 0)) 1 7)) ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x267#64) .full u250c) =
          ptsTo ((rb0.sp - 0x980#64) + 0x250#64) .full (readSlice mid376 41 23 ++ u250c) := by
        rw [leBytes128_word128_readSlice16 (mid376.take 64) 0x29 (by omega),
          leBytes64_word64_readSlice8 (mid376.take 64) 0x38 (by omega),
          htake_slice 0x29 16 (by omega), htake_slice 0x38 8 (by omega),
          ws_split_at15 _ u250b _ (readSlice_length (by omega)) hu250b (readSlice_length (by omega))]
        have h41 : (readSlice mid376 0x29 16).take 15 ++ readSlice mid376 0x38 8 = readSlice mid376 41 23 := by
          have ht : (readSlice mid376 0x29 16).take 15 = readSlice mid376 0x29 15 := by
            unfold readSlice; simp [List.take_take]
          rw [ht, readSlice_adj_append mid376 0x29 15 8 (by omega)]
        rw [h41]
        exact merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x250) (o2 := 0x267) (n1 := 23) (n2 := 9)
          (readSlice mid376 41 23) u250c (readSlice_length (by omega)) hu250c
      refine reaches_rw_in (Entails.of_eq hu250_merge) (by sep_frame; exact Entails.rfl) ?_
      have h778_split :
          ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (mid376.take 64) =
          (ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (mid376.take 32) ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x798#64) .full ((mid376.take 64).drop 32)) := by
        have hm := merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x778) (o2 := 0x798) (n1 := 32) (n2 := 32)
          ((mid376.take 64).take 32) ((mid376.take 64).drop 32)
          (by simp [List.length_take, ht64]) (by simp [List.length_drop, ht64])
        rw [List.take_append_drop 32 (mid376.take 64)] at hm
        have htt : (mid376.take 64).take 32 = mid376.take 32 := by simp [List.take_take]
        rw [htt] at hm; exact hm.symm
      rw [h778_split]
      set s770 := leBytes64 (BitVec.ofNat 64 cap0) ++ mid376.take 32
      have hs770_eq :
          (ptsToU64 ((rb0.sp - 0x980#64) + 0x770#64) .full (BitVec.ofNat 64 cap0) ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (mid376.take 32)) =
          ptsTo ((rb0.sp - 0x980#64) + 0x770#64) .full s770 :=
        merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x770) (o2 := 0x778) (n1 := 8) (n2 := 32)
          (leBytes64 (BitVec.ofNat 64 cap0)) (mid376.take 32)
          (leBytes64_length _) (by simp [List.length_take, hmid])
      refine reaches_rw_in (Entails.of_eq hs770_eq) (by sep_frame; exact Entails.rfl) ?_
      have h798_uninit : ptsTo ((rb0.sp - 0x980#64) + 0x798#64) .full ((mid376.take 64).drop 32) ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x798#64) 0x20 := by
        have hl : ((mid376.take 64).drop 32).length = 0x20 := by simp [List.length_drop, ht64]
        simpa [hl] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x798#64) ((mid376.take 64).drop 32)
      have h7b8_uninit : ptsTo ((rb0.sp - 0x980#64) + 0x7b8#64) .full s100 ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x7b8#64) 0x148 := by
        simpa [hs100_len] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x7b8#64) s100
      refine reaches_bupd_in h798_uninit (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in h7b8_uninit (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x798#64) 0x20 0x148 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x798#64) 0x168 0x10 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hq1_eq : leBytes128 (word128OfBytesLE (readSlice (mid376.take 64) 0x10 16) 0) =
          readSlice mid376 16 16 := by
        rw [leBytes128_word128_readSlice16 (mid376.take 64) 0x10 (by omega), htake_slice 0x10 16 (by omega)]
      set b94 := leBytes32 (((readSlice (mid376.take 64) 0x28 1).getD 0 0#8).zeroExtend 32)
      have hb94_0 : [b94.getD 0 0#8] = readSlice mid376 40 1 := by
        dsimp only [b94]; rw [leBytes32_zext32_getD0, htake_slice 0x28 1 (by omega)]
        exact byte_getD_readSlice1 mid376 40 (by omega)
      set u250 := readSlice mid376 41 23 ++ u250c
      have hu250_len : u250.length = 0x20 := by
        simp [u250, readSlice_length (bs := mid376) (off := 41) (len := 23) (by omega), hu250c]
      have hu250_t23 : u250.take 23 = readSlice mid376 41 23 := by
        dsimp only [u250]
        have hl : (readSlice mid376 41 23).length = 23 := readSlice_length (by omega)
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact jump_join (arm2_ok_23c8 ae _ dstRk dstMk ptrDk capDk cap0 enc core388 pad4 dec mid376 decPad7
          b94 s100 u250 s770
          (word64OfBytesLE (readSlice (mid376.take 64) 0x20 8) 0)
          (word64OfBytesLE (readSlice (mid376.take 64) 0x00 8) 0)
          pa sa vdk hres hcore hpad4 hmid hpad7
          (by simp [b94, leBytes32]) hb94_0 hs100_len rfl hu250_len hu250_t23
          (by simp [s770, List.length_take, hmid])
          (by rw [leBytes64_word64_readSlice8 (mid376.take 64) 0 (by omega), htake_slice 0 8 (by omega)])
          (by rw [leBytes64_word64_readSlice8 (mid376.take 64) 0x20 (by omega), htake_slice 0x20 8 (by omega)])
          hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by rw [leBytes64_word64_readSlice8 (mid376.take 64) 8 (by omega), htake_slice 8 8 (by omega)])
          rfl hpa hsa)
        (by rw [hq1_eq]; dsimp only [ptsToU32, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm)

/-! ## 2. `0x22dc..0x2368` (`PolyEncoder` Stack Relocation & `PolyDecoder::from_pb` Call) -/

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
theorem arm2_reloc_enc_22dc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk w22 : BitVec 64) (capDk : Nat)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hsnd : v.sendingEk = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx9 : rb.x9 = polyEncTag64 enc)
    (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x980#64) + 0x500#64)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22)
    (hx24 : rb.x24 = (rb0.sp - 0x980#64) + 0x770#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x710#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx27 : rb.x27 = u.epoch)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : optDecPhys deps v.receivingCt1 ≤ pa)
    (hsa_dec : optDecSlots deps v.receivingCt1 ≤ sa)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa - optDecPhys deps v.receivingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa - optDecSlots deps v.receivingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x22dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x330 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0xc0 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
        ptsToUninit (sp0 + 0x550#64) 0x220 ∗
        PolyEncoderTag64Own m.Block (sp0 + 0x770#64) .full enc ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have h32 := ae.h32
  refine reaches_rw_in (unpack_polyEncoderTag64 m.Block (sp0 + 0x770#64) enc)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => Reaches.mono_pre
    (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧
      core388.length = 388 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
  set enc392 := core388 ++ pad4
  have henc392 : enc392.length = 392 := by simp [enc392, hcore, hpad4]
  have henc_split :
      (ptsTo ((sp0 + 0x770#64) + 8#64) .full core388 ∗ ptsTo ((sp0 + 0x770#64) + 0x18c#64) .full pad4) =
      (ptsTo (sp0 + 0x778#64) .full (enc392.take 24) ∗ ptsTo (sp0 + 0x790#64) .full (enc392.drop 24)) := by
    have hm1 := merge_pts_off (base := sp0) (o1 := 0x778) (o2 := 0x8fc) (n1 := 388) (n2 := 4)
      core388 pad4 hcore hpad4
    have hm2 := merge_pts_off (base := sp0) (o1 := 0x778) (o2 := 0x790) (n1 := 24) (n2 := 368)
      (enc392.take 24) (enc392.drop 24)
      (by simp [List.length_take, henc392]) (by simp [List.length_drop, henc392])
    rw [List.take_append_drop 24 enc392] at hm2
    simpa [enc392, BitVec.add_assoc] using hm1.trans hm2.symm
  refine reaches_rw_in (Entails.of_eq henc_split) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := sp0) (m := 0x68) (n := 0x38) (by decide),
    ptsToUninit_add (addr := sp0 + 0x68#64) (m := 8) (n := 0x30) (by decide),
    ptsToUninit_add (addr := sp0 + 0xe8#64) (m := 0x18) (n := 0x318) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xe8#64) + 0x18#64) (m := 23) (n := 0x301) (by decide),
    ptsToUninit_add (addr := sp0 + 0x550#64) (m := 0x30) (n := 0x1f0) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x550#64) + 0x30#64) (m := 8) (n := 0x1e8) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x550#64) + 0x30#64) + 8#64) (m := 1) (n := 0x1e7) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x550#64) + 0x30#64) + 8#64) + 1#64) (m := 23) (n := 0x1d0) (by decide),
    ptsToUninit_add (addr := ((((sp0 + 0x550#64) + 0x30#64) + 8#64) + 1#64) + 23#64) (m := 0x170) (n := 0x60) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_bytes_in (sp0 + 0x100#64) 23 (by sep_frame; exact Entails.rfl) fun u100 hu100 => ?_
  set u100a := u100.take 16; set u100b := u100.drop 16
  have hu100a : u100a.length = 16 := by simp [u100a, List.length_take, hu100]
  have hu100b : u100b.length = 7 := by simp [u100b, List.length_drop, hu100]
  have hu100_eq : u100 = u100a ++ u100b := (List.take_append_drop 16 u100).symm
  conv in ptsTo (sp0 + 0x100#64) _ _ => rw [hu100_eq]
  refine materialize_bytes_in (sp0 + 0x588#64) 1 (by sep_frame; exact Entails.rfl) fun _u588 _hu588 => ?_
  refine materialize_bytes_in (sp0 + 0x589#64) 23 (by sep_frame; exact Entails.rfl) fun u589 hu589 => ?_
  set u589a := u589.take 16; set u589b := u589.drop 16
  have hu589a : u589a.length = 16 := by simp [u589a, List.length_take, hu589]
  have hu589b : u589b.length = 7 := by simp [u589b, List.length_drop, hu589]
  have hu589_eq : u589 = u589a ++ u589b := (List.take_append_drop 16 u589).symm
  conv in ptsTo (sp0 + 0x589#64) _ _ => rw [hu589_eq]
  have _hven2308 := ae.env.hpl.ven_states_from_pb 0x2308 (by decide)
  have _h5a0_bnd : (sp0 + 0x5a0#64).toNat + 0x170 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _h790_bnd : (sp0 + 0x790#64).toNat + 0x170 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hsn_mc : 0 ≤ statesSubStackNeed deps := Nat.zero_le _
  have hrb : rb =
      { rb with
        sp := sp0, x9 := polyEncTag64 enc, x19 := sretPtr, x20 := sp0 + 0x500#64,
        x21 := sp0 + 0x580#64, x22 := w22, x24 := sp0 + 0x770#64, x25 := sp0 + 0x710#64,
        x26 := BitVec.ofNat 64 capDk, x27 := u.epoch, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx9 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx29 ⊢
    rw [hsp, hx9, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  have ht24 : (enc392.take 24).length = 24 := by simp [List.length_take, henc392]
  dsimp only [sp0] at *
  sym_steps to 0x2308
  have hd24_len : (enc392.drop 24).length = 0x170 := by simp [List.length_drop, henc392]
  have _hd24_eq : (0x170#64 : BitVec 64) = BitVec.ofNat 64 (enc392.drop 24).length := by rw [hd24_len]
  sym_call (deps.memcpy_ok .full (enc392.drop 24))
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  have ht_slice : ∀ off n : Nat, off + n ≤ 24 →
      readSlice (enc392.take 24) off n = readSlice enc392 off n := fun off n _ => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h100_merge :
      ptsTo ((rb0.sp - 0x980#64) + 0x100#64) .full
        (writeSlice (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0)) 0 1) ++
          writeSlice u100b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0)) 1 7)) =
      ptsTo ((rb0.sp - 0x980#64) + 0x100#64) .full (readSlice enc392 1 23) := by
    rw [leBytes128_word128_readSlice16 (enc392.take 24) 1 (by omega),
      leBytes64_word64_readSlice8 (enc392.take 24) 16 (by omega),
      ht_slice 1 16 (by omega), ht_slice 16 8 (by omega),
      ws_split_at15 _ u100b _ (readSlice_length (by omega)) hu100b (readSlice_length (by omega))]
    have ht15 : (readSlice enc392 1 16).take 15 = readSlice enc392 1 15 := by
      unfold readSlice; simp [List.take_take]
    rw [ht15, readSlice_adj_append enc392 1 15 8 (by omega)]
  refine reaches_rw_in (Entails.of_eq h100_merge) (by sep_frame; exact Entails.rfl) ?_
  have h778_un : ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (enc392.take 24) ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x778#64) 24 := by
    simpa [ht24] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x778#64) (enc392.take 24)
  have h790_un : ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full (enc392.drop 24) ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x790#64) 0x170 := by
    simpa [hd24_len] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x790#64) (enc392.drop 24)
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) (polyEncTag64 enc))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in h778_un (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in h790_un (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 32 0x170 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hsub30c : ctx ⊢ CodeAtomLoaded sub230cAtom (shiftStatesAt pl 0x230c#64) :=
    hcode.trans codeAtomLoaded_sub230c
  rw [← shiftStatesAt_addr pl (id := sub230cAtom.id) 0x230c#64 0x0000#64 0x230c#64]
  set b100 := readSlice enc392 1 23
  have hb100 : b100.length = 23 := readSlice_length (by omega)
  have h588_rebuild :
      (ptsTo ((rb0.sp - 0x980#64) + 0x588#64) .full
          [BitVec.truncate 8
            (BitVec.zeroExtend 64 ((readSlice (enc392.take 24) 0 1).getD 0 0#8))] ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x589#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice b100 0 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice b100 15 8) 0)) 0 1) ++
            writeSlice u589b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice b100 15 8) 0)) 1 7)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x5a0#64) .full (enc392.drop 24)) =
      (ptsTo ((rb0.sp - 0x980#64) + 0x588#64) .full core388 ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x70c#64) .full pad4) := by
    have hw588 :
        [BitVec.truncate 8
          (BitVec.zeroExtend 64 ((readSlice (enc392.take 24) 0 1).getD 0 0#8))] =
        readSlice enc392 0 1 := by
      have ht8 : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := fun b => by bv_omega
      rw [ht8, ht_slice 0 1 (by omega)]
      exact byte_getD_readSlice1 enc392 0 (by omega)
    have hw589 :
        writeSlice (leBytes128 (word128OfBytesLE (readSlice b100 0 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice b100 15 8) 0)) 0 1) ++
          writeSlice u589b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice b100 15 8) 0)) 1 7) =
        readSlice enc392 1 23 := by
      rw [leBytes128_word128_readSlice16 b100 0 (by omega),
        leBytes64_word64_readSlice8 b100 15 (by omega),
        ws_split_at15 _ u589b _ (readSlice_length (by omega)) hu589b (readSlice_length (by omega))]
      have ht15 : (readSlice b100 0 16).take 15 = readSlice b100 0 15 := by
        unfold readSlice; simp [List.take_take]
      rw [ht15, readSlice_adj_append b100 0 15 8 (by omega)]
      change List.take 23 (List.drop 0 b100) = b100
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    rw [hw588, hw589]
    have hm1 := merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x588) (o2 := 0x589) (n1 := 1) (n2 := 23)
      (readSlice enc392 0 1) (readSlice enc392 1 23) (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append enc392 0 1 23 (by omega), show readSlice enc392 0 24 = enc392.take 24 from rfl] at hm1
    have hm2 := merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x588) (o2 := 0x5a0) (n1 := 24) (n2 := 368)
      (enc392.take 24) (enc392.drop 24) ht24 hd24_len
    rw [List.take_append_drop 24 enc392] at hm2
    have hm3 := merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x588) (o2 := 0x70c) (n1 := 388) (n2 := 4)
      core388 pad4 hcore hpad4
    simp only [← sepConj_assoc]
    exact (congrArg (· ∗ ptsTo ((rb0.sp - 0x980#64) + 0x5a0#64) .full (enc392.drop 24)) hm1).trans
      (hm2.trans hm3.symm)
  have hb100_un : ptsTo ((rb0.sp - 0x980#64) + 0x100#64) .full b100 ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 23 := by
    simpa [hb100] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x100#64) b100
  rcases hdec : v.receivingCt1 with _ | dpb
  · dsimp only [OptDecHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        hdec, ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
        CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
        CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
        CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi,
        hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [optDecPhys, optDecSlots, hdec, Nat.sub_zero] at hpa_fin hsa_fin
    sym_steps to 0x0024; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := sub230cAtom.id) 0x230c#64 0x07bc#64 0x2ac8#64]; clear hsub30c
    refine reaches_rw_in (Entails.of_eq h588_rebuild) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x68#64) (polyEncTag64 enc))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hb100_un (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x418#64) vecNoneNicheWord src32 0x28 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x68 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x70 0x30 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x18 23 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 47 0x301 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x330 0x28 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x358 0xc0 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x60 0x190 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x1f0 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2ac8 ae _ dstRk dstMk ptrDk capDk enc core388 pad4 pa sa vdk
        herr hcore hpad4 (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_perm)
  · refine reaches_rw_in (optDec_some_pure m.Block dpb w22 src32) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨capDec0, hcDec63, hw22, _⟩ => ?_)
    have hw22_ne : (w22 == vecNoneNicheWord) = false := by
      rw [hw22]; exact beq_false_of_ne (ofNat64_ne_nicheMinus1 hcDec63)
    sym_steps to 0x0024; sym_branch hbr
    · exfalso; rw [cmn_minus1_beq_iff] at hbr; rw [hbr] at hw22_ne; simp at hw22_ne
    · refine reaches_rw_in (Entails.of_eq h588_rebuild) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hb100_un (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x18 23 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 47 0x301 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x710#64) (m := 0x38) (n := 0x28) (by decide),
        ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x710#64) + 0x38#64) (m := 8) (n := 0x20) (by decide),
        ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x710#64) + 0x38#64) + 8#64) (m := 1) (n := 31) (by decide),
        ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x710#64) + 0x38#64) + 8#64) + 1#64) (m := 23) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x750#64) 1 (by sep_frame; exact Entails.rfl)
        fun _u750 _hu750 => ?_
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x751#64) 23 (by sep_frame; exact Entails.rfl)
        fun u751 hu751 => ?_
      set u751a := u751.take 16; set u751b := u751.drop 16
      have hu751a : u751a.length = 16 := by simp [u751a, List.length_take, hu751]
      have hu751b : u751b.length = 7 := by simp [u751b, List.length_drop, hu751]
      have hu751_eq : u751 = u751a ++ u751b := (List.take_append_drop 16 u751).symm
      conv in ptsTo ((rb0.sp - 0x980#64) + 0x751#64) _ _ => rw [hu751_eq]
      sym_steps to 0x005c
      rw [shiftStatesAt_addr pl (id := sub230cAtom.id) 0x230c#64 0x005c#64 0x2368#64]; clear hsub30c
      have h750_merge :
          (ptsTo ((rb0.sp - 0x980#64) + 0x750#64) .full
              [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice src32 0 1).getD 0 0#8))] ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x751#64) .full
              (writeSlice (leBytes128 (word128OfBytesLE (readSlice src32 1 16) 0)) 15
                (readSlice (leBytes64 (word64OfBytesLE (readSlice src32 16 8) 0)) 0 1) ++
                writeSlice u751b 0
                  (readSlice (leBytes64 (word64OfBytesLE (readSlice src32 16 8) 0)) 1 7)) ∗
            ptsToU64 ((rb0.sp - 0x980#64) + 0x768#64) .full
              (word64OfBytesLE (readSlice src32 24 8) 0)) =
          ptsTo ((rb0.sp - 0x980#64) + 0x750#64) .full src32 := by
        have hw750 :
            [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice src32 0 1).getD 0 0#8))] =
            [(readSlice src32 0 1).getD 0 0#8] := by
          have ht8 : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := fun b => by bv_omega
          rw [ht8]
        rw [hw750, leBytes128_word128_readSlice16 src32 1 (by omega),
          leBytes64_word64_readSlice8 src32 16 (by omega),
          ws_split_at15 _ u751b _ (readSlice_length (by omega)) hu751b (readSlice_length (by omega))]
        change (ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x750) .full _ ∗
          ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x751) .full _ ∗
          ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x768) .full
            (leBytes64 (word64OfBytesLE (readSlice src32 24 8) 0))) = _
        rw [leBytes64_word64_readSlice8 src32 24 (by omega)]
        simp only [← sepConj_assoc]
        rw [merge_pts_off (o1 := 0x750) (o2 := 0x751) (n1 := 1) (n2 := 23) _ _ (by simp)
              (by simp [List.length_take, readSlice_length (bs := src32) (off := 1) (len := 16) (by omega),
                readSlice_length (bs := src32) (off := 16) (len := 8) (by omega)]),
            merge_pts_off (o1 := 0x750) (o2 := 0x768) (n1 := 24) (n2 := 8) _ _
              (by simp [List.length_take, readSlice_length (bs := src32) (off := 1) (len := 16) (by omega),
                readSlice_length (bs := src32) (off := 16) (len := 8) (by omega)])
              (readSlice_length (by omega)),
            src32_slices_eq src32 h32]
      refine reaches_rw_in (Entails.of_eq h750_merge) (by sep_frame; exact Entails.rfl) ?_
      have h748_bnd : ((rb0.sp - 0x980#64) + 0x748#64).toNat + 0x28 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      have h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      have hdec_pack := repack_optPolyDec_some m.Block ((rb0.sp - 0x980#64) + 0x748#64) dpb w22 src32
        h748_bnd h32
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec_pack
      refine reaches_rw_in hdec_pack (by sep_frame; exact Entails.rfl) ?_
      have hsrc32_un : ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x420#64) 32 := by
        simpa [h32] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x420#64) src32
      refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x418#64) w22)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hsrc32_un (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x330 8 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x338 32 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x358 0xc0 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      obtain ⟨decRes, hdecPb⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder dpb)
      simp only [optDecPhys, optDecSlots, hdec] at hpa_dec hsa_dec hpa_fin hsa_fin
      have _hsn_dec : deps.decStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
      have _hven2368 := ae.env.hpl.ven_states_from_pb 0x2368 (by decide)
      sym_call (deps.poly_dec_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
        ((rb0.sp - 0x980#64) + 0x748#64) (pbToProtoPolyDecoder dpb) decRes pa sa)
      have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 => Reaches.mono_pre
        (show _ ⊢ ⌜pa - deps.decPhysNeed (pbToProtoPolyDecoder dpb) ≤ pa1 ∧
          sa - deps.decSlotsNeed (pbToProtoPolyDecoder dpb) ≤ sa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x38 0x28 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hc0_t24 : readSlice (enc392.take 24) 0 1 = readSlice core388 0 1 := by
        rw [ht_slice 0 1 (by omega)]
        dsimp only [enc392, readSlice]
        rw [List.drop_zero, List.drop_zero, List.take_append_of_le_length (by omega)]
      exact jump_join (arm2_after_dec_236c ae _ dstRk dstMk ptrDk capDk epb enc core388 pad4
          dpb decRes pa1 sa1 vdk hsnd hdec hencPb hdecPb hcore hpad4
          hcs2 rfl rfl rfl rfl rfl rfl rfl rfl (by rw [← hc0_t24]) rfl
          (by omega) (by omega))
        (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2f
