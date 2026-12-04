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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2f
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part G: `Authenticator` Dealloc, `EkSent` Staging & `PolyEncoder::from_pb` (`StatesFromPbArm2g`)

Proves `0x2180..0x21ac` (original `Authenticator` buffer deallocation) and `0x21ac..0x2264`
(`EkSentSlots` staging and `PolyEncoder::from_pb` call/branch) for jump-table Arm `2` (`headerSent`)
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc emp_sepConj
  sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder
  PolynomialError V1State States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyEncoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderFromPbOutOwn polyErrTagByte
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 forget_optNiche_none reclaim_ite_buf
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed optEncPhys optEncSlots optDecPhys optDecSlots CsStatesFrame
  StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 ProtoPolyEncHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 x28_bytes7_eq ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (sub21acAtom codeAtomLoaded_sub21ac
  merge_pts_off polyEncTag64_ne_two src48_slices_eq OptEncHeap repack_optPolyEnc_some OptDecHeap
  Arm2AuthEnv VecProps IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d (LowAuthSlots EkSentSlots arm2_err_2294
  arm2_err_2268)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2f (arm2_reloc_enc_22dc)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30

private theorem lsr8_reconstruct_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 (w >>> 8)).take 7 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hk : ∀ k : Nat, (w >>> 8).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; congr 1; omega
  unfold leBytes64
  simp only [List.take, h0, hk, Nat.reduceAdd, List.singleton_append]

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

/-! ## 1. `0x21ac..0x2264` (`EkSentSlots` Staging & `PolyEncoder::from_pb`) -/

private theorem arm2_after_enc_225c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk w22 : BitVec 64) (capDk : Nat)
    (epb : PolynomialEncoder) (encRes : Except PolynomialError PolyEncoder) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hsnd : v.sendingEk = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok encRes)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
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
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x225c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x330 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0xc0 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
        ptsToUninit (sp0 + 0x550#64) 0x220 ∗
        PolyEncoderFromPbOutOwn m.Block (sp0 + 0x770#64) encRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  cases encRes with
  | error err =>
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      rcases hrc : v.receivingCt1 with _ | dpb
      · simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hrc, ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
          CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
          CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
          hencPb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      · have hp := ae.hdec_ok; simp [hrc] at hp
        have h480 : dpb.ptsNeeded.toNat = 480 := by rw [hp]; decide
        simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hrc, h480, ae.huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
          CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
          CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
          hencPb, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    have hrb : rb =
        { rb with
          sp := sp0, x19 := sretPtr, x22 := w22, x26 := BitVec.ofNat 64 capDk,
          x29 := sp0 + 0x920#64 } := by
      cases rb; dsimp only [sp0] at hsp hx19 hx22 hx26 hx29 ⊢
      rw [hsp, hx19, hx22, hx26, hx29]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0, LowAuthSlots] at *
    sym_steps to 0x2264; sym_branch _hbr
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) 2#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (ptsTo_uninit_of_full (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) [polyErrTagByte err])
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    simp only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 1 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 9 391 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x550#64) 0x220 0x190 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x550#64) 0x3b0 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2268 ae _ dstRk dstMk ptrDk w22 capDk pa sa vdk herr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl (by omega) (by omega))
      (by dsimp only [LowAuthSlots]; sep_perm)
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    refine reaches_rw_in (StatesFromPbReloc.unpack_polyEncoderTag64 m.Block (sp0 + 0x770#64) enc)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => Reaches.mono_pre
      (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧
        core388.length = 388 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨h770_bnd, hcore, hpad4⟩ => ?_)
    have _hne2 := polyEncTag64_ne_two enc
    have hrb : rb =
        { rb with
          sp := sp0, x19 := sretPtr, x20 := sp0 + 0x500#64, x21 := sp0 + 0x580#64,
          x22 := w22, x24 := sp0 + 0x770#64, x25 := sp0 + 0x710#64,
          x26 := BitVec.ofNat 64 capDk, x27 := u.epoch, x29 := sp0 + 0x920#64 } := by
      cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx29 ⊢
      rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx29]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0, LowAuthSlots] at *
    sym_steps to 0x2264; sym_branch _hbr
    have hrep := StatesFromPbReloc.repack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64)
      enc core388 pad4 h770_bnd hcore hpad4
    refine reaches_rw_in hrep (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_reloc_enc_22dc ae _ dstRk dstMk ptrDk w22 capDk epb enc pa sa vdk
        hsnd hencPb (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa_dec hsa_dec hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_perm)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem arm2_stage_ek_and_enc_21ac {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk wEnc0 w22 : BitVec 64) (capDk pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22)
    (hx23 : rb.x23 = dstRk)
    (hx26 : rb.x26 = dstRk >>> 8)
    (hx27 : rb.x27 = u.epoch)
    (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1 ≤ pa)
    (hsa : optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1 ≤ sa)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa - optEncPhys deps v.sendingEk - optDecPhys deps v.receivingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa - optEncSlots deps v.sendingEk - optDecSlots deps v.receivingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x21ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hpb_bnd := ae.env.hb.hpb_bnd
  have h48 := ae.h48; have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hrk_ne_m1 : (BitVec.ofNat 64 a.rootKey.length == vecNoneNicheWord) = false :=
    beq_false_of_ne (ofNat64_ne_nicheMinus1 hrk63)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have _hpb60_bnd : (pbPtr + 0x60#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  rw [ptsToUninit_add (addr := sp0 + 0x440#64) (m := 0xc0) (n := 0x410) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x440#64) + 0xc0#64) (m := 8) (n := 0x408) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x440#64) + 0xc0#64) + 8#64) (m := 1) (n := 0x407) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) (m := 4) (n := 0x403) (by decide),
    ptsToUninit_add (addr := ((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) (m := 2) (n := 0x401) (by decide),
    ptsToUninit_add (addr := (((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) (m := 1) (n := 0x400) (by decide),
    ptsToUninit_add (addr := ((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) (m := 8) (n := 0x3f8) (by decide),
    ptsToUninit_add (addr := (((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) (m := 8) (n := 0x3f0) (by decide),
    ptsToUninit_add (addr := ((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) (m := 8) (n := 0x3e8) (by decide),
    ptsToUninit_add (addr := (((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x3e0) (by decide),
    ptsToUninit_add (addr := ((((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x3d8) (by decide),
    ptsToUninit_add (addr := (((((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x3d0) (by decide),
    ptsToUninit_add (addr := ((((((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x3c8) (by decide),
    ptsToUninit_add (addr := (((((((((((((sp0 + 0x440#64) + 0xc0#64) + 8#64) + 1#64) + 4#64) + 2#64) + 1#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x3c0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_bytes_in (sp0 + 0x508#64) 1 (by sep_frame; exact Entails.rfl) fun _u508 _hu508 => ?_
  refine materialize_bytes_in (sp0 + 0x509#64) 4 (by sep_frame; exact Entails.rfl) fun _u509 _hu509 => ?_
  refine materialize_bytes_in (sp0 + 0x50d#64) 2 (by sep_frame; exact Entails.rfl) fun _u50d _hu50d => ?_
  refine materialize_bytes_in (sp0 + 0x50f#64) 1 (by sep_frame; exact Entails.rfl) fun _u50f _hu50f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22,
        x23 := dstRk, x26 := dstRk >>> 8, x27 := u.epoch, x28 := pbPtr,
        x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded sub21acAtom (shiftStatesAt pl 0x21ac#64) :=
    hcode.trans codeAtomLoaded_sub21ac
  rw [← shiftStatesAt_addr pl (id := sub21acAtom.id) 0x21ac#64 0x0000#64 0x21ac#64]
  dsimp only [sp0] at *
  have h508_rebuild :
      (ptsTo ((rb0.sp - 0x980#64) + 0x508#64) .full [dstRk.truncate 8] ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x509#64) .full (leBytes32 ((dstRk >>> 8).truncate 32)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x50d#64) .full (leBytes16 (((dstRk >>> 8) >>> 32).truncate 16)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x50f#64) .full [(((dstRk >>> 8) >>> 48).truncate 8)]) =
      ptsToU64 ((rb0.sp - 0x980#64) + 0x508#64) .full dstRk := by
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x508) (o2 := 0x509) (n1 := 1) (n2 := 4) _ _ rfl (by simp [leBytes32]),
      merge_pts_off (o1 := 0x508) (o2 := 0x50d) (n1 := 5) (n2 := 2) _ _ (by simp [leBytes32]) (by simp [leBytes16]),
      merge_pts_off (o1 := 0x508) (o2 := 0x50f) (n1 := 7) (n2 := 1) _ _ (by simp [leBytes32, leBytes16]) rfl]
    have h7 := x28_bytes7_eq (dstRk >>> 8)
    have hlsr : [dstRk.truncate 8] ++ leBytes32 ((dstRk >>> 8).truncate 32) ++
        leBytes16 (((dstRk >>> 8) >>> 32).truncate 16) ++ [(((dstRk >>> 8) >>> 48).truncate 8)] =
        leBytes64 dstRk := by
      rw [List.append_assoc [dstRk.truncate 8], List.append_assoc [dstRk.truncate 8], h7,
        lsr8_reconstruct_u64]
    rw [hlsr]; rfl
  have hpb_src48_un : ptsTo (pbPtr + 0x60#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x60#64) 0x30 := by
    simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x60#64) src48
  sym_steps to 0x0008; sym_branch hbr0
  · exfalso; rw [cmn_minus1_beq_iff] at hbr0; rw [hbr0] at hrk_ne_m1; simp at hrk_ne_m1
  · rcases hsnd : v.sendingEk with _ | epb
    · dsimp only [OptEncHeap]
      refine Reaches.mono_pre (show _ ⊢ ⌜wEnc0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hwEnc0 => ?_)
      subst hwEnc0
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        rcases hrc : v.receivingCt1 with _ | dpb
        · simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            hrc, ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
            CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
            CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
            Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
        · have hp := ae.hdec_ok; simp [hrc] at hp
          have h480 : dpb.ptsNeeded.toNat = 480 := by rw [hp]; decide
          simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hrc, h480, ae.huc,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, ae.hdk_len,
            CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, ae.hauth,
            CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi,
            Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      sym_steps to 0x006c; sym_branch _hbr_enc
      rw [shiftStatesAt_addr pl (id := sub21acAtom.id) 0x21ac#64 0x00e8#64 0x2294#64]; clear hsub
      refine reaches_rw_in (Entails.of_eq h508_rebuild) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) (BitVec.ofNat 64 capDk))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in
        (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x3e0#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in hpb_src48_un (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x10 8 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x18 0x2e0 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x2f8 0x38 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x60 0x30 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x90 0x50 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm2_err_2294 ae _ dstRk dstMk ptrDk w22 capDk pa sa vdk herr
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
        (by dsimp only [LowAuthSlots, EkSentSlots]; sep_perm)
    · dsimp only [OptEncHeap]
      simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun capEnc0 => Reaches.exists_left fun ⟨hcEnc63, hwEnc0⟩ => ?_
      have hwEnc_ne : (wEnc0 == vecNoneNicheWord) = false := by
        rw [hwEnc0]; exact beq_false_of_ne (ofNat64_ne_nicheMinus1 hcEnc63)
      rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x550#64) (m := 0x1c0) (n := 0x200) (by decide),
        ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) (m := 8) (n := 0x1f8) (by decide),
        ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) (m := 1) (n := 0x1f7) (by decide),
        ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) + 1#64) (m := 23) (n := 0x1e0) (by decide),
        ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) + 1#64) + 23#64) (m := 16) (n := 0x1d0) (by decide),
        ptsToUninit_add (addr := ((((((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) + 1#64) + 23#64) + 16#64) (m := 8) (n := 0x1c8) (by decide),
        ptsToUninit_add (addr := (((((((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) + 1#64) + 23#64) + 16#64) + 8#64) (m := 0x28) (n := 0x1a0) (by decide),
        ptsToUninit_add (addr := ((((((((rb0.sp - 0x980#64) + 0x550#64) + 0x1c0#64) + 8#64) + 1#64) + 23#64) + 16#64) + 8#64) + 0x28#64) (m := 0x190) (n := 0x10) (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x718#64) 1 (by sep_frame; exact Entails.rfl)
        fun _u718 _hu718 => ?_
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x719#64) 23 (by sep_frame; exact Entails.rfl)
        fun u719 hu719 => ?_
      set u719a := u719.take 16; set u719b := u719.drop 16
      have hu719a : u719a.length = 16 := by simp [u719a, List.length_take, hu719]
      have hu719b : u719b.length = 7 := by simp [u719b, List.length_drop, hu719]
      have hu719_eq : u719 = u719a ++ u719b := (List.take_append_drop 16 u719).symm
      conv in ptsTo ((rb0.sp - 0x980#64) + 0x719#64) _ _ => rw [hu719_eq]
      sym_steps to 0x006c; sym_branch hbr_enc
      · exfalso; rw [cmn_minus1_beq_iff] at hbr_enc; rw [hbr_enc] at hwEnc_ne; simp at hwEnc_ne
      · sym_steps to 0x00ac
        rw [shiftStatesAt_addr pl (id := sub21acAtom.id) 0x21ac#64 0x00ac#64 0x2258#64]; clear hsub
        refine reaches_rw_in (Entails.of_eq h508_rebuild) (by sep_frame; exact Entails.rfl) ?_
        have h718_merge :
            (ptsTo ((rb0.sp - 0x980#64) + 0x718#64) .full
                [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice src48 0 1).getD 0 0#8))] ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x719#64) .full
                (writeSlice (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)) 15
                  (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 0 1) ++
                  writeSlice u719b 0
                    (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 1 7)) ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x730#64) .full
                (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x740#64) .full
                (word64OfBytesLE (readSlice src48 40 8) 0)) =
            ptsTo ((rb0.sp - 0x980#64) + 0x718#64) .full src48 := by
          have hw718 :
              [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice src48 0 1).getD 0 0#8))] =
              [(readSlice src48 0 1).getD 0 0#8] := by
            have ht8 : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := fun b => by bv_omega
            rw [ht8]
          rw [hw718, leBytes128_word128_readSlice16 src48 1 (by omega),
            leBytes64_word64_readSlice8 src48 16 (by omega),
            leBytes128_word128_readSlice16 src48 24 (by omega),
            ws_split_at15 _ u719b _ (readSlice_length (by omega)) hu719b (readSlice_length (by omega))]
          change (ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x718) .full _ ∗
            ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x719) .full _ ∗
            ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x730) .full _ ∗
            ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x740) .full
              (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) = _
          rw [leBytes64_word64_readSlice8 src48 40 (by omega)]
          simp only [← sepConj_assoc]
          rw [merge_pts_off (o1 := 0x718) (o2 := 0x719) (n1 := 1) (n2 := 23) _ _ (by simp)
                (by simp [List.length_take, readSlice_length (bs := src48) (off := 1) (len := 16) (by omega),
                  readSlice_length (bs := src48) (off := 16) (len := 8) (by omega)]),
              merge_pts_off (o1 := 0x718) (o2 := 0x730) (n1 := 24) (n2 := 16) _ _
                (by simp [List.length_take, readSlice_length (bs := src48) (off := 1) (len := 16) (by omega),
                  readSlice_length (bs := src48) (off := 16) (len := 8) (by omega)])
                (readSlice_length (by omega)),
              merge_pts_off (o1 := 0x718) (o2 := 0x740) (n1 := 40) (n2 := 8) _ _
                (by simp [List.length_take, readSlice_length (bs := src48) (off := 1) (len := 16) (by omega),
                  readSlice_length (bs := src48) (off := 16) (len := 8) (by omega),
                  readSlice_length (bs := src48) (off := 24) (len := 16) (by omega)])
                (readSlice_length (by omega)),
              src48_slices_eq src48 h48]
        refine reaches_rw_in (Entails.of_eq h718_merge) (by sep_frame; exact Entails.rfl) ?_
        have h710_bnd : ((rb0.sp - 0x980#64) + 0x710#64).toNat + 0x38 ≤ 2 ^ 64 :=
          add_ofNat_bound hsp0_bnd (by decide)
        have _h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 :=
          add_ofNat_bound hsp0_bnd (by decide)
        have henc_pack :
            (ptsToU64 ((rb0.sp - 0x980#64) + 0x710#64) .full wEnc0 ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x718#64) .full src48 ∗
              ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capEnc0 (src48.take 44)) ⊢
            ProtoPolyEncoderOwn m.Block ((rb0.sp - 0x980#64) + 0x710#64) .full
              (pbToProtoPolyEncoder epb) := by
          have hrep := repack_optPolyEnc_some m.Block ((rb0.sp - 0x980#64) + 0x710#64) epb wEnc0 src48
            h710_bnd h48
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrep
          refine Entails.trans ?_ hrep
          dsimp only [OptEncHeap]
          refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (Carbon.sepExists_intro _ capEnc0)
          exact Carbon.pure_sepConj_intro_left ⟨hcEnc63, hwEnc0⟩ Entails.rfl
        refine reaches_rw_in henc_pack (by sep_frame; exact Entails.rfl) ?_
        have h3e8_un : ptsTo ((rb0.sp - 0x980#64) + 0x3e8#64) .full src48 ⊢
            |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x3e8#64) 48 := by
          simpa [h48] using ptsTo_uninit_of_full ((rb0.sp - 0x980#64) + 0x3e8#64) src48
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) (BitVec.ofNat 64 capDk))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3e0#64) wEnc0)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in h3e8_un (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hpb_src48_un (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x10 8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x18 0x2e0 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x2f8 8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 0x300 48 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x60 0x30 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x90 0x50 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
        simp only [optEncPhys, optEncSlots, hsnd] at hpa hsa hpa_fin hsa_fin
        have _hpa_enc : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa := by omega
        have _hsa_enc : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa := by omega
        have _hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
        have _hven2258 := ae.env.hpl.ven_states_from_pb 0x2258 (by decide)
        sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
          ((rb0.sp - 0x980#64) + 0x710#64) (pbToProtoPolyEncoder epb) encRes pa sa)
        have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 => Reaches.mono_pre
          (show _ ⊢ ⌜pa - deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 ∧
            sa - deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x550#64) 0x1c0 0x38 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x550#64) 0x1f8 0x28 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm2_after_enc_225c ae _ dstRk dstMk ptrDk w22 capDk epb encRes pa1 sa1 vdk
            hsnd hencPb hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by omega) (by omega) (by omega) (by omega))
          (by dsimp only [LowAuthSlots, EkSentSlots]; sep_perm)

/-! ## 2. `0x2180..0x21ac` (Original `ProtoAuthenticator` Buffer Deallocation) -/

private theorem arm2_dealloc_mk_2194 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrMk ptrDk wEnc0 w22 : BitVec 64) (capMk capDk pa sa : Nat)
    (vmk : VecProps ptrMk a.macKey capMk) (vdk : VecProps ptrDk u.dk capDk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx25 : rb.x25 = ptrMk)
    (hx27 : rb.x27 = u.epoch) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1 ≤ pa)
    (hsa : optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1 ≤ sa)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa - optEncPhys deps v.sendingEk - optDecPhys deps v.receivingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa - optEncSlots deps v.sendingEk - optDecSlots deps v.receivingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2194#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrMk a.macKey capMk ∗ IteBuf m ptrDk u.dk capDk ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have _hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22, x23 := dstRk,
        x24 := BitVec.ofNat 64 capMk, x25 := ptrMk, x27 := u.epoch, x28 := pbPtr,
        x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2198; sym_branch hcond
  · have hc0 : capMk = 0 := cbz_zero_of_lt vmk.hc63 hcond
    have hite0 : IteBuf m ptrMk a.macKey capMk = emp := by simp [IteBuf, hc0]
    rw [hite0]
    exact jump_join (arm2_stage_ek_and_enc_21ac ae _ dstRk dstMk ptrDk wEnc0 w22 capDk pa sa vdk
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; simp only [emp_sepConj]; sep_perm)
  · have hcmk_ne : capMk ≠ 0 := cbz_ne_zero hcond
    have _hpmk_ne := vmk.hne
    have _hven := ae.env.hpl.ven_states_from_pb 0x21a8 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk vmk.hle (by have := vmk.hc63; omega))
      (by dsimp only [IteBuf]; sep_frame; exact Entails.rfl) ?_
    simp only [hcmk_ne, ↓reduceIte]
    sym_steps to 0x21a8
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm2_stage_ek_and_enc_21ac ae _ dstRk dstMk ptrDk wEnc0 w22 capDk pa sa vdk
        hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_perm)

theorem arm2_dealloc_auth_2180 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrRk ptrMk ptrDk wEnc0 w22 : BitVec 64)
    (capRk capMk capDk pa sa : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx25 : rb.x25 = ptrMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 capRk)
    (hx27 : rb.x27 = u.epoch) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1 ≤ pa)
    (hsa : optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1 ≤ sa)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa - optEncPhys deps v.sendingEk - optDecPhys deps v.receivingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa - optEncSlots deps v.sendingEk - optDecSlots deps v.receivingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2180#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 8 ∗
        ptsToU64 (sp0 + 0xf0#64) .full ptrRk ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have _hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22, x23 := dstRk,
        x24 := BitVec.ofNat 64 capMk, x25 := ptrMk, x26 := BitVec.ofNat 64 capRk,
        x27 := u.epoch, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2184; sym_branch hcond
  · have hc0 : capRk = 0 := cbz_zero_of_lt vrk.hc63 hcond
    have hite0 : IteBuf m ptrRk a.rootKey capRk = emp := by simp [IteBuf, hc0]
    rw [hite0]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) ptrRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_dealloc_mk_2194 ae _ dstRk dstMk ptrMk ptrDk wEnc0 w22 capMk capDk pa sa
        vmk vdk (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa hsa hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_perm)
  · have hcrk_ne : capRk ≠ 0 := cbz_ne_zero hcond
    have _hprk_ne := vrk.hne
    have _hven := ae.env.hpl.ven_states_from_pb 0x2190 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk vrk.hle (by have := vrk.hc63; omega))
      (by dsimp only [IteBuf]; sep_frame; exact Entails.rfl) ?_
    simp only [hcrk_ne, ↓reduceIte]
    sym_steps to 0x2190
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) ptrRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xe8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_dealloc_mk_2194 ae _ dstRk dstMk ptrMk ptrDk wEnc0 w22 capMk capDk pa sa
        vmk vdk hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2g
