/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 6c: Post-Clone Cleanups & `PolyDecoder::from_pb` (`StatesFromPbArm6c`)

Proves the post-clone error cleanup blocks (`0x2894`, `0x28f4`) and the `PolyDecoder::from_pb`
call seam (`0x258c..0x25b4`) for Arm `6` (`HeaderReceived`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm6c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsTo_uninit_of_full
  emp_sepConj sepConj_mono_left sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyDecoder PolynomialDecoder
  PolynomialError V1State States StatesResult spqrPolyApi spqrAuthApi pbToProtoPolyDecoder
  HEADER_SIZE ENCAPSULATION_KEY_SIZE decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyErrTagByte PolyDecoderFromPbOutOwn
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cbnz_ne_zero
  cbnz_zero_of_lt cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call spqrErrWitness_stateDecode exec_err_285c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (unpack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf reclaim_clonedVecBuf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a (u64_pair32_eq u64_u8_pad7_eq arm6_ok_25b8)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30

section Arm6c
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

private theorem ite_zero_emp {n : Nat} {P : SepProp} (h : n = 0) : (if n = 0 then emp else P) = emp := by
  subst h; rfl

/-! ## 1. Post-Clone Error Cleanups (`0x28b8`, `0x28a4`, `0x2898`, `0x2894`, `0x28f4`) -/

@[expose] def Arm6PostCloneErrStack (sp0 ptrHdr dstMk : BitVec 64) (capHdr rkLen : Nat) : SepProp :=
  ptsToUninit sp0 0x98 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
  ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗
  ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
  ptsToUninit (sp0 + 0xe8#64) 0x10 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 rkLen) ∗
  ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToUninit (sp0 + 0x918#64) 8

private theorem arm6_err_28b8 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstMk : BitVec 64)
    (capHdr rkLen : Nat) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hchdr63 : capHdr < 2 ^ 63) (hphdr_ne : ptrHdr ≠ 0#64) (_hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr rkLen ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [Arm6PostCloneErrStack]; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv2 := hpl.ven_states_from_pb 0x28c8 (by decide)
  have h98_bnd : (sp0 + 0x98#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hfin : ∀ rbE : MachineRegs, CsStatesFrame rb0 rbE → rbE.sp = sp0 → rbE.x19 = sretPtr → rbE.x25 = 0#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x285c#64)
        (ctx ∗ regsOwn rbE ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr rkLen ∗ StatesCalleeSavedSlots rb0 sp0 ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
    intro rbE hcsE hspE hx19E hx25E; dsimp only [Arm6PostCloneErrStack]
    refine reaches_bupd_in (forget_u64 (sp0 + 0x98#64) ptrHdr) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0xb0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) (BitVec.ofNat 64 capHdr)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xa0 0x10 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xb0 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xb8 0x28 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe8 0x10 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hwit := spqrErrWitness_stateDecode (BitVec.ofNat 64 rkLen) rbE.x28
    exact jump_join (exec_err_285c m rb0 rbE pbPtr sretPtr (BitVec.ofNat 64 rkLen) pb .stateDecode
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa hcode hb.hsp0 hb.hsp980 hb.hsret_bnd herr hcsE hspE hx19E hpa hsa)
      (by rw [hx25E]; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; simp only [Nat.reduceAdd, sp0]; sep_perm)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by
    cases rb; dsimp only [sp0] at hsp hx19 ⊢; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x28bc; sym_branch hbr_hdr
  · rw [ite_zero_emp (cbz_zero_of_lt hchdr63 hbr_hdr), emp_sepConj]; sym_steps to 0x285c
    exact jump_join (hfin _ (csStatesFrame_step hcsF _) rfl rfl rfl) (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_hdr, ↓reduceIte]; sym_steps to 0x28c8
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr pa sa)
    have hcs2 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x285c
    exact jump_join (hfin _ (csStatesFrame_step hcs2 _) rfl rfl rfl) (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)

private theorem arm6_err_28a4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstMk : BitVec 64)
    (a : ProtoAuthenticator) (hdr : List (BitVec 8)) (capHdr : Nat)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28a4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr a.rootKey.length ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [Arm6PostCloneErrStack]; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv1 := hpl.ven_states_from_pb 0x28b4 (by decide)
  have hb0_bnd : (sp0 + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧
    a.macKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hdmk_ne, hdmk_bnd, hmk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_ite_buf m ptrHdr hdr capHdr hhdr_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x28 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx28 ⊢; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x28a4; sym_branch hbr_mk
  · rw [ite_zero_emp (cbz_zero_of_lt hmk63 hbr_mk), emp_sepConj]
    exact jump_join (arm6_err_28b8 deps rb0 _ pbPtr sretPtr ptrHdr dstMk capHdr a.rootKey.length pb
      physAvail slotsAvail pa sa hpl hcode hb herr hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcsF _) rfl rfl hpa hsa) (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_mk, ↓reduceIte]; sym_steps to 0x28b4
    sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm6_err_28b8 deps rb0 _ pbPtr sretPtr ptrHdr dstMk capHdr a.rootKey.length pb
      physAvail slotsAvail pa sa hpl hcode hb herr hchdr63 hphdr_ne hphdr_bnd
      hcs1 rfl rfl hpa hsa) (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)

private theorem arm6_free_rk_2898 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (hdr : List (BitVec 8)) (capHdr : Nat)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (_hrk63 : a.rootKey.length < 2 ^ 63) (hdrk_ne : dstRk ≠ 0#64) (hdrk_bnd : dstRk.toNat + a.rootKey.length ≤ 2 ^ 64)
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = dstRk) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2898#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr a.rootKey.length ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit dstRk a.rootKey.length ∗ m.Block dstRk a.rootKey.length ∗
        ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x28a0 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr,
        x22 := dstRk, x28 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; dsimp only [sp0] at hsp hx1 hx19 hx22 hx28 ⊢; subst hsp hx1 hx19 hx22 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x28a0
  sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
  have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  exact jump_join (arm6_err_28a4 deps rb0 _ pbPtr sretPtr ptrHdr dstMk a hdr capHdr pb physAvail slotsAvail pa sa
    hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hcs1 rfl rfl rfl hpa hsa) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_2894 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (hdr : List (BitVec 8)) (capHdr : Nat)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = dstRk) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2894#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr a.rootKey.length ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧
    a.rootKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hdrk_ne, hdrk_bnd, hrk63⟩ => ?_)
  have hrb : rb =
      { rb with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr,
        x22 := dstRk, x28 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; dsimp only [sp0] at hsp hx1 hx19 hx22 hx28 ⊢; subst hsp hx1 hx19 hx22 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2894; sym_branch hbr_rk
  · rw [ite_zero_emp (cbz_zero_of_lt hrk63 hbr_rk), emp_sepConj]
    exact jump_join (arm6_err_28a4 deps rb0 _ pbPtr sretPtr ptrHdr dstMk a hdr capHdr pb physAvail slotsAvail pa sa
      hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_rk, ↓reduceIte]
    exact jump_join (arm6_free_rk_2898 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk a hdr capHdr pb
      physAvail slotsAvail pa sa hpl hcode hb herr hrk63 hdrk_ne hdrk_bnd hhdr_le hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_28f4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (hdr : List (BitVec 8)) (capHdr : Nat)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = dstRk)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PostCloneErrStack sp0 ptrHdr dstMk capHdr a.rootKey.length ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [Arm6PostCloneErrStack]; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧
    a.rootKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hdrk_ne, hdrk_bnd, hrk63⟩ => ?_)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := dstRk, x28 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx28 ⊢; subst hsp hx19 hx22 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x28f8; sym_branch hbr_rk
  · simp only [cbnz_ne_zero hbr_rk, ↓reduceIte]
    exact jump_join (arm6_free_rk_2898 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk a hdr capHdr pb
      physAvail slotsAvail pa sa hpl hcode hb herr hrk63 hdrk_ne hdrk_bnd hhdr_le hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)
  · rw [ite_zero_emp (cbnz_zero_of_lt hrk63 hbr_rk), emp_sepConj]; sym_steps to 0x28a4
    exact jump_join (arm6_err_28a4 deps rb0 _ pbPtr sretPtr ptrHdr dstMk a hdr capHdr pb physAvail slotsAvail pa sa
      hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [Arm6PostCloneErrStack, sp0]; sep_perm)

/-! ## 2. `PolyDecoder::from_pb` Call Seam (`0x258c..0x25b4`) -/

private theorem arm6_after_dec_25ac (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (d : PolynomialDecoder) (capHdr : Nat)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail pa3 sa3 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (hrek : v.receivingEk = some d) (hptsN : d.ptsNeeded = 0x240#32)
    (hres : PolyDecoder.fromPb (pbToProtoPolyDecoder d) = .ok res)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = dstRk) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa3)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa3) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x25ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full u.epoch ∗
        ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x670 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) res ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa3 sa3)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := dstRk,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx28 hx29 ⊢
    subst hsp hx19 hx22 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  cases res with
  | error perr =>
    dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    sym_steps to 0x25b4; sym_branch hbr_err
    refine reaches_bupd_in (forget_u64 (sp0 + 0x80#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x88#64) (BitVec.ofNat 64 u.hdr.length)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x88 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x90 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x770#64) vecNoneNicheWord) (by sep_frame; exact Entails.rfl) ?_
    have hf1 : ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte perr) ⊢ |==> ptsToUninit (sp0 + 0x778#64) 1 := by
      rw [show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsTo_uninit_of_full (sp0 + 0x778#64) [polyErrTagByte perr]
    refine reaches_bupd_in hf1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x670 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x678 1 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x679 (0x190 - 9) (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x800 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hrek, hptsN, ENCAPSULATION_KEY_SIZE, huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, hauth,
        decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hres,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm6_err_28f4 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk a u.hdr capHdr pb
      physAvail slotsAvail pa3 sa3 hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa_fin hsa_fin)
      (by dsimp only [Arm6PostCloneErrStack]; simp only [Nat.reduceAdd, sp0]; sep_perm)
  | ok dec =>
    dsimp only [PolyDecoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyDecoderOwn m.Block (sp0 + 0x770#64) dec) (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun mid376 => Reaches.exists_left fun dpad7 => ?_
    refine Reaches.mono_pre (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧
      mid376.length = 376 ∧ dpad7.length = 7⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hc0_63, hmid376, hdpad7⟩ => ?_)
    obtain ⟨hu8_eq, hwDone_tr⟩ := u64_u8_pad7_eq (sp0 + 0x8f8#64) (if dec.isComplete then 1#8 else 0#8) dpad7 hdpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq ⊢
    refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x25b4; sym_branch hbr_ok
    · exact False.elim (ofNat64_ne_nicheMinus1 hc0_63 ((cmn_minus1_beq_iff _).mp hbr_ok))
    · exact jump_join (arm6_ok_25b8 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk w918
        (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: dpad7) 0)
        pb v u a d dec capHdr cap0 mid376 physAvail slotsAvail pa3 sa3
        hpl hcode hb hhdr_le hchdr63 hphdr_ne hphdr_bnd hpb huc hhdr64 hauth hrek hptsN hres hmid376 hwDone_tr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
        (by dsimp only [sp0]; sep_perm)

theorem arm6_call_dec_258c (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk bufPts w78 w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (d : PolynomialDecoder) (capHdr capPts : Nat) (pad7 : List (BitVec 8))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (hrek : v.receivingEk = some d) (hptsN : d.ptsNeeded = 0x240#32) (hpad7 : pad7.length = 7)
    (hw78 : w78 = word64OfBytesLE ((if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) :: pad7) 0)
    (hle : (pbToProtoPolyDecoder d).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = bufPts) (hx22 : rb.x22 = dstRk)
    (hx23 : rb.x23 = BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 capPts)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 =
      word64OfBytesLE (leBytes32 (pbToProtoPolyDecoder d).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder d).polys) 0)
    (hpa2 : deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ pa2)
    (hsa2 : deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ sa2)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - deps.decPhysNeed (pbToProtoPolyDecoder d))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - deps.decSlotsNeed (pbToProtoPolyDecoder d)) :
    let sp0 := rb0.sp - 0x980#64; let dpb := pbToProtoPolyDecoder d
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x258c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full u.epoch ∗
        ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  set sp0 := rb0.sp - 0x980#64; set dpb := pbToProtoPolyDecoder d
  have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16; have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := hb.sp0_bound
  have hsn : deps.decStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x25a8 (by decide)
  have h580_bnd : (sp0 + 0x580#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have sp_at (o m1 n1 : Nat) (h : m1 + n1 ≤ 2 ^ 64 := by decide) :
      ptsToUninit (sp0 + BitVec.ofNat 64 o) (m1 + n1) =
        (ptsToUninit (sp0 + BitVec.ofNat 64 o) m1 ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m1)) n1) := by
    rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
  rw [sp_at 0x100 0x480 0x390, sp_at 0x580 8 0x388, sp_at 0x588 8 0x380, sp_at 0x590 8 0x378,
    sp_at 0x598 8 0x370, sp_at 0x5a0 8 0x368, sp_at 0x5a8 0x1c8 0x1a0, sp_at 0x770 0x190 0x10]
  simp only [Nat.reduceAdd]
  have hrb : rb =
      { rb with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := bufPts, x22 := dstRk,
        x23 := BitVec.ofNat 64 dpb.pts.length, x27 := BitVec.ofNat 64 capPts,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0, dpb] at hsp hx12 hx19 hx20 hx22 hx23 hx27 hx28 hx29 ⊢
    subst hsp hx12 hx19 hx20 hx22 hx23 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x25a8
  have hpack_dpb : (ptsToU64 (sp0 + 0x580#64) .full (BitVec.ofNat 64 capPts) ∗
      ptsToU64 (sp0 + 0x588#64) .full bufPts ∗ ptsToU64 (sp0 + 0x590#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      ptsToU64 (sp0 + 0x598#64) .full (rb.simd.v8.truncate 64) ∗ ptsToU64 (sp0 + 0x5a0#64) .full w78 ∗
      (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
        m.Block bufPts (capPts * 24))) ⊢ ProtoPolyDecoderOwn m.Block (sp0 + 0x580#64) .full dpb := by
    rw [hd8, hw78, ← u64_pair32_eq (sp0 + 0x598#64) dpb.ptsNeeded dpb.polys,
      ← (u64_u8_pad7_eq (sp0 + 0x5a0#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7).1]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨h580_bnd, hpad7⟩ ?_
    refine Entails.trans (show _ ⊢ (ptsToU64 (sp0 + 0x580#64) .full (BitVec.ofNat 64 capPts) ∗
      ptsToU64 (sp0 + 0x588#64) .full bufPts ∗ ptsToU64 (sp0 + 0x590#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
        m.Block bufPts (capPts * 24))) ∗
      ptsToU32 (sp0 + 0x598#64) .full dpb.ptsNeeded ∗ ptsToU32 (sp0 + 0x59c#64) .full dpb.polys ∗
      ptsToU8 (sp0 + 0x5a0#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (sp0 + 0x5a1#64) .full pad7 by sep_perm) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ capPts)
    refine Entails.trans ?_ (sepExists_intro _ bufPts)
    exact pure_sepConj_intro_left ⟨by omega, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl
  refine reaches_rw_in hpack_dpb (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨res, hres⟩ := polyDecoderFromPb_isOk dpb
  sym_call (deps.poly_dec_from_pb_ok (sp0 + 0x770#64) (sp0 + 0x580#64) dpb res pa2 sa2)
  have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa3 => Reaches.exists_left fun sa3 => ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜pa2 - deps.decPhysNeed dpb ≤ pa3 ∧ sa2 - deps.decSlotsNeed dpb ≤ sa3⌝ ∗ _
    by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hpa3, hsa3⟩ => ?_)
  refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x480 0x28 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x4a8 0x1c8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm6_after_dec_25ac deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk w918
    pb v u a d capHdr res physAvail slotsAvail pa3 sa3
    hpl hcode hb hhdr_le hchdr63 hphdr_ne hphdr_bnd hpb huc hhdr64 hauth hrek hptsN hres
    hcs1 rfl rfl rfl rfl rfl (by omega) (by omega)) (by dsimp only [sp0]; sep_perm)

end Arm6c

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm6c
