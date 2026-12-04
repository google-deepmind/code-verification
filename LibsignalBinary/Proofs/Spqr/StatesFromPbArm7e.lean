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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 Post-`PolyEncoder` Error Drops (`StatesFromPbArm7e`)

Proves Arm `7` (`Ct1Sampled`) post-`PolyEncoder::from_pb` cleanup continuations `0x2914..0x2984`
(`v.receivingEk = none`) and `0x2b14..0x2b28` (`PolyDecoder::from_pb = Err`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepExists_sepConj_left sepExists_sepConj_right
  ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  V1State States PolyEncoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own UnchunkedCt1SentOwn polyEncoderTag64Own_entails_polyEncoderOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap polyEncPolys extract_polySlice_from_core388
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in forget_u64
  cbz_zero_of_lt cbz_ne_zero jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (
  sp0_align16_of bupd_uninit_pts bupd_uninit_pair
  arm7ErrWitness_stateDecode arm7_err_1c08
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b (
  Arm7UcDropBuf Arm7StackUcSlots forget_slot24
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

private theorem sp0_bound_of (rb0 : MachineRegs) (hsp980 : 0x980 ≤ rb0.sp.toNat) :
    (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
  rw [BitVec.toNat_sub_of_le hbv]; have := rb0.sp.isLt
  change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega

/-! ## 1. `0x2914..0x2984 -> 0x2b24 -> 0x1c08` (`v.receivingEk = none`) -/

private theorem arm7_dealloc_2970 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrCt1 : BitVec 64) (capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2970#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x560 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x2980 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  have hst910 : (ptsToUninit (rb0.sp - 0x980#64) 0x560 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x568#64) .full ptrCt1 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0) ⊢
      |==> ptsToUninit (rb0.sp - 0x980#64) 0x910 := by
    have p2 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x568#64) 8 0x3a0 0x3a8
      (forget_u64 _ ptrCt1)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0))
    have p1 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x560#64) 8 0x3a8 0x3b0
      (forget_u64 _ (BitVec.ofNat 64 capCt1))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p2)
    exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x560 0x3b0 0x910 (Carbon.bupd_intro _) p1
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x2974
  sym_branch hbr
  · have hc0 : capCt1 = 0 := cbz_zero_of_lt hcc63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x1c08
    refine reaches_bupd_in hst910 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
      (by rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb .stateDecode
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr
        (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capCt1 ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2980
    refine reaches_bupd_in hst910 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrCt1 capCt1 pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call hcsF hcs_c
    sym_steps to 0x1c08
    refine reaches_rw_in
      (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
      (by rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb .stateDecode
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr
        (csStatesFrame_step hcs1 _) rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm7_dealloc_295c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrEs ptrCt1 : BitVec 64) (capEs capCt1 : Nat)
    (pb : V1State) (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x295c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x548 ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x558#64) 8 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x296c (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  have hf := forget_slot24 (rb0.sp - 0x980#64) 0x548 (BitVec.ofNat 64 capEs) ptrEs
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x2960
  sym_branch hbr
  · have hc0 : capEs = 0 := cbz_zero_of_lt hces63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_2970 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capEs ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x296c
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrEs capEs pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_2970 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
        rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

private theorem arm7_dealloc_2948 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2948#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x530 ∗
        ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0x540#64) 8 ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x558#64) 8 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrHdr capHdr ∗ Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x2958 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  have hf := forget_slot24 (rb0.sp - 0x980#64) 0x530 (BitVec.ofNat 64 capHdr) ptrHdr
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x294c
  sym_branch hbr
  · have hc0 : capHdr = 0 := cbz_zero_of_lt hch63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_295c deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capHdr ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2958
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_295c deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
        rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

private theorem arm7_dealloc_2934 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capMk capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = BitVec.ofNat 64 capMk)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2934#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x520 ∗
        Arm7StackUcSlots sp0 ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrMk capMk ∗ Arm7UcDropBuf m ptrHdr capHdr ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only [Arm7StackUcSlots]
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x2944 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x24 := BitVec.ofNat 64 capMk } := by
    cases rb; subst hsp hx19 hx24; rfl
  conv in regsOwn _ => rw [hrb]
  have hf : (ptsToUninit (rb0.sp - 0x980#64) 0x520 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x520#64) .full ptrMk ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x528#64) 8) ⊢
      |==> ptsToUninit (rb0.sp - 0x980#64) 0x530 := by
    have p1 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x520#64) 8 8 16
      (forget_u64 _ ptrMk)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x528#64) 8))
    exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x520 16 0x530 (Carbon.bupd_intro _) p1
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x2934
  sym_branch hbr
  · have hc0 : capMk = 0 := cbz_zero_of_lt hcmk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_2948 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2944
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_2948 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _) rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

/-- `0x2914..0x2984 -> 0x2b24 -> 0x1c08`: drops `enc`'s `16` `Poly`s at `sp0 + 0x588`, drops all `5`
`Vec<u8>`s of `uc` (`ptrRk @ +0xc8`, `capRk @ +0x28`), and exits with `.stateDecode`. -/
theorem arm7_err_2914 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (enc : PolyEncoder) (core388 : List (BitVec 8))
    (pb : V1State) (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_d : deps.deallocSN ≤ subSN) (hsub_p16 : deps.dropPoly16SN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcore : core388.length = 388)
    (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = BitVec.ofNat 64 capMk)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2914#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x28 ∗
        ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToUninit (sp0 + 0x30#64) 0x98 ∗
        ptsToU64 (sp0 + 0xc8#64) .full ptrRk ∗
        ptsToUninit (sp0 + 0xd0#64) 0x450 ∗
        ptsToU64 (sp0 + 0x520#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0x528#64) 8 ∗
        ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0x540#64) 8 ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x558#64) 8 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x18 ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗
        ptsToUninit (sp0 + 0x70c#64) 0x204 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗
        Arm7UcDropBuf m ptrRk capRk ∗ Arm7UcDropBuf m ptrMk capMk ∗ Arm7UcDropBuf m ptrHdr capHdr ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _hven_p16 := hpl.ven_states_from_pb 0x291c (by decide)
  have _hven_rk := hpl.ven_states_from_pb 0x2930 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x24 := BitVec.ofNat 64 capMk } := by
    cases rb; subst hsp hx19 hx24; rfl
  conv in regsOwn _ => rw [hrb]
  have h588_bnd : ((rb0.sp - 0x980#64) + 0x588#64).toNat + 0x184 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hext := extract_polySlice_from_core388 m.Block ((rb0.sp - 0x980#64) + 0x588#64) enc core388
    h588_bnd hcore
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hext
  refine reaches_rw_in hext (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜(polyEncPolys enc).length = 16⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun h16 => ?_)
  sym_steps to 0x291c
  sym_call (deps.drop_poly16_polys_ok ((rb0.sp - 0x980#64) + 0x588#64) (polyEncPolys enc) pa sa h16)
  have hcs_p := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_call hcsF hcs_p
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ pa1⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun hpa1 => ?_)
  sym_steps to 0x2928
  have hst_520 : (ptsToUninit (rb0.sp - 0x980#64) 0x28 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x30#64) 0x98 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0xc8#64) .full ptrRk ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 0x450) ⊢
      |==> ptsToUninit (rb0.sp - 0x980#64) 0x520 := by
    have pc8 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0xc8#64) 8 0x450 0x458
      (forget_u64 _ ptrRk)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 0x450))
    have p30 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x30#64) 0x98 0x458 0x4f0
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pc8)
    have p28 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x28#64) 8 0x4f0 0x4f8
      (forget_u64 _ (BitVec.ofNat 64 capRk))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p30)
    exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x28 0x4f8 0x520 (Carbon.bupd_intro _) p28
  have hst_570 : (ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x18 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x588#64) 0x180 ∗
      ptsToU32 ((rb0.sp - 0x980#64) + 0x708#64) .full enc.idx ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x70c#64) 0x204) ⊢
      |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0 := by
    dsimp only [ptsToU32]
    have p708 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x708#64) 4 0x204 0x208
      (bupd_uninit_pts _ (Arm64.leBytes32 enc.idx) 4 rfl)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x70c#64) 0x204))
    have p588 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x588#64) 0x180 0x208 0x388
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p708)
    exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x570#64) 0x18 0x388 0x3a0
      (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p588)
  refine reaches_bupd_in hst_520 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in hst_570 (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Arm7UcDropBuf]
  sym_branch hbr_rk
  · have hc0 : capRk = 0 := cbz_zero_of_lt hcrk63 hbr_rk
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm7_dealloc_2934 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1
        capMk capHdr capEs capCt1 pb physAvail slotsAvail physNeed slotsNeed subSN pa1 sa
        hpl hcode hsp0 hsp980 hsret hsub_d herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne
        hcc63 hpct1_ne (csStatesFrame_step hcs1 _) rfl rfl rfl (by omega) hsa)
      (by dsimp only [Arm7StackUcSlots, Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capRk ≠ 0 := cbz_ne_zero hbr_rk
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2930
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa1 sa)
    have hcs_r := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_2934 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1
        capMk capHdr capEs capCt1 pb physAvail slotsAvail physNeed slotsNeed subSN pa1 sa
        hpl hcode hsp0 hsp980 hsret hsub_d herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne
        hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcs1 hcs_r) _) rfl
        rfl rfl (by omega) hsa)
      (by dsimp only [Arm7StackUcSlots, Arm7UcDropBuf]; sep_perm)

/-! ## 2. `0x2b14..0x2b28 -> 0x1c08` (`PolyDecoder::from_pb = Err`) -/

/-- `0x2b14..0x2b28 -> 0x1c08`: calls `drop_glue<PolyEncoder>` (`sp0 + 0x580`) and
`drop_glue<Ct1Sent>` (`sp0 + 0x500`), sets `w21 := 0` (`.stateDecode`), and jumps to `0x1c08`. -/
theorem arm7_err_2b14 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : Ct1Sent (spqrAuthApi F)) (enc : PolyEncoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_pe : deps.dropPolyEncSN ≤ subSN) (hsub_ct1 : deps.dropCt1SentSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x500 ∗
        UnchunkedCt1SentOwn m.Block (sp0 + 0x500#64) .full uc ∗
        PolyEncoderTag64Own m.Block (sp0 + 0x580#64) .full enc ∗
        ptsToUninit (sp0 + 0x710#64) 0x200 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h580_bnd : ((rb0.sp - 0x980#64) + 0x580#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have _h500_bnd : ((rb0.sp - 0x980#64) + 0x500#64).toNat + 0x80 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have _hven_pe := hpl.ven_states_from_pb 0x2b18 (by decide)
  have _hven_ct := hpl.ven_states_from_pb 0x2b20 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  refine reaches_rw_in (polyEncoderTag64Own_entails_polyEncoderOwn m.Block ((rb0.sp - 0x980#64) + 0x580#64) .full enc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2b18
  sym_call (deps.drop_poly_enc_ok ((rb0.sp - 0x980#64) + 0x580#64) enc pa sa)
  have hcs_1 := ‹CalleeSavedPreserved _ _›
  have hcsF1 := csStatesFrame_call hcsF hcs_1
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ pa1⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun hpa1 => ?_)
  sym_steps to 0x2b20
  sym_call (deps.drop_ct1_sent_ok ((rb0.sp - 0x980#64) + 0x500#64) uc pa1 sa)
  have hcs_2 := ‹CalleeSavedPreserved _ _›
  have hcsF2 := csStatesFrame_call hcsF1 hcs_2
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa2 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pa1 ≤ pa2⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun hpa2 => ?_)
  have hst910 : (ptsToUninit (rb0.sp - 0x980#64) 0x500 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x500#64) 0x80 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 0x190 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x710#64) 0x200) =
      ptsToUninit (rb0.sp - 0x980#64) 0x910 := by
    have p580 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x580#64) (m := 0x190) (n := 0x200) (by decide)).symm
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at p580
    have p500 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x500#64) (m := 0x80) (n := 0x390) (by decide)).symm
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at p500
    rw [p580, p500, ← ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x500) (n := 0x410) (by decide)]
  refine reaches_rw_in (Entails.of_eq hst910) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1c08
  refine reaches_rw_in
    (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
    (by rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_frame; exact Entails.rfl) ?_
  exact jump_join
    (arm7_err_1c08 m rb0 _ pbPtr sretPtr pb .stateDecode
      physAvail slotsAvail physNeed slotsNeed subSN pa2 sa hcode hsp0 hsp980 hsret herr
      (csStatesFrame_step hcsF2 _) rfl rfl (by omega) hsa)
    (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e
