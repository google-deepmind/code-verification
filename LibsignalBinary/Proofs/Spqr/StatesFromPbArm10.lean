/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm10b
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 10: `Ct2Sampled` (`StatesFromPbArm10`)

Proves jump-table Arm `10` (`0x0638`, `Some(InnerState::Ct2Sampled(v))`, 185 arm-local insns) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm10

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word ChunkedCt2SampledPBOwn
  OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in open_byteVec_in forget_u64 forget_optNiche_none
  reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds ClonedVecBuf
  clonedVecBuf_empty clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a (sub0638Atom codeAtomLoaded_sub0638
  u64_reassemble_0680 OptEncHeap unpack_optPolyEncPB Arm10Env Arm10AuthEnv VecProps Arm10Goal
  IteBuf MidBase arm10_err_07e8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm10b (arm10_at_15d0)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem rk_inner_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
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

private theorem open_alloc_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rbAl : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (req physAvail slotsAvail : Nat)
    (hperm : P ⊢
      (⌜rbAl.x0 ≠ 0#64 ∧ rbAl.x0.toNat % 16 = 0 ∧
          rbAl.x0.toNat + req ≤ USER_VA_LIMIT ∧
          rbAl.x0.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit rbAl.x0 req ∗ m.Block rbAl.x0 req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R)
    (hk : ∀ dst : BitVec 64, dst = rbAl.x0 → dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rbAl ∗
          (ptsToUninit dst req ∗ m.Block dst req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => ?_
  exact hk rbAl.x0 rfl hne hbnd

private theorem arm10_dealloc_mk_15b8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrMk w22 : BitVec 64) (capMk pa2 sa2 : Nat)
    (vmk : VecProps ptrMk a.macKey capMk) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = u.epoch) (hx22 : rb.x22 = w22) (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x15b8#64)
      (ctx ∗ regsOwn rb ∗ MidBase m rb0 sretPtr pbPtr dstRk w22 src48 v a (statesSubStackNeed deps) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := u.epoch, x22 := w22,
        x25 := BitVec.ofNat 64 capMk, x27 := BitVec.ofNat 64 a.rootKey.length,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x15bc; sym_branch hcond
  · simp only [cbz_zero_of_lt vmk.hc63 hcond, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) ptrMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xf8#64) 8 0x810 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm10_at_15d0 ae _ dstRk dstMk w22 pa2 sa2
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidBase]; sep_perm)
  · have hcmk_ne : capMk ≠ 0 := cbz_ne_zero hcond
    have _hpmk_ne := vmk.hne
    have _hven := ae.env.hpl.ven_states_from_pb 0x15cc (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk vmk.hle (by have := vmk.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcmk_ne, ↓reduceIte]; sym_steps to 0x15cc
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) ptrMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xf8#64) 8 0x810 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm10_at_15d0 ae _ dstRk dstMk w22 pa2 sa2
        hcs1 rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidBase]; sep_perm)

private theorem arm10_dealloc_rk_15a0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrRk ptrMk w22 : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = ptrRk) (hx21 : rb.x21 = u.epoch) (hx22 : rb.x22 = w22)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x15a0#64)
      (ctx ∗ regsOwn rb ∗ MidBase m rb0 sretPtr pbPtr dstRk w22 src48 v a (statesSubStackNeed deps) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ IteBuf m ptrRk a.rootKey capRk ∗
        IteBuf m ptrMk a.macKey capMk ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := ptrRk, x21 := u.epoch, x22 := w22,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 capMk,
        x26 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x15a4; sym_branch hcond
  · simp only [cbz_zero_of_lt vrk.hc63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm10_dealloc_mk_15b8 ae _ dstRk dstMk ptrMk w22 capMk pa2 sa2 vmk
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; sep_perm)
  · have hcrk_ne : capRk ≠ 0 := cbz_ne_zero hcond
    have _hprk_ne := vrk.hne
    have _hven := ae.env.hpl.ven_states_from_pb 0x15b4 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk vrk.hle (by have := vrk.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcrk_ne, ↓reduceIte]; sym_steps to 0x15b4
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm10_dealloc_mk_15b8 ae _ dstRk dstMk ptrMk w22 capMk pa2 sa2 vmk
        hcs1 rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; sep_perm)

private theorem arm10_copy_mk_1514 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrRk ptrMk w22 : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hmk_ne : a.macKey.length ≠ 0) (hdst_ne : dstMk ≠ 0#64)
    (hdst_bnd : dstMk.toNat + a.macKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstMk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ptrRk) (hx21 : rb.x21 = u.epoch)
    (hx22 : rb.x22 = w22) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.macKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1514#64)
      (ctx ∗ regsOwn rb ∗ MidBase m rb0 sretPtr pbPtr dstRk w22 src48 v a (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ IteBuf m ptrRk a.rootKey capRk ∗
        ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block ptrMk capMk ∗ ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length ∗
        m.Heap pa2 sa2)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hmk_le := vmk.hle; have hpmk_bnd := vmk.hbnd
  have hcmk_ne : capMk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x1524 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstMk, x19 := sretPtr, x20 := ptrRk, x21 := u.epoch, x22 := w22,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 capMk,
        x26 := BitVec.ofNat 64 a.rootKey.length, x27 := BitVec.ofNat 64 a.macKey.length,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x1514; sym_branch hcond2
  · exact False.elim (hdst_ne (eq_of_beq hcond2))
  · have _hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x1524; sym_call (deps.memcpy_ok .full a.macKey)
    have hcs3 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x15a0
    have hcl := clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63
    refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm10_dealloc_rk_15a0 ae _ dstRk dstMk ptrRk ptrMk w22 capRk capMk
        pa2 sa2 vrk vmk (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; simp only [hcmk_ne, ↓reduceIte]; sep_perm)

private theorem arm10_clone_mk_14fc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk ptrRk ptrMk w22 : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = ptrRk) (hx21 : rb.x21 = u.epoch) (hx22 : rb.x22 = w22)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x14fc#64)
      (ctx ∗ regsOwn rb ∗ MidBase m rb0 sretPtr pbPtr dstRk w22 src48 v a (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ IteBuf m ptrRk a.rootKey capRk ∗
        IteBuf m ptrMk a.macKey capMk ∗ m.Heap pa1 sa1)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := ptrRk, x21 := u.epoch, x22 := w22,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 capMk,
        x26 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x1500; sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    sym_steps to 0x15a0
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      at hpa1 hsa1 hpa_fin hsa_fin
    exact jump_join (arm10_dealloc_rk_15a0 ae _ dstRk 1#64 ptrRk ptrMk w22 capRk capMk pa1 sa1
        vrk vmk (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x10)]; sep_rw [hcl]; sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hcond
    have hmk_le := vmk.hle; have hpmk_bnd := vmk.hbnd
    have hcmk_ne : capMk ≠ 0 := by omega
    simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    have hpa_mk : mallocPhysCost a.macKey.length ≤ pa1 := by omega
    have hsa_mk : mallocSlotsCost a.macKey.length ≤ sa1 := by omega
    have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x1504 (by decide)
    have _hven_al := ae.env.hpl.ven_states_from_pb 0x1510 (by decide)
    have _hven_mc := ae.env.hpl.ven_states_from_pb 0x1524 (by decide)
    sym_steps to 0x1504; sym_call deps.shim_ok
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1510
    have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
    have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa_mk
    have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa_mk
    sym_call (deps.alloc_ok pa1 sa1)
    have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
      (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    exact jump_join (arm10_copy_mk_1514 ae _ dstRk dstMk ptrRk ptrMk w22 capRk capMk
        (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
        vrk vmk hmk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by omega) (by omega) hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; sep_perm)

private theorem arm10_copy_rk_06a0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (dstRk ptrRk ptrMk w22 : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hrk_ne : a.rootKey.length ≠ 0) (hdst_ne : dstRk ≠ 0#64)
    (hdst_bnd : dstRk.toNat + a.rootKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstRk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ptrRk) (hx21 : rb.x21 = u.epoch)
    (hx22 : rb.x22 = w22) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt2)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt2) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x06a0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
        ptsToU32 (sp0 + 0xe8#64) .full (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32) ∗
        ptsToUninit (sp0 + 0xec#64) 4 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
        ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗ ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
        ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block ptrRk capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ptsToUninit dstRk a.rootKey.length ∗ m.Block dstRk a.rootKey.length ∗
        ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗ m.Heap pa1 sa1)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hrk_le := vrk.hle; have hprk_bnd := vrk.hbnd
  have hcrk_ne : capRk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x06b4 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstRk, x19 := sretPtr, x20 := ptrRk, x21 := u.epoch, x22 := w22,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 capMk,
        x27 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx19 hx20 hx21 hx22 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx19, hx20, hx21, hx22, hx24, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x06a0; sym_branch hcond4
  · exact False.elim (hdst_ne (eq_of_beq hcond4))
  · have _hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x06b4; sym_call (deps.memcpy_ok .full a.rootKey)
    have hcs3 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x14fc
    have hcl := clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63
    refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm10_clone_mk_14fc ae _ dstRk ptrRk ptrMk w22 capRk capMk pa1 sa1
        vrk vmk (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [MidBase, IteBuf]; simp only [hcrk_ne, ↓reduceIte]; sep_perm)

private theorem arm10_alloc_rk_0690 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {u : V1State.Unchunked.Ct2Sent}
    {a : ProtoAuthenticator} {src48 : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 physAvail slotsAvail)
    (rb : MachineRegs) (ptrRk ptrMk w22 : BitVec 64) (capRk capMk : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hrk_ne : a.rootKey.length ≠ 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ptrRk) (hx21 : rb.x21 = u.epoch)
    (hx22 : rb.x22 = w22) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capMk)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hphys : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤ physAvail)
    (hslots : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤ slotsAvail) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0690#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
        ptsToU32 (sp0 + 0xe8#64) .full (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32) ∗
        ptsToUninit (sp0 + 0xec#64) 4 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
        ptsToU64 (sp0 + 0xf8#64) .full ptrMk ∗ ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
        ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block ptrRk capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗ m.Heap physAvail slotsAvail)
      (Arm10Goal deps rb0 pbPtr sretPtr pb physAvail slotsAvail) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x0690 (by decide)
  have _hven_al := ae.env.hpl.ven_states_from_pb 0x069c (by decide)
  have hpa_rk : mallocPhysCost a.rootKey.length ≤ physAvail := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys; omega
  have hsa_rk : mallocSlotsCost a.rootKey.length ≤ slotsAvail := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := ptrRk, x21 := u.epoch, x22 := w22,
        x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 capMk,
        x27 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_call deps.shim_ok
  have hcs1 := csStatesFrame_after_call hcsF ‹CalleeSavedPreserved _ _›
  sym_steps to 0x069c
  have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
  have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ physAvail := by rw [hx0_nat]; exact hpa_rk
  have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ slotsAvail := by rw [hx0_nat]; exact hsa_rk
  sym_call (deps.alloc_ok physAvail slotsAvail)
  have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
  refine open_alloc_post_in m (BitVec.ofNat 64 a.rootKey.length).toNat physAvail slotsAvail
    (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢
  have hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt2 ≤
      physAvail - mallocPhysCost a.rootKey.length := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys ⊢; omega
  have hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt2 ≤
      slotsAvail - mallocSlotsCost a.rootKey.length := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots ⊢; omega
  have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
      physAvail - mallocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length -
        StatesFromPbCommon.optEncPhys deps v.sendingCt2 := by
    simp only [statesFromPbPhysNeed, ae.env.hpb, StatesFromPbCommon.optInlineAuthPhys,
      ae.huc, ae.hauth, inlineAuthPhysCost, optAllocPhysCost, hrk_ne, ↓reduceIte]; omega
  have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
      slotsAvail - mallocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length -
        StatesFromPbCommon.optEncSlots deps v.sendingCt2 := by
    simp only [statesFromPbSlotsNeed, ae.env.hpb, StatesFromPbCommon.optInlineAuthSlots,
      ae.huc, ae.hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk_ne, ↓reduceIte]; omega
  exact jump_join (arm10_copy_rk_06a0 ae _ dstRk ptrRk ptrMk w22 capRk capMk
      (physAvail - mallocPhysCost a.rootKey.length) (slotsAvail - mallocSlotsCost a.rootKey.length)
      vrk vmk hrk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa1 hsa1 hpa_fin hsa_fin)
    (by sep_perm)

/-- Jump-table Arm `10` (`0x0638`, `Some(InnerState::Ct2Sampled(v))`, 185 arm-local insns). -/
theorem exec_arm10_ct2Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct2Sampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ct2Sampled v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0638#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedCt2SampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0x78#64) 104 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have env : Arm10Env deps rb0 pbPtr sretPtr pb v physAvail slotsAvail := ⟨hpl, hcode, hb, hpb⟩
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb_base : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢
    rw [hsp, hx19, hx28, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [ChunkedCt2SampledPBOwn, sp0] at *
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine reaches_rw_in (unpack_optPolyEncPB m.Block (pbPtr + 8#64) v.sendingCt2)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun w22 => Reaches.exists_left fun src48 => Reaches.mono_pre
    (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hp10_bnd : (pbPtr + 0x10#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  dsimp only [OptUnchunkedCt2SentPBOwn]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail48 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x40#64).toNat + 0x38 ≤ 2 ^ 64 ∧ tail48.length = 48⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, htail48⟩ => ?_)
    have hsub : ctx ⊢ CodeAtomLoaded sub0638Atom (shiftStatesAt pl 0x0638#64) := hcode.trans codeAtomLoaded_sub0638
    clear hcode
    rw [← shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x0000#64 0x0638#64]
    sym_steps to 0x01b0
    rw [shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x01b0#64 0x07e8#64]; clear hsub
    refine reaches_bupd_in
      (forget_optNiche_none (pbPtr + 0x40#64) nicheMinus2Word tail48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x38 104 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm10_err_07e8 env _ w22 src48 herr h48 (csStatesFrame_step hr.csF _) rfl rfl rfl rfl) (by sep_perm)
  · dsimp only [UnchunkedCt2SentPBOwn, OptProtoAuthenticatorOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 0x40#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => Reaches.mono_pre
        (show _ ⊢ ⌜(pbPtr + 0x40#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _
          by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, htail40⟩ => ?_)
      have hsub : ctx ⊢ CodeAtomLoaded sub0638Atom (shiftStatesAt pl 0x0638#64) := hcode.trans codeAtomLoaded_sub0638
      clear hcode
      rw [← shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x0000#64 0x0638#64]
      sym_steps to 0x01b0
      rw [shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x01b0#64 0x07e8#64]; clear hsub
      refine reaches_bupd_in
        (forget_optNiche_none (pbPtr + 0x40#64) vecNoneNicheWord tail40 0x30 (by decide) (by omega))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 ((pbPtr + 0x40#64) + 0x30#64) u.epoch)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x30 8 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x38 104 (by decide)
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
      exact jump_join (arm10_err_07e8 env _ w22 src48 herr h48 (csStatesFrame_step hr.csF _) rfl rfl rfl rfl) (by sep_perm)
    · have hmax := hb.hmax
      simp only [StatesFromPbBase.V1StateAuthMaxOk, hpb, huc, StatesFromPbBase.OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      have ae : Arm10AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 physAvail slotsAvail :=
        ⟨env, huc, hauth, hrk_max, hmk_max, h48⟩
      have hphys := hb.hphys; have hslots := hb.hslots
      simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, hpb,
        StatesFromPbCommon.optInlineAuthPhys, StatesFromPbCommon.optInlineAuthSlots,
        huc, hauth, inlineAuthPhysCost, inlineAuthSlotsCost] at hphys hslots
      dsimp only [Defs.ProtoAuthenticatorOwn]
      refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 0x40#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _
          by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
      refine open_byteVec_in m (pbPtr + 0x40#64) a.rootKey (by sep_frame; exact Entails.rfl)
        fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
      refine open_byteVec_in m ((pbPtr + 0x40#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
        fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
      have vrk : VecProps ptrRk a.rootKey capRk := ⟨hrk_le, hcrk63, hprk_ne, hprk_bnd⟩
      have vmk : VecProps ptrMk a.macKey capMk := ⟨hmk_le, hcmk63, hpmk_ne, hpmk_bnd⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0) (m := 0xd0) (n := 0x840) (by decide)]
      rw [ptsToUninit_add (addr := sp0 + 0xd0#64) (m := 8) (n := 0x838) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0 + 0xd8#64) (m := 0x10) (n := 0x828) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0 + 0xe8#64) (m := 4) (n := 0x824) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0 + 0xec#64) (m := 4) (n := 0x820) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0 + 0xf0#64) (m := 8) (n := 0x818) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      rw [ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x810) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have _he8_bnd : (sp0 + 0xe8#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have _hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have _hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have _h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      have _hp48_bnd : (pbPtr + 0x48#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
      have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
      have hsub : ctx ⊢ CodeAtomLoaded sub0638Atom (shiftStatesAt pl 0x0638#64) := hcode.trans codeAtomLoaded_sub0638
      clear hcode
      rw [← shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x0000#64 0x0638#64]
      dsimp only [sp0] at *
      sym_steps to 0x0010; sym_branch hcond
      · exfalso
        have h1 : (BitVec.ofNat 64 capRk + 2#64).toNat = (0#64 : BitVec 64).toNat :=
          congrArg BitVec.toNat (eq_of_beq hcond)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        change ((capRk % 2 ^ 64 + 2) % 2 ^ 64) = 0 at h1
        omega
      · sym_steps to 0x0018; sym_branch hcond2
        · exfalso; exact ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hcond2)
        · dsimp only [ptsToU64] at *; sym_steps to 0x0054
          conv in regsOwn _ => rw [rk_inner_eq, u64_reassemble_0680 ptrRk]
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 8#64) (leBytes64 w22)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x40#64) (leBytes64 (BitVec.ofNat 64 capRk))) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x48#64) (leBytes64 ptrRk)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x50#64) (leBytes64 (BitVec.ofNat 64 a.rootKey.length))) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x58#64) (leBytes64 (BitVec.ofNat 64 capMk))) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x60#64) (leBytes64 ptrMk)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x68#64) (leBytes64 (BitVec.ofNat 64 a.macKey.length))) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (ptsTo_uninit_of_full (pbPtr + 0x70#64) (leBytes64 u.epoch)) (by sep_frame; exact Entails.rfl) ?_
          simp only [leBytes64_length]
          refine reaches_merge_uninit_in pbPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 8 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x10 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x18 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x20 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x28 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x30 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (pbPtr + 0x40#64) 0x38 104 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_branch hcond3
          · rw [shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x0eb8#64 0x14f0#64]; clear hsub
            have hcode := env.hcode
            have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hcond3
            sym_steps to 0x14fc
            have hcl := clonedVecBuf_empty m a.rootKey hrk0
            have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
                physAvail - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt2 := by
              simp only [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys,
                huc, hauth, inlineAuthPhysCost, optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
            have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
                slotsAvail - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt2 := by
              simp only [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots,
                huc, hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
            simp only [optAllocPhysCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys hslots
            exact jump_join (arm10_clone_mk_14fc ae _ 1#64 ptrRk ptrMk w22 capRk capMk
                physAvail slotsAvail vrk vmk (csStatesFrame_step hr.csF _)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hphys hslots hpa_fin hsa_fin)
              (by dsimp only [MidBase, IteBuf, ptsToU64, ptsToU32];
                  sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x10)]; sep_rw [hcl]; sep_perm)
          · rw [shiftStatesAt_addr pl (id := sub0638Atom.id) 0x0638#64 0x0058#64 0x0690#64]; clear hsub
            have hcode := env.hcode
            have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hcond3
            have hcrk_ne : capRk ≠ 0 := by omega
            simp only [hcrk_ne, ↓reduceIte]
            exact jump_join (arm10_alloc_rk_0690 ae _ ptrRk ptrMk w22 capRk capMk vrk vmk hrk_ne
                (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hphys hslots)
              (by dsimp only [IteBuf, ptsToU64, ptsToU32]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm10
