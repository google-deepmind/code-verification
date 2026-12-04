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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8d
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8 Part E: Inline `Authenticator` Clone (`StatesFromPbArm8e`)

Proves inline `Authenticator` clone and old-auth deallocation (`0x07ac..0x07d0`, `0x2990..0x2a1c`)
for jump-table Arm `8` (`ekReceivedCt1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right sepExists_sepConj_left
  sepExists_sepConj_right)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound ofNat64_ne_nicheMinus1 ptsTo_leBytes64_pair)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf clonedVecBuf_empty
  clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a (OptEncHeap VecProps IteBuf UcRaw UcRawProps
  forget_ucSlots Arm8AuthEnv Arm8Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8d (EncCommon arm8_at_2a20)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev AuthMidStack {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (u : V1State.Unchunked.Ct1SentEkReceived)
    (src48 : List (BitVec 8)) (wEnc : BitVec 64) (r : UcRaw) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit (sp0 + 0x80#64) 0x28 ∗ ptsToU64 (sp0 + 0xa8#64) .full u.epoch ∗
    ptsToUninit (sp0 + 0xb0#64) 0x20 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
    ptsToUninit (sp0 + 0xf8#64) 0x298 ∗ r.Slots (sp0 + 0x390#64) u ∗
    ptsToUninit (sp0 + 0x410#64) 0x1f0 ∗ ptsToU64 (sp0 + 0x600#64) .full wEnc ∗
    ptsTo (sp0 + 0x608#64) .full src48 ∗ ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗
    ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
    IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
    OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ ptsToUninit pbPtr 0x90 ∗
    ptsTo (pbPtr + 0x90#64) .full src48 ∗ ptsToUninit (pbPtr + 0xc0#64) 0x20

private theorem iteBuf_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (h0 : cap = 0) : IteBuf m ptr bs cap = emp := by
  simp [IteBuf, h0]

private theorem reclaim_ite_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (vp : VecProps ptr bs cap) (hne : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ |==> (ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  simpa [IteBuf, hne] using reclaim_ite_buf m ptr bs cap vp.hle (by have := vp.hc63; omega)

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
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => ?_
  exact hk rbAl.x0 rfl hne hbnd

section AuthClone

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled}
  {u : V1State.Unchunked.Ct1SentEkReceived} {a : ProtoAuthenticator}
  {src48 : List (BitVec 8)} {pa0 sa0 : Nat}

private theorem arm8_at_2a10 (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk wEnc : BitVec 64) (pa2 sa2 : Nat)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a10#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full (BitVec.ofNat 64 r.capCt1) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToU64 (sp0 + 0xe0#64) .full r.ptrEs ∗
        ptsToU64 (sp0 + 0xe8#64) .full r.ptrEk ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack]; let sp0 := rb0.sp - 0x980#64; have hcode := ae.env.hcode
  have h390_bnd : (sp0 + 0x390#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := ae.hrk_max; unfold MAX_MALLOC_REQ at this; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx22, hx24, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  refine reaches_bupd_in (forget_ucSlots ((rb0.sp - 0x980#64) + 0x390#64) h390_bnd u r)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x298 0x80 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x318 0x1f0 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2a1c; sym_branch hcond
  · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
  · exact jump_join (arm8_at_2a20 ae _ r hp dstRk dstMk wEnc pa2 sa2
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin) (by dsimp only [EncCommon]; sep_perm)

private theorem arm8_dealloc_mk_29fc (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk wEnc : BitVec 64) (capMk pa2 sa2 : Nat)
    (vmk : VecProps r.w4 a.macKey capMk) (hw3 : r.w3 = BitVec.ofNat 64 capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = r.w4) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x29fc#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full (BitVec.ofNat 64 r.capCt1) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToU64 (sp0 + 0xe0#64) .full r.ptrEs ∗
        ptsToU64 (sp0 + 0xe8#64) .full r.ptrEk ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        IteBuf m r.w4 a.macKey capMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h3f0_bnd : (sp0 + 0x3f0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := r.w4, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx20, hx21, hx22, hx24, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2a00; sym_branch hcond
  · rw [iteBuf_zero m r.w4 a.macKey (cbz_zero_of_lt vmk.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_at_2a10 ae _ r hp dstRk dstMk wEnc pa2 sa2 (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]; sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := vmk.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x2a0c (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.w4 a.macKey vmk hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x2a0c; sym_call (dealloc_no_refund_ok deps r.w4 capMk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_at_2a10 ae _ r hp dstRk dstMk wEnc pa2 sa2 hcs1
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]; sep_perm)

set_option maxHeartbeats 1200000 in
private theorem arm8_dealloc_rk_29cc (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk wEnc : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps r.w1 a.rootKey capRk) (vmk : VecProps r.w4 a.macKey capMk)
    (hw3 : r.w3 = BitVec.ofNat 64 capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = r.w4) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = r.w1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x29cc#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        IteBuf m r.w1 a.rootKey capRk ∗ IteBuf m r.w4 a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have h78_bnd : (sp0 + 0x78#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h398_bnd : (sp0 + 0x398#64).toNat + 0x40 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := r.w4, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := BitVec.ofNat 64 capRk,
        x25 := r.w1, x26 := BitVec.ofNat 64 r.capEs, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx20, hx21, hx22, hx23, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x29e8; sym_branch hcond
  · rw [iteBuf_zero m r.w1 a.rootKey (cbz_zero_of_lt vrk.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_dealloc_mk_29fc ae _ r hp dstRk dstMk wEnc capMk pa2 sa2 vmk hw3
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [ptsTo_leBytes64_pair, ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
  · have hc_ne : capRk ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := vrk.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x29f8 (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.w1 a.rootKey vrk hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x29f8; sym_call (dealloc_no_refund_ok deps r.w1 capRk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_dealloc_mk_29fc ae _ r hp dstRk dstMk wEnc capMk pa2 sa2 vmk hw3
        hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [ptsTo_leBytes64_pair, ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

private theorem arm8_copy_mk_29ac (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk dstMk wEnc : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps r.w1 a.rootKey capRk) (vmk : VecProps r.w4 a.macKey capMk)
    (hw3 : r.w3 = BitVec.ofNat 64 capMk)
    (hmk_ne : a.macKey.length ≠ 0) (hdst_ne : dstMk ≠ 0#64)
    (hdst_bnd : dstMk.toNat + a.macKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstMk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = r.w4)
    (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = r.w1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa2)
    (hsa2 : StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x29ac#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗ IteBuf m r.w1 a.rootKey capRk ∗
        ptsTo r.w4 .full a.macKey ∗
        ptsToUninit (r.w4 + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block r.w4 capMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length ∗ m.Heap pa2 sa2)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hmk63 : a.macKey.length < 2 ^ 63 := by have := ae.hmk_max; unfold MAX_MALLOC_REQ at this; omega
  have hmk_le := vmk.hle; have hpmk_bnd := vmk.hbnd; have hcmk_ne : capMk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x29bc (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstMk, x19 := sretPtr, x20 := r.w4,
        x21 := BitVec.ofNat 64 a.macKey.length, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := BitVec.ofNat 64 capRk, x25 := r.w1, x26 := BitVec.ofNat 64 r.capEs,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx0, hx19, hx20, hx21, hx22, hx23, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · exact False.elim (hdst_ne (eq_of_beq hcond))
  · have _hsrc_bnd : r.w4.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x29bc; sym_call (deps.memcpy_ok .full a.macKey)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x29cc
    refine reaches_rw_in (clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm8_dealloc_rk_29cc ae _ r hp dstRk dstMk wEnc capRk capMk pa2 sa2
        vrk vmk hw3 (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, IteBuf]; simp only [hcmk_ne, ↓reduceIte]; sep_perm)

set_option maxHeartbeats 1200000 in
theorem arm8_clone_mk_2990 (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk wEnc : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps r.w1 a.rootKey capRk) (vmk : VecProps r.w4 a.macKey capMk)
    (hw3 : r.w3 = BitVec.ofNat 64 capMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = r.w1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2990#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗ IteBuf m r.w1 a.rootKey capRk ∗
        IteBuf m r.w4 a.macKey capMk ∗ ClonedVecBuf m dstRk a.rootKey ∗ m.Heap pa1 sa1)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h3f8_bnd : (sp0 + 0x3f8#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw5]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := BitVec.ofNat 64 capRk, x25 := r.w1, x26 := BitVec.ofNat 64 r.capEs,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx22, hx23, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2998; sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    sym_steps to 0x29cc
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      at hpa1 hsa1 hpa_fin hsa_fin
    exact jump_join (arm8_dealloc_rk_29cc ae _ r hp dstRk 1#64 wEnc capRk capMk pa1 sa1
        vrk vmk hw3 (csStatesFrame_step hcsF _) rfl rfl rfl (by simp [hmk0]) rfl rfl rfl rfl rfl rfl
        hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw5]
          sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x90)]; sep_rw [hcl]; sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hcond
    have hmk_le := vmk.hle; have hcmk_ne : capMk ≠ 0 := by omega
    dsimp only [IteBuf]; conv in (if capMk = 0 then _ else _) => simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    have hpa_mk : mallocPhysCost a.macKey.length ≤ pa1 := by omega
    have hsa_mk : mallocSlotsCost a.macKey.length ≤ sa1 := by omega
    have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x299c (by decide)
    have _hven_al := ae.env.hpl.ven_states_from_pb 0x29a8 (by decide)
    sym_steps to 0x299c; sym_call deps.shim_ok
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x29a8
    have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
    have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa_mk
    have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa_mk
    sym_call (deps.alloc_ok pa1 sa1)
    have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
      (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    exact jump_join (arm8_copy_mk_29ac ae _ r hp dstRk dstMk wEnc capRk capMk
        (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
        vrk vmk hw3 hmk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, UcRaw.Slots, IteBuf]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw5]; sep_perm)

private theorem arm8_copy_rk_07bc (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (dstRk wEnc : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps r.w1 a.rootKey capRk) (vmk : VecProps r.w4 a.macKey capMk)
    (hw3 : r.w3 = BitVec.ofNat 64 capMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (hrk_ne : a.rootKey.length ≠ 0) (hdst_ne : dstRk ≠ 0#64)
    (hdst_bnd : dstRk.toNat + a.rootKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstRk)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = r.w1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - StatesFromPbCommon.optEncPhys deps v.sendingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - StatesFromPbCommon.optEncSlots deps v.sendingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsTo r.w1 .full a.rootKey ∗
        ptsToUninit (r.w1 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block r.w1 capRk ∗ IteBuf m r.w4 a.macKey capMk ∗
        ptsToUninit dstRk a.rootKey.length ∗ m.Block dstRk a.rootKey.length ∗ m.Heap pa1 sa1)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := ae.hrk_max; unfold MAX_MALLOC_REQ at this; omega
  have hrk_le := vrk.hle; have hprk_bnd := vrk.hbnd; have hcrk_ne : capRk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x07cc (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstRk, x19 := sretPtr, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := BitVec.ofNat 64 capRk, x25 := r.w1, x26 := BitVec.ofNat 64 r.capEs,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx0, hx19, hx22, hx23, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · exact False.elim (hdst_ne (eq_of_beq hcond))
  · have _hsrc_bnd : r.w1.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x07cc; sym_call (deps.memcpy_ok .full a.rootKey)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x2990
    refine reaches_rw_in (clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm8_clone_mk_2990 ae _ r hp dstRk wEnc capRk capMk pa1 sa1
        vrk vmk hw3 hw5 (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl
        hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [AuthMidStack, IteBuf]; simp only [hcrk_ne, ↓reduceIte]; sep_perm)

theorem arm8_alloc_rk_07ac (ae : Arm8AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 pa0 sa0)
    (rb : MachineRegs) (r : UcRaw) (hp : UcRawProps u r)
    (wEnc : BitVec 64) (capRk capMk : Nat)
    (vrk : VecProps r.w1 a.rootKey capRk) (vmk : VecProps r.w4 a.macKey capMk)
    (hw3 : r.w3 = BitVec.ofNat 64 capMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (hrk_ne : a.rootKey.length ≠ 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = r.w1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hphys : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤ pa0)
    (hslots : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤ sa0) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07ac#64)
      (ctx ∗ regsOwn rb ∗ AuthMidStack deps rb0 pbPtr sretPtr v u src48 wEnc r ∗
        ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsTo r.w1 .full a.rootKey ∗
        ptsToUninit (r.w1 + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block r.w1 capRk ∗ IteBuf m r.w4 a.macKey capMk ∗ m.Heap pa0 sa0)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [AuthMidStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x07ac (by decide)
  have _hven_al := ae.env.hpl.ven_states_from_pb 0x07b8 (by decide)
  have hpa_rk : mallocPhysCost a.rootKey.length ≤ pa0 := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys; omega
  have hsa_rk : mallocSlotsCost a.rootKey.length ≤ sa0 := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := BitVec.ofNat 64 capRk, x25 := r.w1, x26 := BitVec.ofNat 64 r.capEs,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx22, hx23, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_call deps.shim_ok
  have hcs1 := csStatesFrame_after_call hcsF ‹CalleeSavedPreserved _ _›
  sym_steps to 0x07b8
  have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
  have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ pa0 := by rw [hx0_nat]; exact hpa_rk
  have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ sa0 := by rw [hx0_nat]; exact hsa_rk
  sym_call (deps.alloc_ok pa0 sa0)
  have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
  refine open_alloc_post_in m (BitVec.ofNat 64 a.rootKey.length).toNat pa0 sa0
    (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢
  have hpa1 : optAllocPhysCost a.macKey.length + StatesFromPbCommon.optEncPhys deps v.sendingCt1 ≤
      pa0 - mallocPhysCost a.rootKey.length := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys ⊢; omega
  have hsa1 : optAllocSlotsCost a.macKey.length + StatesFromPbCommon.optEncSlots deps v.sendingCt1 ≤
      sa0 - mallocSlotsCost a.rootKey.length := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots ⊢; omega
  have hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa0 - mallocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length -
        StatesFromPbCommon.optEncPhys deps v.sendingCt1 := by
    simp only [statesFromPbPhysNeed, ae.env.hpb, StatesFromPbCommon.optInlineAuthPhys,
      ae.huc, ae.hauth, inlineAuthPhysCost, optAllocPhysCost, hrk_ne, ↓reduceIte]; omega
  have hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa0 - mallocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length -
        StatesFromPbCommon.optEncSlots deps v.sendingCt1 := by
    simp only [statesFromPbSlotsNeed, ae.env.hpb, StatesFromPbCommon.optInlineAuthSlots,
      ae.huc, ae.hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk_ne, ↓reduceIte]; omega
  exact jump_join (arm8_copy_rk_07bc ae _ r hp dstRk wEnc capRk capMk
      (pa0 - mallocPhysCost a.rootKey.length) (sa0 - mallocSlotsCost a.rootKey.length)
      vrk vmk hw3 hw5 hrk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
      rfl rfl rfl rfl rfl rfl rfl hpa1 hsa1 hpa_fin hsa_fin)
    (by dsimp only [AuthMidStack]; sep_perm)

end AuthClone

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8e
