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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1c
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 1 Part D: Inline `Authenticator` Clone (`StatesFromPbArm1d`)

Proves the inline `Authenticator` clone (`rootKey` and `macKey`) and input `ProtoAuthenticator`
deallocation (`0x04f4..0x051c`, `0x2108..0x2134`, `0x24fc..0x2524`, `0x0f60..0x0f70`) for
jump-table Arm `1` (`keysSampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm1d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right)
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
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cbnz_ne_zero cbnz_zero_of_lt jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optEncPhys optEncSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf clonedVecBuf_empty
  clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a (OptEncHeap VecProps IteBuf Arm1AuthEnv Arm1Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1c (arm1_at_0f70)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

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

abbrev MidAuthBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr pbPtr ptrEk ptrDk wEnc0 : BitVec 64)
    (capEk capDk : Nat) (src48 : List (BitVec 8))
    (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full u.epoch ∗
    ptsToUninit (sp0 + 0x80#64) 0x50 ∗
    ptsToU64 (sp0 + 0xd8#64) .full (BitVec.ofNat 64 u.dk.length) ∗
    ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
    ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capEk) ∗
    ptsToUninit (sp0 + 0x100#64) 0x4e8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
    ptsTo (sp0 + 0x5f0#64) .full src48 ∗ ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗
    ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
    ptsToUninit pbPtr 0x78 ∗ ptsTo (pbPtr + 0x78#64) .full src48 ∗
    OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗ ptsToUninit (pbPtr + 0xa8#64) 56

section AuthClone

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent}
  {a : ProtoAuthenticator} {ptrEk ptrDk : BitVec 64} {capEk capDk : Nat}
  {src48 : List (BitVec 8)} {pa0 sa0 : Nat}

private theorem arm1_dealloc_mk_2520
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrMk wEnc0 : BitVec 64) (capMk pa2 sa2 : Nat)
    (vmk : VecProps ptrMk a.macKey capMk) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = dstRk >>> 8) (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capMk) (hx24 : rb.x24 = ptrMk)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64) (hx26 : rb.x26 = dstRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : optEncPhys deps v.sendingHdr ≤ pa2)
    (hsa2 : optEncSlots deps v.sendingHdr ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2520#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrMk a.macKey capMk ∗ m.Heap pa2 sa2)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := dstRk >>> 8, x21 := BitVec.ofNat 64 capDk,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := BitVec.ofNat 64 capMk,
        x24 := ptrMk, x25 := sp0 + 0x250#64, x26 := dstRk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2520; sym_branch hcond
  · have hcmk_ne : capMk ≠ 0 := cbnz_ne_zero hcond
    have _hpmk_ne := vmk.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x0f6c (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk vmk.hle (by have := vmk.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcmk_ne, ↓reduceIte]; sym_steps to 0x0f6c
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm1_at_0f70 ae _ dstRk dstMk wEnc0 pa2 sa2
        hcs1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [IteBuf]; sep_perm)
  · simp only [cbnz_zero_of_lt vmk.hc63 hcond, ↓reduceIte, emp_sepConj]; sym_steps to 0x0f70
    exact jump_join (arm1_at_0f70 ae _ dstRk dstMk wEnc0 pa2 sa2
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [IteBuf]; sep_perm)

private theorem arm1_dealloc_rk_2504
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrRk ptrMk wEnc0 : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capMk) (hx24 : rb.x24 = ptrMk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capRk) (hx26 : rb.x26 = dstRk) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : optEncPhys deps v.sendingHdr ≤ pa2)
    (hsa2 : optEncSlots deps v.sendingHdr ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2504#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrRk a.rootKey capRk ∗
        IteBuf m ptrMk a.macKey capMk ∗ m.Heap pa2 sa2)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 capDk,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := BitVec.ofNat 64 capMk,
        x24 := ptrMk, x25 := BitVec.ofNat 64 capRk, x26 := dstRk, x27 := ptrRk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2504; sym_branch hcond
  · simp only [cbz_zero_of_lt vrk.hc63 hcond, ↓reduceIte, emp_sepConj]; sym_steps to 0x2520
    exact jump_join (arm1_dealloc_mk_2520 ae _ dstRk dstMk ptrMk wEnc0 capMk pa2 sa2 vmk
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; sep_perm)
  · have hcrk_ne : capRk ≠ 0 := cbz_ne_zero hcond
    have _hprk_ne := vrk.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x2514 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk vrk.hle (by have := vrk.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcrk_ne, ↓reduceIte]; sym_steps to 0x2514
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa2 sa2)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x2520
    exact jump_join (arm1_dealloc_mk_2520 ae _ dstRk dstMk ptrMk wEnc0 capMk pa2 sa2 vmk
        (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; sep_perm)

private theorem arm1_copy_mk_2120
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrRk ptrMk wEnc0 : BitVec 64) (capRk capMk pa2 sa2 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hmk_ne : a.macKey.length ≠ 0) (hdst_ne : dstMk ≠ 0#64)
    (hdst_bnd : dstMk.toNat + a.macKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstMk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 a.macKey.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capMk) (hx24 : rb.x24 = ptrMk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capRk) (hx26 : rb.x26 = dstRk) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : optEncPhys deps v.sendingHdr ≤ pa2)
    (hsa2 : optEncSlots deps v.sendingHdr ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2120#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        IteBuf m ptrRk a.rootKey capRk ∗ ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗
        m.Block ptrMk capMk ∗ ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length ∗
        m.Heap pa2 sa2)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hmk_le := vmk.hle; have hpmk_bnd := vmk.hbnd
  have hcmk_ne : capMk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x2130 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstMk, x19 := sretPtr, x20 := BitVec.ofNat 64 a.macKey.length,
        x21 := BitVec.ofNat 64 capDk, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := BitVec.ofNat 64 capMk, x24 := ptrMk, x25 := BitVec.ofNat 64 capRk,
        x26 := dstRk, x27 := ptrRk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2120; sym_branch hcond
  · exact False.elim (hdst_ne (eq_of_beq hcond))
  · have _hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x2130; sym_call (deps.memcpy_ok .full a.macKey)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x2504
    have hcl := clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63
    refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_dealloc_rk_2504 ae _ dstRk dstMk ptrRk ptrMk wEnc0 capRk capMk pa2 sa2
        vrk vmk (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa2 hsa2 hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; simp only [hcmk_ne, ↓reduceIte]; sep_perm)

/-- Clones `a.macKey` (`0x2108..0x2134` / `0x24fc..0x2504`) and deallocates input `auth`. -/
theorem arm1_clone_mk_2108
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk ptrRk ptrMk wEnc0 : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 capMk) (hx24 : rb.x24 = ptrMk)
    (hx25 : rb.x25 = BitVec.ofNat 64 capRk) (hx26 : rb.x26 = dstRk) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingHdr ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingHdr ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2108#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗ m.Heap pa1 sa1)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 capDk,
        x22 := BitVec.ofNat 64 a.rootKey.length, x23 := BitVec.ofNat 64 capMk,
        x24 := ptrMk, x25 := BitVec.ofNat 64 capRk, x26 := dstRk, x27 := ptrRk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x210c; sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    sym_steps to 0x2504
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      at hpa1 hsa1 hpa_fin hsa_fin
    exact jump_join (arm1_dealloc_rk_2504 ae _ dstRk 1#64 ptrRk ptrMk wEnc0 capRk capMk pa1 sa1
        vrk vmk (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x78)]; sep_rw [hcl]; sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hcond
    have hmk_le := vmk.hle; have hcmk_ne : capMk ≠ 0 := by omega
    simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    have hpa_mk : mallocPhysCost a.macKey.length ≤ pa1 := by omega
    have hsa_mk : mallocSlotsCost a.macKey.length ≤ sa1 := by omega
    have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x2110 (by decide)
    have _hven_al := ae.env.hpl.ven_states_from_pb 0x211c (by decide)
    sym_steps to 0x2110; sym_call deps.shim_ok
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x211c
    have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
    have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa_mk
    have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa_mk
    sym_call (deps.alloc_ok pa1 sa1)
    have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
      (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    exact jump_join (arm1_copy_mk_2120 ae _ dstRk dstMk ptrRk ptrMk wEnc0 capRk capMk
        (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
        vrk vmk hmk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by omega) (by omega) hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; sep_perm)

private theorem arm1_copy_rk_0504
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk ptrRk ptrMk wEnc0 : BitVec 64) (capRk capMk pa1 sa1 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hrk_ne : a.rootKey.length ≠ 0) (hdst_ne : dstRk ≠ 0#64)
    (hdst_bnd : dstRk.toNat + a.rootKey.length ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = dstRk)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 a.rootKey.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk) (hx23 : rb.x23 = BitVec.ofNat 64 capMk)
    (hx24 : rb.x24 = ptrMk) (hx25 : rb.x25 = BitVec.ofNat 64 capRk) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingHdr ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingHdr ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0504#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block ptrRk capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ptsToUninit dstRk a.rootKey.length ∗ m.Block dstRk a.rootKey.length ∗ m.Heap pa1 sa1)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hrk_le := vrk.hle; have hprk_bnd := vrk.hbnd
  have hcrk_ne : capRk ≠ 0 := by omega
  have _hven_mc := ae.env.hpl.ven_states_from_pb 0x0518 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstRk, x19 := sretPtr, x20 := BitVec.ofNat 64 a.rootKey.length,
        x21 := BitVec.ofNat 64 capDk, x23 := BitVec.ofNat 64 capMk, x24 := ptrMk,
        x25 := BitVec.ofNat 64 capRk, x27 := ptrRk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx0 hx19 hx20 hx21 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx19, hx20, hx21, hx23, hx24, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x0504; sym_branch hcond
  · exact False.elim (hdst_ne (eq_of_beq hcond))
  · have _hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x0518; sym_call (deps.memcpy_ok .full a.rootKey)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x2108
    have hcl := clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63
    refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_clone_mk_2108 ae _ dstRk ptrRk ptrMk wEnc0 capRk capMk pa1 sa1
        vrk vmk (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [MidAuthBase, IteBuf]; simp only [hcrk_ne, ↓reduceIte]; sep_perm)

/-- Allocates and clones non-empty `a.rootKey` (`0x04f4..0x051c -> 0x2108`). -/
theorem arm1_alloc_rk_04f4
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (ptrRk ptrMk wEnc0 : BitVec 64) (capRk capMk : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hrk_ne : a.rootKey.length ≠ 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 a.rootKey.length)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk) (hx23 : rb.x23 = BitVec.ofNat 64 capMk)
    (hx24 : rb.x24 = ptrMk) (hx25 : rb.x25 = BitVec.ofNat 64 capRk) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hphys : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys deps v.sendingHdr ≤ pa0)
    (hslots : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots deps v.sendingHdr ≤ sa0) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x04f4#64)
      (ctx ∗ regsOwn rb ∗
        MidAuthBase m rb0 sretPtr pbPtr ptrEk ptrDk wEnc0 capEk capDk src48 v u a
          (statesSubStackNeed deps) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗
        m.Block ptrRk capRk ∗ IteBuf m ptrMk a.macKey capMk ∗ m.Heap pa0 sa0)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [MidAuthBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x04f4 (by decide)
  have _hven_al := ae.env.hpl.ven_states_from_pb 0x0500 (by decide)
  have hpa_rk : mallocPhysCost a.rootKey.length ≤ pa0 := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys; omega
  have hsa_rk : mallocSlotsCost a.rootKey.length ≤ sa0 := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 a.rootKey.length,
        x21 := BitVec.ofNat 64 capDk, x23 := BitVec.ofNat 64 capMk, x24 := ptrMk,
        x25 := BitVec.ofNat 64 capRk, x27 := ptrRk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    dsimp only [sp0] at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_call deps.shim_ok
  have hcs1 := csStatesFrame_after_call hcsF ‹CalleeSavedPreserved _ _›
  sym_steps to 0x0500
  have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
  have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ pa0 := by rw [hx0_nat]; exact hpa_rk
  have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ sa0 := by rw [hx0_nat]; exact hsa_rk
  sym_call (deps.alloc_ok pa0 sa0)
  have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
  refine open_alloc_post_in m (BitVec.ofNat 64 a.rootKey.length).toNat pa0 sa0
    (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢
  have hpa1 : optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingHdr ≤
      pa0 - mallocPhysCost a.rootKey.length := by
    simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys ⊢; omega
  have hsa1 : optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingHdr ≤
      sa0 - mallocSlotsCost a.rootKey.length := by
    simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots ⊢; omega
  have hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa0 - mallocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length -
        optEncPhys deps v.sendingHdr := by
    simp only [statesFromPbPhysNeed, ae.env.hpb, optInlineAuthPhys,
      ae.huc, ae.hauth, inlineAuthPhysCost, optAllocPhysCost, hrk_ne, ↓reduceIte]; omega
  have hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa0 - mallocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length -
        optEncSlots deps v.sendingHdr := by
    simp only [statesFromPbSlotsNeed, ae.env.hpb, optInlineAuthSlots,
      ae.huc, ae.hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk_ne, ↓reduceIte]; omega
  exact jump_join (arm1_copy_rk_0504 ae _ dstRk ptrRk ptrMk wEnc0 capRk capMk
      (pa0 - mallocPhysCost a.rootKey.length) (sa0 - mallocSlotsCost a.rootKey.length)
      vrk vmk hrk_ne hdst_ne hdst_bnd hcs2 rfl hdst_eq.symm
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa1 hsa1 hpa_fin hsa_fin)
    (by dsimp only [MidAuthBase, IteBuf]; sep_perm)

end AuthClone

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm1d
