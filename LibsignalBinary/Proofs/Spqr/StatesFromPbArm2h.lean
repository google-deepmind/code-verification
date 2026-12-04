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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2g
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part H: Inline `Authenticator` Clones (`StatesFromPbArm2h`)

Proves `0x0d4c..0x2180` (inline `rootKey` and `macKey` heap clones) for jump-table Arm `2`
(`headerSent`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right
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
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 cbz_zero_of_lt cbz_ne_zero jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed optInlineAuthPhys optInlineAuthSlots optEncPhys optEncSlots optDecPhys
  optDecSlots CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf clonedVecBuf_empty
  clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (OptEncHeap OptDecHeap Arm2AuthEnv VecProps
  IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d (LowAuthSlots)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2g (arm2_dealloc_auth_2180)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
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
    (hk : ∀ dst : BitVec 64, dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn { rbAl with x0 := dst } ∗
          (ptsToUninit dst req ∗ m.Block dst req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => ?_
  have hrb : rbAl = { rbAl with x0 := rbAl.x0 } := by cases rbAl; rfl
  conv in regsOwn _ => rw [hrb]
  exact hk rbAl.x0 hne hbnd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
private theorem arm2_clone_mk_20cc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk ptrRk ptrMk ptrDk wEnc0 w22 : BitVec 64)
    (capRk capMk capDk pa1 sa1 : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx25 : rb.x25 = ptrMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 capRk) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : optAllocPhysCost a.macKey.length + optEncPhys deps v.sendingEk +
      optDecPhys deps v.receivingCt1 ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length + optEncSlots deps v.sendingEk +
      optDecSlots deps v.receivingCt1 ≤ sa1)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤
      pa1 - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingEk -
        optDecPhys deps v.receivingCt1)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤
      sa1 - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingEk -
        optDecSlots deps v.receivingCt1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x20cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0x68#64) 0x38 ∗
        ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
        ptsToU64 (sp0 + 0xc8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
        ptsToU64 (sp0 + 0xf0#64) .full ptrRk ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa1 sa1)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hmk_max := ae.hmk_max
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have _hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hsn_mc : 0 ≤ statesSubStackNeed deps := Nat.zero_le _
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22, x23 := dstRk,
        x24 := BitVec.ofNat 64 capMk, x25 := ptrMk, x26 := BitVec.ofNat 64 capRk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x20d4; sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    sym_steps to 0x2180
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x60#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x68 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      at hpa1 hsa1 hpa_fin hsa_fin
    exact jump_join (arm2_dealloc_auth_2180 ae _ dstRk 1#64 ptrRk ptrMk ptrDk wEnc0 w22
        capRk capMk capDk pa1 sa1 vrk vmk vdk (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa1 hsa1 hpa_fin hsa_fin)
      (by dsimp only [LowAuthSlots]; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x60)]; sep_rw [hcl]; sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hcond
    have hmk_le := vmk.hle; have hpmk_bnd := vmk.hbnd
    have hcmk_ne : capMk ≠ 0 := by omega
    dsimp only [IteBuf]; simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_fin hsa_fin
    have hpa_mk : mallocPhysCost a.macKey.length ≤ pa1 := by omega
    have hsa_mk : mallocSlotsCost a.macKey.length ≤ sa1 := by omega
    have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x20d8 (by decide)
    have _hven_al := ae.env.hpl.ven_states_from_pb 0x20e4 (by decide)
    have _hven_mc := ae.env.hpl.ven_states_from_pb 0x20f8 (by decide)
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x60#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x68 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_call deps.shim_ok
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x20e4
    have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
    have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa_mk
    have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa_mk
    sym_call (deps.alloc_ok pa1 sa1)
    have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
      (by sep_frame; exact Entails.rfl) fun dstMk hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    sym_steps to 0x20e8; sym_branch hcond2
    · exact False.elim (hdst_ne (eq_of_beq hcond2))
    · have _hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
      sym_steps to 0x20f8; sym_call (deps.memcpy_ok .full a.macKey)
      have hcs3 := csStatesFrame_after_call (csStatesFrame_step hcs2 _) ‹CalleeSavedPreserved _ _›
      sym_steps to 0x2180
      have hcl := clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63
      refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm2_dealloc_auth_2180 ae _ dstRk dstMk ptrRk ptrMk ptrDk wEnc0 w22
          capRk capMk capDk (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length)
          vrk vmk vdk (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega))
        (by dsimp only [LowAuthSlots, IteBuf]; simp only [hcmk_ne, ↓reduceIte]; sep_perm)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem arm2_clone_rk_0d4c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (ptrRk ptrMk ptrDk wEnc0 w22 : BitVec 64)
    (capRk capMk capDk : Nat)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ptrRk)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx25 : rb.x25 = ptrMk)
    (hx26 : rb.x26 = BitVec.ofNat 64 capRk)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length)
    (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0d4c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0x68#64) 0x38 ∗
        ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
        ptsToU64 (sp0 + 0xc8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
        ptsToU64 (sp0 + 0xf0#64) .full ptrRk ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hrk_max := ae.hrk_max
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have _hsn_alloc : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hsn_mc : 0 ≤ statesSubStackNeed deps := Nat.zero_le _
  have hphys := ae.env.hb.hphys; have hslots := ae.env.hb.hslots
  have hp_eq : statesFromPbPhysNeed deps pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
        optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1 := by
    simp [statesFromPbPhysNeed, ae.env.hpb, ae.huc, optInlineAuthPhys, ae.hauth, inlineAuthPhysCost,
      Nat.add_assoc]
  have hs_eq : statesFromPbSlotsNeed deps pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
        optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1 := by
    simp [statesFromPbSlotsNeed, ae.env.hpb, ae.huc, optInlineAuthSlots, ae.hauth, inlineAuthSlotsCost,
      Nat.add_assoc]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := ptrRk, x21 := sp0 + 0x580#64, x22 := w22,
        x24 := BitVec.ofNat 64 capMk, x25 := ptrMk, x26 := BitVec.ofNat 64 capRk,
        x27 := BitVec.ofNat 64 a.rootKey.length, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x0d4c; sym_branch hcond
  · have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hcond
    sym_steps to 0x20cc
    have hcl := clonedVecBuf_empty m a.rootKey hrk0
    exact jump_join (arm2_clone_mk_20cc ae _ 1#64 ptrRk ptrMk ptrDk wEnc0 w22
        capRk capMk capDk pa0 sa0 vrk vmk vdk (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by have h0 : optAllocPhysCost a.rootKey.length = 0 := by simp [optAllocPhysCost, hrk0]
            omega)
        (by have h0 : optAllocSlotsCost a.rootKey.length = 0 := by simp [optAllocSlotsCost, hrk0]
            omega)
        (by have h0 : optAllocPhysCost a.rootKey.length = 0 := by simp [optAllocPhysCost, hrk0]
            omega)
        (by have h0 : optAllocSlotsCost a.rootKey.length = 0 := by simp [optAllocSlotsCost, hrk0]
            omega))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x60)]; sep_rw [hcl]; sep_perm)
  · have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hcond
    have hrk_le := vrk.hle; have hprk_bnd := vrk.hbnd
    have hcrk_ne : capRk ≠ 0 := by omega
    dsimp only [IteBuf]; simp only [hcrk_ne, ↓reduceIte]
    have hpa_rk : mallocPhysCost a.rootKey.length ≤ pa0 := by
      rw [hp_eq] at hphys; simp [optAllocPhysCost, hrk_ne] at hphys; omega
    have hsa_rk : mallocSlotsCost a.rootKey.length ≤ sa0 := by
      rw [hs_eq] at hslots; simp [optAllocSlotsCost, hrk_ne] at hslots; omega
    have _hven_v2 := ae.env.hpl.ven_states_from_pb 0x0d50 (by decide)
    have _hven_al := ae.env.hpl.ven_states_from_pb 0x0d5c (by decide)
    have _hven_mc := ae.env.hpl.ven_states_from_pb 0x0d70 (by decide)
    sym_call deps.shim_ok
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x0d5c
    have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
    have _hpa_bv : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ pa0 := by rw [hx0_nat]; exact hpa_rk
    have _hsa_bv : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ sa0 := by rw [hx0_nat]; exact hsa_rk
    sym_call (deps.alloc_ok pa0 sa0)
    have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
    refine open_alloc_post_in m (BitVec.ofNat 64 a.rootKey.length).toNat pa0 sa0
      (by sep_frame; exact Entails.rfl) fun dstRk hdst_ne hdst_bnd => ?_
    rw [hx0_nat] at hdst_bnd ⊢
    sym_steps to 0x0d60; sym_branch hcond2
    · exact False.elim (hdst_ne (eq_of_beq hcond2))
    · have _hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
      sym_steps to 0x0d70; sym_call (deps.memcpy_ok .full a.rootKey)
      have hcs3 := csStatesFrame_after_call (csStatesFrame_step hcs2 _) ‹CalleeSavedPreserved _ _›
      sym_steps to 0x20cc
      have hcl := clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63
      refine reaches_rw_in hcl (by sep_frame; exact Entails.rfl) ?_
      have hprk : optAllocPhysCost a.rootKey.length = mallocPhysCost a.rootKey.length := by
        simp [optAllocPhysCost, hrk_ne]
      have hsrk : optAllocSlotsCost a.rootKey.length = mallocSlotsCost a.rootKey.length := by
        simp [optAllocSlotsCost, hrk_ne]
      exact jump_join (arm2_clone_mk_20cc ae _ dstRk ptrRk ptrMk ptrDk wEnc0 w22
          capRk capMk capDk (pa0 - mallocPhysCost a.rootKey.length) (sa0 - mallocSlotsCost a.rootKey.length)
          vrk vmk vdk (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega))
        (by dsimp only [IteBuf]; simp only [hcrk_ne, ↓reduceIte]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2h
