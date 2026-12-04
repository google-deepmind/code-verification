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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 5c: `Auth` Clone & Input `uc` Deallocation (`StatesFromPbArm5c`)

Proves the `0x1080..0x1744` `ProtoAuthenticator` key-cloning (`rootKey`, `macKey`) and input `uc`
deallocation block for Arm `5` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm5c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf clonedVecBuf_empty
  clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b (open_alloc_post_in)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

section Arm5c
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

/-- Continuation at `0x1744` after `rootKey` / `macKey` cloning and input `uc` deallocation. -/
@[expose] def Arm5AuthCont (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 : MachineRegs)
    (pbPtr sretPtr w20 w23 w27 w918 d8Val : BitVec 64) (u : V1State.Unchunked.NoHeaderReceived)
    (a : ProtoAuthenticator) (pa2 sa2 : Nat) (R_rhdr : SepProp) (post : BitVec 64 → SepProp)
    (dstRk dstMk : BitVec 64) : Prop :=
  ∀ rbE : MachineRegs, CsStatesFrame rb0 rbE → rbE.sp = rb0.sp - 0x980#64 →
    rbE.x1 = BitVec.ofNat 64 a.rootKey.length → rbE.x19 = sretPtr → rbE.x20 = w20 →
    rbE.x23 = w23 → rbE.x25 = BitVec.ofNat 64 a.macKey.length → rbE.x26 = dstRk →
    rbE.x27 = w27 → rbE.x29 = (rb0.sp - 0x980#64) + 0x920#64 → rbE.simd.v8.truncate 64 = d8Val →
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1744#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x28 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe0#64) .full u.epoch ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x10 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x810 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗
        m.Heap pa2 sa2) post

private theorem arm5_free_in_1708 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrRk ptrMk dstRk dstMk w20 w23 w27 w918 d8Val : BitVec 64)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (capRk capMk pa2 sa2 : Nat)
    (R_rhdr : SepProp) {post : BitVec 64 → SepProp} (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64) (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w20)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w23)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w27) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : Arm5AuthCont deps rb0 pbPtr sretPtr w20 w23 w27 w918 d8Val u a pa2 sa2 R_rhdr post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1708#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToU64 (sp0 + 0xe8#64) .full dstRk ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗
        m.Heap pa2 sa2) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsn_dl : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hv7 := hpl.ven_states_from_pb 0x1718 (by decide); have _hv8 := hpl.ven_states_from_pb 0x1730 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  suffices h1720 : ∀ rb3 : MachineRegs, CsStatesFrame rb0 rb3 → rb3.sp = sp0 →
      rb3.x1 = BitVec.ofNat 64 a.rootKey.length → rb3.x19 = sretPtr → rb3.x20 = w20 →
      rb3.x21 = BitVec.ofNat 64 capMk → rb3.x22 = ptrMk → rb3.x23 = w23 →
      rb3.x25 = BitVec.ofNat 64 a.macKey.length → rb3.x27 = w27 → rb3.x29 = sp0 + 0x920#64 →
      rb3.simd.v8.truncate 64 = d8Val →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1720#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
          ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToU64 (sp0 + 0xe8#64) .full dstRk ∗
          ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
          (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
          ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ R_rhdr ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post by
    have hrb : rb =
        { rb with
          sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := w20,
          x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23, x24 := BitVec.ofNat 64 capRk,
          x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w27, x29 := sp0 + 0x920#64 } := by
      cases rb; dsimp only [sp0] at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
      subst hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x1708; sym_branch hbr_rk2
    · simp only [cbz_zero_of_lt hcrk63 hbr_rk2, ↓reduceIte, emp_sepConj]
      exact jump_join (h1720 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8) (by sep_perm)
    · have hcrk_nz := cbz_ne_zero hbr_rk2; simp only [hcrk_nz, ↓reduceIte]; sym_steps to 0x1718
      sym_call (dealloc_no_refund_ok deps ptrRk capRk pa2 sa2)
      have hcs_c := ‹CalleeSavedPreserved _ _›
      have hcs3 := csStatesFrame_after_call hcsF hcs_c; sym_steps to 0x1720
      exact jump_join (h1720 _ (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hcs_c.d8_eq.trans hd8)) (by sep_perm)
  intro rb3 hcs3 hsp3 hx1_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx25_3 hx27_3 hx29_3 hd8_3
  suffices h1738 : ∀ rb4 : MachineRegs, CsStatesFrame rb0 rb4 → rb4.sp = sp0 →
      rb4.x1 = BitVec.ofNat 64 a.rootKey.length → rb4.x19 = sretPtr → rb4.x20 = w20 →
      rb4.x23 = w23 → rb4.x25 = BitVec.ofNat 64 a.macKey.length → rb4.x27 = w27 →
      rb4.x29 = sp0 + 0x920#64 → rb4.simd.v8.truncate 64 = d8Val →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1738#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
          ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToU64 (sp0 + 0xe8#64) .full dstRk ∗
          ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
          ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ R_rhdr ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post by
    have hrb3 : rb3 =
        { rb3 with
          sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := w20,
          x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23,
          x25 := BitVec.ofNat 64 a.macKey.length, x27 := w27, x29 := sp0 + 0x920#64 } := by
      cases rb3; dsimp only [sp0] at hsp3 hx1_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx25_3 hx27_3 hx29_3 ⊢
      subst hsp3 hx1_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx25_3 hx27_3; rw [hx29_3]
    conv in regsOwn _ => rw [hrb3]
    sym_steps to 0x1720; sym_branch hbr_mk2
    · simp only [cbz_zero_of_lt hcmk63 hbr_mk2, ↓reduceIte, emp_sepConj]
      exact jump_join (h1738 _ (csStatesFrame_step hcs3 _) rfl rfl rfl rfl rfl rfl rfl rfl hd8_3) (by sep_perm)
    · have hcmk_nz := cbz_ne_zero hbr_mk2; simp only [hcmk_nz, ↓reduceIte]; sym_steps to 0x1730
      sym_call (dealloc_no_refund_ok deps ptrMk capMk pa2 sa2)
      have hcs_c := ‹CalleeSavedPreserved _ _›
      have hcs4 := csStatesFrame_after_call hcs3 hcs_c; sym_steps to 0x1738
      exact jump_join (h1738 _ (csStatesFrame_step hcs4 _) rfl rfl rfl rfl rfl rfl rfl rfl
        (hcs_c.d8_eq.trans hd8_3)) (by sep_perm)
  intro rb4 hcs4 hsp4 hx1_4 hx19_4 hx20_4 hx23_4 hx25_4 hx27_4 hx29_4 hd8_4
  have hrb4 : rb4 =
      { rb4 with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := w20,
        x23 := w23, x25 := BitVec.ofNat 64 a.macKey.length, x27 := w27, x29 := sp0 + 0x920#64 } := by
    cases rb4; dsimp only [sp0] at hsp4 hx1_4 hx19_4 hx20_4 hx23_4 hx25_4 hx27_4 hx29_4 ⊢
    subst hsp4 hx1_4 hx19_4 hx20_4 hx23_4 hx25_4 hx27_4; rw [hx29_4]
  conv in regsOwn _ => rw [hrb4]
  sym_steps to 0x1740; sym_branch hbr_n1
  · exact False.elim (ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hbr_n1))
  · refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xe8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (hk _ (csStatesFrame_step hcs4 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_4)
      (by dsimp only [sp0]; sep_perm)

private theorem arm5_alloc_mk_16e0 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrRk ptrMk dstRk w20 w23 w27 w918 d8Val : BitVec 64)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail pa1 sa1 : Nat)
    (R_rhdr : SepProp) {post : BitVec 64 → SepProp} (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ) (hmk_ne : a.macKey.length ≠ 0)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64) (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : mallocPhysCost a.macKey.length ≤ pa1) (hsa1 : mallocSlotsCost a.macKey.length ≤ sa1)
    (hpa_eq : pa1 - mallocPhysCost a.macKey.length = physAvail - inlineAuthPhysCost a)
    (hsa_eq : sa1 - mallocSlotsCost a.macKey.length = slotsAvail - inlineAuthSlotsCost a)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = BitVec.ofNat 64 a.macKey.length) (hx1 : rb.x1 = 1#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = w20) (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w23) (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w27) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : ∀ dstMk, Arm5AuthCont deps rb0 pbPtr sretPtr w20 w23 w27 w918 d8Val u a
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x16e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToUninit (sp0 + 0xb0#64) 8 ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToU64 (sp0 + 0xe8#64) .full dstRk ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hb0_bnd : (sp0 + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hv5 := hpl.ven_states_from_pb 0x16e0 (by decide); have _hv6 := hpl.ven_states_from_pb 0x16f4 (by decide)
  have hcmk_ne : capMk ≠ 0 := by omega
  have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
  have hx0_max : (BitVec.ofNat 64 a.macKey.length).toNat ≤ MAX_MALLOC_REQ := by rw [hx0_nat]; exact hmk_max
  have hpa1_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa1
  have hsa1_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa1
  have hrb : rb =
      { rb with
        sp := sp0, x0 := BitVec.ofNat 64 a.macKey.length, x1 := 1#64, x19 := sretPtr, x20 := w20,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23, x24 := BitVec.ofNat 64 capRk,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w27, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.alloc_ok pa1 sa1)
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_after_call hcsF hcs_a; have hd8_1 := hcs_a.d8_eq.trans hd8
  refine open_alloc_post_in (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
    (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢; sym_steps to 0x16e4; rw [← hdst_eq]; sym_branch hbr_oom
  · exact False.elim (hdst_ne (eq_of_beq hbr_oom))
  · have hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x16f4; sym_call (deps.memcpy_ok .full a.macKey)
    have hcs_m := ‹CalleeSavedPreserved _ _›
    have hcs2 := csStatesFrame_after_call hcs1 hcs_m; sym_steps to 0x1708
    refine reaches_rw_in (clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63)
      (by sep_frame; exact Entails.rfl) ?_
    rw [hpa_eq, hsa_eq]
    exact jump_join (arm5_free_in_1708 deps rb0 _ pbPtr sretPtr ptrRk ptrMk dstRk dstMk w20 w23 w27 w918 d8Val
      u a capRk capMk (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr
      hpl hcode hsp0_16 hsp0_bnd hrk63 hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_m.d8_eq.trans hd8_1) (hk dstMk))
      (by simp only [hcmk_ne, ↓reduceIte]; dsimp only [sp0]; sep_perm)

private theorem arm5_clone_mk_16cc (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrRk ptrMk dstRk w20 w23 w27 w918 d8Val : BitVec 64)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail pa1 sa1 : Nat)
    (R_rhdr : SepProp) {post : BitVec 64 → SepProp} (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ) (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1) (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpa_eq : pa1 - optAllocPhysCost a.macKey.length = physAvail - inlineAuthPhysCost a)
    (hsa_eq : sa1 - optAllocSlotsCost a.macKey.length = slotsAvail - inlineAuthSlotsCost a)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w20)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w23)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w27) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : ∀ dstMk, Arm5AuthCont deps rb0 pbPtr sretPtr w20 w23 w27 w918 d8Val u a
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x16cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToUninit (sp0 + 0xb0#64) 8 ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToU64 (sp0 + 0xe8#64) .full dstRk ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hb0_bnd : (sp0 + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := w20,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23, x24 := BitVec.ofNat 64 capRk,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w27, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x16d0; sym_branch hbr_mk
  · have hmk0 := cbz_zero_of_lt hmk63 hbr_mk; sym_steps to 0x1708
    refine reaches_rw_in (Entails.of_eq (show
        ptsTo (sp0 + 0xb0#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          ptsToU64 (sp0 + 0xb0#64) .full 1#64 from rfl)) (by sep_frame; exact Entails.rfl) ?_
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.sub_zero] at hpa_eq hsa_eq
    rw [hpa_eq, hsa_eq]
    exact jump_join (arm5_free_in_1708 deps rb0 _ pbPtr sretPtr ptrRk ptrMk dstRk 1#64 w20 w23 w27 w918 d8Val
      u a capRk capMk (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr
      hpl hcode hsp0_16 hsp0_bnd hrk63 hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (hk 1#64))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hcl]; dsimp only [sp0]; sep_perm)
  · have hmk_ne := cbz_ne_zero hbr_mk; have hcmk_ne : capMk ≠ 0 := by omega
    simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_eq hsa_eq
    have _hv4 := hpl.ven_states_from_pb 0x16d4 (by decide)
    sym_steps to 0x16d4; sym_call deps.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_after_call hcsF hcs_s; sym_steps to 0x16e0
    exact jump_join (arm5_alloc_mk_16e0 deps rb0 _ pbPtr sretPtr ptrRk ptrMk dstRk w20 w23 w27 w918 d8Val
      u a capRk capMk physAvail slotsAvail pa1 sa1 R_rhdr hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hmk_ne
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd hpa1 hsa1 hpa_eq hsa_eq
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hcs_s.d8_eq.trans hd8) hk) (by dsimp only [sp0]; sep_perm)

private theorem arm5_alloc_rk_1094 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrRk ptrMk w20 w23 w27 w918 d8Val : BitVec 64)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail : Nat)
    (R_rhdr : SepProp) {post : BitVec 64 → SepProp} (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64) (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hrk_ne : a.rootKey.length ≠ 0) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64) (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = BitVec.ofNat 64 a.rootKey.length) (hx1 : rb.x1 = 1#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = w20) (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w23) (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w27) (hx28 : rb.x28 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hphys_a : inlineAuthPhysCost a ≤ physAvail) (hslots_a : inlineAuthSlotsCost a ≤ slotsAvail)
    (hk : ∀ dstRk dstMk, Arm5AuthCont deps rb0 pbPtr sretPtr w20 w23 w27 w918 d8Val u a
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1094#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToUninit (sp0 + 0xb0#64) 8 ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hv2 := hpl.ven_states_from_pb 0x1094 (by decide); have _hv3 := hpl.ven_states_from_pb 0x10a8 (by decide)
  have hcrk_ne : capRk ≠ 0 := by omega
  have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
  have hx0_max : (BitVec.ofNat 64 a.rootKey.length).toNat ≤ MAX_MALLOC_REQ := by rw [hx0_nat]; exact hrk_max
  have hpa0 : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ physAvail := by
    rw [hx0_nat]; unfold inlineAuthPhysCost optAllocPhysCost at hphys_a; simp [hrk_ne] at hphys_a; omega
  have hsa0 : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ slotsAvail := by
    rw [hx0_nat]; unfold inlineAuthSlotsCost optAllocSlotsCost at hslots_a; simp [hrk_ne] at hslots_a; omega
  have hrb : rb =
      { rb with
        sp := sp0, x0 := BitVec.ofNat 64 a.rootKey.length, x1 := 1#64, x19 := sretPtr, x20 := w20,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23, x24 := BitVec.ofNat 64 capRk,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w27,
        x28 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.alloc_ok physAvail slotsAvail)
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_after_call hcsF hcs_a; have hd8_1 := hcs_a.d8_eq.trans hd8
  refine open_alloc_post_in (BitVec.ofNat 64 a.rootKey.length).toNat physAvail slotsAvail
    (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢; sym_steps to 0x1098; rw [← hdst_eq]; sym_branch hbr_oom
  · exact False.elim (hdst_ne (eq_of_beq hbr_oom))
  · have hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x10a8; sym_call (deps.memcpy_ok .full a.rootKey)
    have hcs_m := ‹CalleeSavedPreserved _ _›
    have hcs2 := csStatesFrame_after_call hcs1 hcs_m; sym_steps to 0x16cc
    refine reaches_rw_in (clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm5_clone_mk_16cc deps rb0 _ pbPtr sretPtr ptrRk ptrMk dstRk w20 w23 w27 w918 d8Val
      u a capRk capMk physAvail slotsAvail
      (physAvail - mallocPhysCost a.rootKey.length) (slotsAvail - mallocSlotsCost a.rootKey.length) R_rhdr
      hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (by unfold inlineAuthPhysCost at hphys_a; unfold optAllocPhysCost at *; simp only [hrk_ne, ↓reduceIte] at hphys_a; omega)
      (by unfold inlineAuthSlotsCost at hslots_a; unfold optAllocSlotsCost at *; simp only [hrk_ne, ↓reduceIte] at hslots_a; omega)
      (by unfold inlineAuthPhysCost; simp only [optAllocPhysCost, hrk_ne, ↓reduceIte, Nat.sub_sub])
      (by unfold inlineAuthSlotsCost; simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte, Nat.sub_sub])
      (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_m.d8_eq.trans hd8_1) (hk dstRk))
      (by simp only [hcrk_ne, ↓reduceIte]; dsimp only [sp0]; sep_perm)

theorem arm5_auth_1080 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrRk ptrMk w20 w23 w27 w918 d8Val : BitVec 64)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator) (capRk capMk physAvail slotsAvail : Nat)
    (R_rhdr : SepProp) {post : BitVec 64 → SepProp} (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64) (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ) (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64) (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w20)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w23)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w27) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hphys_a : inlineAuthPhysCost a ≤ physAvail) (hslots_a : inlineAuthSlotsCost a ≤ slotsAvail)
    (hk : ∀ dstRk dstMk, Arm5AuthCont deps rb0 pbPtr sretPtr w20 w23 w27 w918 d8Val u a
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rhdr post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1080#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0xe8#64) 0x828 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        R_rhdr ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  rw [ptsToUninit_add (addr := sp0) (m := 0xb0) (n := 0x30) (by decide),
    ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 8) (n := 0x28) (by decide),
    ptsToUninit_add (addr := sp0 + 0xe8#64) (m := 8) (n := 0x820) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xe8#64) + 8#64) (m := 8) (n := 0x818) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0xe8#64) + 8#64) + 8#64) (m := 8) (n := 0x810) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with
        sp := sp0, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr, x20 := w20,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w23, x24 := BitVec.ofNat 64 capRk,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w27, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1080; sym_branch hbr_rk
  · have hrk0 := cbz_zero_of_lt hrk63 hbr_rk; sym_steps to 0x16cc
    refine reaches_rw_in (Entails.of_eq (show
        ptsTo (sp0 + 0xe8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          ptsToU64 (sp0 + 0xe8#64) .full 1#64 from rfl)) (by sep_frame; exact Entails.rfl) ?_
    have hcl := clonedVecBuf_empty m a.rootKey hrk0
    have hp1 : optAllocPhysCost a.macKey.length ≤ physAvail := by
      unfold inlineAuthPhysCost at hphys_a; simp only [optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys_a ⊢
      exact hphys_a
    have hs1 : optAllocSlotsCost a.macKey.length ≤ slotsAvail := by
      unfold inlineAuthSlotsCost at hslots_a; simp only [optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hslots_a ⊢
      exact hslots_a
    exact jump_join (arm5_clone_mk_16cc deps rb0 _ pbPtr sretPtr ptrRk ptrMk 1#64 w20 w23 w27 w918 d8Val
      u a capRk capMk physAvail slotsAvail physAvail slotsAvail R_rhdr
      hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hp1 hs1 (by unfold inlineAuthPhysCost; simp only [optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add])
      (by unfold inlineAuthSlotsCost; simp only [optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add])
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (hk 1#64))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hcl]; dsimp only [sp0]; sep_perm)
  · have hrk_ne := cbz_ne_zero hbr_rk; have hcrk_ne : capRk ≠ 0 := by omega
    simp only [hcrk_ne, ↓reduceIte]
    have _hv1 := hpl.ven_states_from_pb 0x1088 (by decide)
    sym_steps to 0x1088; sym_call deps.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_after_call hcsF hcs_s; sym_steps to 0x1094
    exact jump_join (arm5_alloc_rk_1094 deps rb0 _ pbPtr sretPtr ptrRk ptrMk w20 w23 w27 w918 d8Val
      u a capRk capMk physAvail slotsAvail R_rhdr hpl hcode hsp0_16 hsp0_bnd hrk_max hrk_ne hmk_max
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hcs_s.d8_eq.trans hd8) hphys_a hslots_a hk) (by dsimp only [sp0]; sep_perm)

end Arm5c

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm5c
