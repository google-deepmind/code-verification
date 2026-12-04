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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 6d: `Auth` Clone & Input Deallocation (`StatesFromPbArm6d`)

Proves the `ProtoAuthenticator` clone (`rootKey`, `macKey`) and input `auth` buffer deallocation
blocks (`0x0eac..0x2580`) for Arm `6` (`HeaderReceived`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm6d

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
  StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf clonedVecBuf_empty
  clonedVecBuf_nonempty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b (open_alloc_post_in)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem ite_zero_emp {n : Nat} {P : SepProp} (h : n = 0) : (if n = 0 then emp else P) = emp := by
  subst h; rfl

theorem bfi_lsr8_reconstruct (w : BitVec 64) :
    (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then (w >>> 8) <<< 8
     else BitVec.zeroExtend 64 (w.truncate 32) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
       ((w >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = w := by
  have hfalse : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
  rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) = 0x00ffffffffffffff#64 := rfl
  rw [hmask,
    show ~~~(0x00ffffffffffffff#64 <<< 8) = BitVec.setWidth 64 (BitVec.allOnes 8) from rfl,
    show (0x00ffffffffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 56) from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi64, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32]
  · have h56 : i - 8 < 56 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [h8, h56, hadd]; omega

section Arm6d
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

@[expose] def Arm6AuthStack (sp0 ptrHdr dstMk epoch : BitVec 64) (hdrLen capHdr rkLen : Nat) : SepProp :=
  ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full epoch ∗
  ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 hdrLen) ∗
  ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
  ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗
  ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
  ptsToUninit (sp0 + 0xe8#64) 0x10 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 rkLen) ∗
  ptsToUninit (sp0 + 0x100#64) 0x810

private abbrev Arm6PreMkStack (sp0 ptrHdr epoch : BitVec 64) (hdrLen capHdr rkLen : Nat) : SepProp :=
  ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full epoch ∗
  ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 hdrLen) ∗
  ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
  ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToUninit (sp0 + 0xb0#64) 8 ∗
  ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
  ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
  ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 rkLen) ∗
  ptsToUninit (sp0 + 0x100#64) 0x810

@[expose] def Arm6AuthCont (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 : MachineRegs)
    (pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr pa2 sa2 : Nat) (R_rest : SepProp) (post : BitVec 64 → SepProp)
    (dstRk dstMk : BitVec 64) : Prop :=
  ∀ rbE : MachineRegs, CsStatesFrame rb0 rbE → rbE.sp = rb0.sp - 0x980#64 →
    rbE.x1 = BitVec.ofNat 64 a.rootKey.length → rbE.x12 = w78 → rbE.x19 = sretPtr →
    rbE.x20 = w60 → rbE.x22 = BitVec.zeroExtend 64 (dstRk.truncate 32) → rbE.x23 = w68 →
    rbE.x24 = dstRk >>> 8 → rbE.x27 = w58 → rbE.x28 = BitVec.ofNat 64 a.macKey.length →
    rbE.x29 = (rb0.sp - 0x980#64) + 0x920#64 → rbE.simd.v8.truncate 64 = d8Val →
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2580#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        Arm6AuthStack (rb0.sp - 0x980#64) ptrHdr dstMk u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full dstRk ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post

private theorem arm6_post_auth_2570 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr dstRk dstMk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr pa2 sa2 : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx23 : rb.x23 = w68) (hx24 : rb.x24 = dstRk >>> 8) (hx25 : rb.x25 = dstRk)
    (hx27 : rb.x27 = w58) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr pa2 sa2 R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2570#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6AuthStack sp0 ptrHdr dstMk u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 (sp0 + 0x918#64) .full dstRk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post := by
  dsimp only [Arm6AuthStack, Arm6AuthCont] at hk ⊢; set sp0 := rb0.sp - 0x980#64
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := w60, x23 := w68,
        x24 := dstRk >>> 8, x25 := dstRk, x27 := w58,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx12 hx19 hx20 hx23 hx24 hx25 hx27 hx28 hx29 ⊢
    subst hsp hx12 hx19 hx20 hx23 hx24 hx25 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2578; sym_branch hbr_n1
  · exact False.elim (ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hbr_n1))
  · sym_steps to 0x2580
    exact jump_join (hk _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl
      (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]) rfl rfl rfl rfl rfl hd8)
      (by dsimp only [Arm6AuthStack, sp0]; sep_perm)

private theorem arm6_free_mk_2550 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrMk dstRk dstMk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capMk pa2 sa2 : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w68)
    (hx25 : rb.x25 = dstRk) (hx27 : rb.x27 = w58) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr pa2 sa2 R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2550#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6AuthStack sp0 ptrHdr dstMk u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 (sp0 + 0x918#64) .full dstRk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x2568 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := w60, x21 := BitVec.ofNat 64 capMk,
        x22 := ptrMk, x23 := w68, x25 := dstRk, x27 := w58,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx12 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 hx29 ⊢
    subst hsp hx12 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2554; sym_branch hbr_mk2
  · rw [ite_zero_emp (cbz_zero_of_lt hcmk63 hbr_mk2), emp_sepConj]
    exact jump_join (arm6_post_auth_2570 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk w58 w60 w68 w78 d8Val
      u a capHdr pa2 sa2 R_rest hcode hsp0_16 hsp0_bnd hrk63
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 hk) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_mk2, ↓reduceIte]; sym_steps to 0x2568
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa2 sa2)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) hcs_c
    sym_steps to 0x2570
    exact jump_join (arm6_post_auth_2570 deps rb0 _ pbPtr sretPtr ptrHdr dstRk dstMk w58 w60 w68 w78 d8Val
      u a capHdr pa2 sa2 R_rest hcode hsp0_16 hsp0_bnd hrk63
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_c.d8_eq.trans hd8) hk)
      (by dsimp only [sp0]; sep_perm)

private theorem arm6_free_in_2530 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk dstMk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capRk capMk pa2 sa2 : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w68)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr pa2 sa2 R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2530#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6AuthStack sp0 ptrHdr dstMk u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 (sp0 + 0x918#64) .full dstRk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x2548 (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := w60, x21 := BitVec.ofNat 64 capMk,
        x22 := ptrMk, x23 := w68, x24 := BitVec.ofNat 64 capRk, x26 := ptrRk, x27 := w58,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2534; sym_branch hbr_rk2
  · rw [ite_zero_emp (cbz_zero_of_lt hcrk63 hbr_rk2), emp_sepConj]
    exact jump_join (arm6_free_mk_2550 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk dstRk dstMk w58 w60 w68 w78 d8Val
      u a capHdr capMk pa2 sa2 R_rest hpl hcode hsp0_16 hsp0_bnd hrk63 hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 hk) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_rk2, ↓reduceIte]; sym_steps to 0x2548
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa2 sa2)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) hcs_c
    sym_steps to 0x2550
    exact jump_join (arm6_free_mk_2550 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk dstRk dstMk w58 w60 w68 w78 d8Val
      u a capHdr capMk pa2 sa2 R_rest hpl hcode hsp0_16 hsp0_bnd hrk63 hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_c.d8_eq.trans hd8) hk)
      (by dsimp only [sp0]; sep_perm)

private theorem arm6_alloc_mk_2158 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capRk capMk physAvail slotsAvail pa1 sa1 : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ) (hmk_ne : a.macKey.length ≠ 0)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : mallocPhysCost a.macKey.length ≤ pa1) (hsa1 : mallocSlotsCost a.macKey.length ≤ sa1)
    (hpa_eq : pa1 - mallocPhysCost a.macKey.length = physAvail - inlineAuthPhysCost a)
    (hsa_eq : sa1 - mallocSlotsCost a.macKey.length = slotsAvail - inlineAuthSlotsCost a)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = BitVec.ofNat 64 a.macKey.length) (hx1 : rb.x1 = 1#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = w60) (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w68) (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = w78)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : ∀ dstMk, Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PreMkStack sp0 ptrHdr u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 (sp0 + 0x918#64) .full dstRk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        ptsTo ptrMk .full a.macKey ∗
        ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1) post := by
  dsimp only [Arm6PreMkStack]; set sp0 := rb0.sp - 0x980#64
  have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hb0_bnd : (sp0 + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hv5 := hpl.ven_states_from_pb 0x2158 (by decide); have _hv6 := hpl.ven_states_from_pb 0x216c (by decide)
  have hcmk_ne : capMk ≠ 0 := by omega
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hx0_nat : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := Nat.mod_eq_of_lt (by omega)
  have hmk_max_bv : (BitVec.ofNat 64 a.macKey.length).toNat ≤ MAX_MALLOC_REQ := by rw [hx0_nat]; exact hmk_max
  have hpa1_bv : mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ pa1 := by rw [hx0_nat]; exact hpa1
  have hsa1_bv : mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat ≤ sa1 := by rw [hx0_nat]; exact hsa1
  have hrb : rb =
      { rb with
        sp := sp0, x0 := BitVec.ofNat 64 a.macKey.length, x1 := 1#64, x19 := sretPtr, x20 := w60,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w68, x24 := BitVec.ofNat 64 capRk,
        x25 := w78, x26 := ptrRk, x27 := w58, x28 := BitVec.ofNat 64 a.macKey.length,
        x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.alloc_ok pa1 sa1)
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_call hcsF hcs_a; have hd8_1 := hcs_a.d8_eq.trans hd8
  refine open_alloc_post_in (BitVec.ofNat 64 a.macKey.length).toNat pa1 sa1
    (by sep_frame; exact Entails.rfl) fun dstMk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢; sym_steps to 0x215c; rw [← hdst_eq]; sym_branch hbr_oom
  · exact False.elim (hdst_ne (eq_of_beq hbr_oom))
  · have hsrc_bnd : ptrMk.toNat + a.macKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x216c; sym_call (deps.memcpy_ok .full a.macKey)
    have hcs_m := ‹CalleeSavedPreserved _ _›
    have hcs2 := csStatesFrame_call (csStatesFrame_step hcs1 _) hcs_m; sym_steps to 0x2530
    refine reaches_merge_uninit_in (sp0 + 0xe8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (clonedVecBuf_nonempty m dstMk a.macKey hmk_ne hdst_ne hdst_bnd hmk63)
      (by sep_frame; exact Entails.rfl) ?_
    rw [hpa_eq, hsa_eq]
    exact jump_join (arm6_free_in_2530 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk dstMk w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest
      hpl hcode hsp0_16 hsp0_bnd hrk63 hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_m.d8_eq.trans hd8_1) (hk dstMk))
      (by simp only [hcmk_ne, ↓reduceIte, Nat.reduceAdd]; dsimp only [Arm6AuthStack, sp0]; sep_perm)

private theorem arm6_clone_mk_2144 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capRk capMk physAvail slotsAvail pa1 sa1 : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk63 : a.rootKey.length < 2 ^ 63) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1) (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpa_eq : pa1 - optAllocPhysCost a.macKey.length = physAvail - inlineAuthPhysCost a)
    (hsa_eq : sa1 - optAllocSlotsCost a.macKey.length = slotsAvail - inlineAuthSlotsCost a)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w68)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58)
    (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hk : ∀ dstMk, Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2144#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm6PreMkStack sp0 ptrHdr u.epoch u.hdr.length capHdr a.rootKey.length ∗
        ptsToU64 (sp0 + 0x918#64) .full dstRk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1) post := by
  dsimp only [Arm6PreMkStack]; set sp0 := rb0.sp - 0x980#64
  have hmk63 : a.macKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hmk_max; omega
  have hb0_bnd : (sp0 + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x12 := w78, x19 := sretPtr, x20 := w60, x21 := BitVec.ofNat 64 capMk,
        x22 := ptrMk, x23 := w68, x24 := BitVec.ofNat 64 capRk, x26 := ptrRk, x27 := w58,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2144; sym_branch hbr_mk
  · have hmk0 := cbz_zero_of_lt hmk63 hbr_mk; sym_steps to 0x2530
    refine reaches_rw_in (Entails.of_eq (show
        ptsTo (sp0 + 0xb0#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          ptsToU64 (sp0 + 0xb0#64) .full 1#64 from rfl)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xe8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hcl := clonedVecBuf_empty m a.macKey hmk0
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk0, ↓reduceIte, Nat.sub_zero] at hpa_eq hsa_eq
    rw [hpa_eq, hsa_eq]
    exact jump_join (arm6_free_in_2530 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk 1#64 w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest
      hpl hcode hsp0_16 hsp0_bnd hrk63 hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (hk 1#64))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hcl]; simp only [Nat.reduceAdd]; dsimp only [Arm6AuthStack, sp0]; sep_perm)
  · have hmk_ne := cbz_ne_zero hbr_mk; have hcmk_ne : capMk ≠ 0 := by omega
    simp only [hcmk_ne, ↓reduceIte]
    simp only [optAllocPhysCost, optAllocSlotsCost, hmk_ne, ↓reduceIte] at hpa1 hsa1 hpa_eq hsa_eq
    have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hv4 := hpl.ven_states_from_pb 0x214c (by decide)
    sym_steps to 0x214c; sym_call deps.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) hcs_s; sym_steps to 0x2158
    exact jump_join (arm6_alloc_mk_2158 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk physAvail slotsAvail pa1 sa1 R_rest hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hmk_ne
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd hpa1 hsa1 hpa_eq hsa_eq
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hcs_s.d8_eq.trans hd8) hk) (by dsimp only [Arm6PreMkStack, sp0]; sep_perm)

private theorem arm6_alloc_rk_0ed4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capRk capMk physAvail slotsAvail : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hrk_ne : a.rootKey.length ≠ 0) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = BitVec.ofNat 64 a.rootKey.length) (hx1 : rb.x1 = 1#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = w60) (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w68) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = ptrRk)
    (hx27 : rb.x27 = w58) (hx28 : rb.x28 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hphys_a : inlineAuthPhysCost a ≤ physAvail) (hslots_a : inlineAuthSlotsCost a ≤ slotsAvail)
    (hk : ∀ dstRk dstMk, Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0ed4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full u.epoch ∗
        ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToUninit (sp0 + 0xb0#64) 8 ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToU64 (sp0 + 0xf0#64) .full w78 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ptsTo ptrRk .full a.rootKey ∗
        ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have _hv2 := hpl.ven_states_from_pb 0x0ed4 (by decide); have _hv3 := hpl.ven_states_from_pb 0x0ee8 (by decide)
  have hcrk_ne : capRk ≠ 0 := by omega
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have hx0_nat : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := Nat.mod_eq_of_lt (by omega)
  have hrk_max_bv : (BitVec.ofNat 64 a.rootKey.length).toNat ≤ MAX_MALLOC_REQ := by rw [hx0_nat]; exact hrk_max
  have hpa0 : mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ physAvail := by
    rw [hx0_nat]; unfold inlineAuthPhysCost optAllocPhysCost at hphys_a; simp [hrk_ne] at hphys_a; omega
  have hsa0 : mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat ≤ slotsAvail := by
    rw [hx0_nat]; unfold inlineAuthSlotsCost optAllocSlotsCost at hslots_a; simp [hrk_ne] at hslots_a; omega
  have hrb : rb =
      { rb with
        sp := sp0, x0 := BitVec.ofNat 64 a.rootKey.length, x1 := 1#64, x19 := sretPtr, x20 := w60,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w68, x24 := BitVec.ofNat 64 capRk,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := ptrRk, x27 := w58,
        x28 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_call (deps.alloc_ok physAvail slotsAvail)
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_call hcsF hcs_a; have hd8_1 := hcs_a.d8_eq.trans hd8
  refine open_alloc_post_in (BitVec.ofNat 64 a.rootKey.length).toNat physAvail slotsAvail
    (by sep_frame; exact Entails.rfl) fun dstRk hdst_eq hdst_ne hdst_bnd => ?_
  rw [hx0_nat] at hdst_bnd ⊢; sym_steps to 0x0ed8; rw [← hdst_eq]; sym_branch hbr_oom
  · exact False.elim (hdst_ne (eq_of_beq hbr_oom))
  · have hsrc_bnd : ptrRk.toNat + a.rootKey.length ≤ 2 ^ 64 := by omega
    sym_steps to 0x0ee8; sym_call (deps.memcpy_ok .full a.rootKey)
    have hcs_m := ‹CalleeSavedPreserved _ _›
    have hcs2 := csStatesFrame_call (csStatesFrame_step hcs1 _) hcs_m; sym_steps to 0x2144
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) w78) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (clonedVecBuf_nonempty m dstRk a.rootKey hrk_ne hdst_ne hdst_bnd hrk63)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm6_clone_mk_2144 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk dstRk w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk physAvail slotsAvail
      (physAvail - mallocPhysCost a.rootKey.length) (slotsAvail - mallocSlotsCost a.rootKey.length) R_rest
      hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (by unfold inlineAuthPhysCost at hphys_a; simp only [optAllocPhysCost, hrk_ne, ↓reduceIte] at hphys_a ⊢; omega)
      (by unfold inlineAuthSlotsCost at hslots_a; simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte] at hslots_a ⊢; omega)
      (by unfold inlineAuthPhysCost; simp only [optAllocPhysCost, hrk_ne, ↓reduceIte, Nat.sub_sub])
      (by unfold inlineAuthSlotsCost; simp only [optAllocSlotsCost, hrk_ne, ↓reduceIte, Nat.sub_sub])
      (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs_m.d8_eq.trans hd8_1) (hk dstRk))
      (by simp only [hcrk_ne, ↓reduceIte]; dsimp only [Arm6PreMkStack, sp0]; sep_perm)

theorem arm6_auth_0eac (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 w78 d8Val : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (capHdr capRk capMk physAvail slotsAvail : Nat) (R_rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx9 : rb.x9 = BitVec.ofNat 64 a.rootKey.length) (hx10 : rb.x10 = u.epoch)
    (hx12 : rb.x12 = w78) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk) (hx23 : rb.x23 = w68)
    (hx24 : rb.x24 = BitVec.ofNat 64 capRk) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) (hd8 : rb.simd.v8.truncate 64 = d8Val)
    (hphys_a : inlineAuthPhysCost a ≤ physAvail) (hslots_a : inlineAuthSlotsCost a ≤ slotsAvail)
    (hk : ∀ dstRk dstMk, Arm6AuthCont deps rb0 pbPtr sretPtr ptrHdr w58 w60 w68 w78 d8Val u a capHdr
      (physAvail - inlineAuthPhysCost a) (slotsAvail - inlineAuthSlotsCost a) R_rest post dstRk dstMk) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0eac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x88 ∗ ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 0x880 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        R_rest ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail) post := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
  have h80_bnd : (sp0 + 0x80#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h98_bnd : (sp0 + 0x98#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have sp_at (o m1 n1 : Nat) (h : m1 + n1 ≤ 2 ^ 64 := by decide) :
      ptsToUninit (sp0 + BitVec.ofNat 64 o) (m1 + n1) =
        (ptsToUninit (sp0 + BitVec.ofNat 64 o) m1 ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m1)) n1) := by
    rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsToUninit_add (addr := sp0) (m := 0x80) (n := 8) (by decide),
    sp_at 0x90 8 0x878, sp_at 0x98 8 0x870, sp_at 0xa0 0x10 0x860, sp_at 0xb0 8 0x858,
    sp_at 0xb8 0x28 0x830, sp_at 0xe0 8 0x828, sp_at 0xe8 8 0x820, sp_at 0xf0 8 0x818,
    sp_at 0xf8 8 0x810]
  simp only [Nat.reduceAdd]
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x9 := BitVec.ofNat 64 a.rootKey.length,
        x10 := u.epoch, x12 := w78, x19 := sretPtr, x20 := w60, x21 := BitVec.ofNat 64 capMk,
        x22 := ptrMk, x23 := w68, x24 := BitVec.ofNat 64 capRk, x25 := BitVec.ofNat 64 a.macKey.length,
        x26 := ptrRk, x27 := w58, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx9 hx10 hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx0 hx1 hx9 hx10 hx12 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x0ebc; sym_branch hbr_rk
  · have hrk0 := cbz_zero_of_lt hrk63 hbr_rk; sym_steps to 0x2144
    refine reaches_rw_in (Entails.of_eq (show
        ptsTo (sp0 + 0x918#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          ptsToU64 (sp0 + 0x918#64) .full 1#64 from rfl)) (by sep_frame; exact Entails.rfl) ?_
    have hcl := clonedVecBuf_empty m a.rootKey hrk0
    have hp1 : optAllocPhysCost a.macKey.length ≤ physAvail := by
      unfold inlineAuthPhysCost at hphys_a; simp only [optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys_a ⊢
      exact hphys_a
    have hs1 : optAllocSlotsCost a.macKey.length ≤ slotsAvail := by
      unfold inlineAuthSlotsCost at hslots_a; simp only [optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hslots_a ⊢
      exact hslots_a
    exact jump_join (arm6_clone_mk_2144 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk 1#64 w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk physAvail slotsAvail physAvail slotsAvail R_rest
      hpl hcode hsp0_16 hsp0_bnd hrk63 hmk_max hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      hp1 hs1 (by unfold inlineAuthPhysCost; simp only [optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add])
      (by unfold inlineAuthSlotsCost; simp only [optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add])
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (hk 1#64))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hcl]; dsimp only [Arm6PreMkStack, sp0]; sep_perm)
  · have hrk_ne := cbz_ne_zero hbr_rk; have hcrk_ne : capRk ≠ 0 := by omega
    simp only [hcrk_ne, ↓reduceIte]
    have hsn_al : deps.allocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hv1 := hpl.ven_states_from_pb 0x0ec8 (by decide)
    sym_steps to 0x0ec8; sym_call deps.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) hcs_s; sym_steps to 0x0ed4
    exact jump_join (arm6_alloc_rk_0ed4 deps rb0 _ pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 w78 d8Val
      u a capHdr capRk capMk physAvail slotsAvail R_rest hpl hcode hsp0_16 hsp0_bnd hrk_max hrk_ne hmk_max
      hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hcs_s.d8_eq.trans hd8) hphys_a hslots_a hk) (by dsimp only [sp0]; sep_perm)

end Arm6d

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm6d
