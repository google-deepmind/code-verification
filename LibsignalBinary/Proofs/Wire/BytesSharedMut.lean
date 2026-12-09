/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.BytesPromotableCow
import LibsignalBinary.Proofs.Wire.WireV2Defs
import ProofLib
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import GeneratedLean.VDec.WireBytesSharedVIsUniqueDecomp
import GeneratedLean.VDec.WireBytesSharedVDropDecomp
import GeneratedLean.VDec.WireBytesSharedVCloneDecomp
import GeneratedLean.VDec.WireBytesSharedVToMutDecomp
import GeneratedLean.VDec.WireBytesSharedVToVecDecomp

/-!
# `bytes_mut` Shared Vtable Function Proofs (`Wire.BytesSharedMut`)

Proves the 8 `bytes_mut::shared_v_*` contracts of `WireBytesContracts` (`LibsignalBinary`)
via ProofLib V2 (`wp_steps` / `wp_call` / `wp_tail_call` / `liftFn_abi_liveVen`):
- `shared_v_is_unique`,
- `shared_v_drop` (shared decrement and last-reference deallocation of `vec` + 40B header),
- `shared_v_clone`,
- `shared_v_to_mut` (unique zero-call conversion and shared copy-on-write),
- `shared_v_to_vec` (unique `mem::take` + `memmove` conversion and shared copy-on-write).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesSharedMut

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
  array_leBytes128_append64
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesMutSharedVtableSym sharedVIsUniqueSym sharedVDropSym
  sharedVCloneSym sharedVToMutSym sharedVToVecSym
  ldadd8RelSym ldadd8RelaxSym
  WireBytesPlacement WireBytesLoadedCtx
  bytesMutOrigCapRepr bytesMutInlineData
  VecU8HeaderOwn BytesValOwn BytesMutValOwn BytesMutSharedHeaderOwn
  sharedVIsUniqueSpec sharedVDropDecSpec sharedVDropLastSpec
  sharedVCloneSpec sharedVToMutUniqueSpec sharedVToMutSharedSpec
  sharedVToVecUniqueSpec sharedVToVecSharedSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  ptsToU64_pair_eq add_sub_cancel_off add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt writeSlice_zero_readSlice_eq bv_sub_ofNat_eq
)
open LibsignalBinary.Proofs.Wire.WireV2Defs (
  abiC abiSret fnSpecAt_of_abi liftFn_abi_liveVen
  argsMatch_c1 argsMatch_sret3
  isAligned_X64_of_mod8 ptsToU64_five_to_uninit40 ptsToUninit_split24
  entails_pure_and_left ldadd8CallSpec
)
open GeneratedLean.VDec.WireBytesSharedVIsUniqueDecomp (
  wireBytesSharedVIsUniqueMachCFG wireBytesSharedVIsUniqueHints
  wireBytesSharedVIsUniqueIR wireBytesSharedVIsUnique_decompiled
)
open GeneratedLean.VDec.WireBytesSharedVDropDecomp (
  wireBytesSharedVDropMachCFG wireBytesSharedVDropHints
  wireBytesSharedVDropIR wireBytesSharedVDrop_decompiled
)
open GeneratedLean.VDec.WireBytesSharedVCloneDecomp (
  wireBytesSharedVCloneMachCFG wireBytesSharedVCloneHints
  wireBytesSharedVCloneIR wireBytesSharedVClone_decompiled
)
open GeneratedLean.VDec.WireBytesSharedVToMutDecomp (
  wireBytesSharedVToMutMachCFG wireBytesSharedVToMutHints
  wireBytesSharedVToMutIR wireBytesSharedVToMut_decompiled
)
open GeneratedLean.VDec.WireBytesSharedVToVecDecomp (
  wireBytesSharedVToVecMachCFG wireBytesSharedVToVecHints
  wireBytesSharedVToVecIR wireBytesSharedVToVec_decompiled
)

/-! ## 1. 40-Byte `bytes_mut::Shared` Header Helpers -/

theorem shared_plus32_mod8 {sharedPtr : BitVec 64}
    (hal : sharedPtr.toNat % 8 = 0) (hbnd : sharedPtr.toNat + 40 ≤ 2 ^ 64) :
    (sharedPtr + 32#64).toNat % 8 = 0 := by
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have hlt : sharedPtr.toNat + 32 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt hlt]
  omega

theorem bytesMutSharedHeader_to_uninit40
    (addr vecCap vecPtr vecLen origRepr refCnt : BitVec 64) :
    BytesMutSharedHeaderOwn addr vecCap vecPtr vecLen origRepr refCnt ⊢
      |==> ptsToUninit addr 40 :=
  ptsToU64_five_to_uninit40 addr vecCap vecPtr vecLen origRepr refCnt

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

/-! ## 2. `shared_v_is_unique`, `shared_v_drop`, and `shared_v_clone` -/

private theorem sharedVIsUnique_liveVen {pl : LinkPlacement} :
    ∀ off ∈ wireBytesSharedVIsUniqueMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedVIsUniqueMachCFG.liveCallOffsets = [] by decide] at hoff
  cases hoff

private theorem sharedVDrop_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesSharedVDropMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedVDropMachCFG.liveCallOffsets = [0x1c, 0x3c, 0x54] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_shared_v_drop_ldadd
  · exact hpl.ven_shared_v_drop_dealloc1
  · exact hpl.ven_shared_v_drop_dealloc2

private theorem sharedVClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesSharedVCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedVCloneMachCFG.liveCallOffsets = [0x28] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl
  exact hpl.ven_shared_v_clone_ldadd

theorem shared_v_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr sharedVIsUniqueSym) ctx
      (sharedVIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  rw [hpl.sym_shared_v_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc
  refine liftFn_abi_liveVen _ wireBytesSharedVIsUniqueMachCFG wireBytesSharedVIsUniqueHints
    wireBytesSharedVIsUniqueIR spec (abiC 1 1 spec) 0 hcode sharedVIsUnique_liveVen
    wireBytesSharedVIsUnique_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVIsUniqueSpec, wireBytesSharedVIsUniqueHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedVIsUniqueSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedVIsUniqueIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hdata hrc]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hdal, hdbnd, hshal, hshbnd⟩
  subst hx0
  have _ := isAligned_X64_of_mod8 hdal
  dsimp only [ptsToU64]
  wp_steps
  wp_ret

theorem shared_v_drop_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
      (sharedVDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  rw [hpl.sym_shared_v_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesSharedVDropMachCFG wireBytesSharedVDropHints
    wireBytesSharedVDropIR spec (abiC 1 0 spec) 0 hcode (sharedVDrop_liveVen hpl)
    wireBytesSharedVDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVDropDecSpec, wireBytesSharedVDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedVDropDecSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedVDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse hrc]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hshal, hshbnd, hrc_ne⟩
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  iDestruct (hldV2) with [#hctx] as #hldC
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal32
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    rw [add_neg_one_eq_sub_one refCnt]
    wp_ret
  · exfalso; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr_ne
    exact hrc_ne hbr_ne

theorem shared_v_drop_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr vecLen origRepr : BitVec 64)
    (vecCap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc1 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block vecPtr vecCap physAvail slotsAvail freeStackNeed))
    (hdealloc2 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 40
        (physAvail + freePhysRefund vecCap) slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
      (sharedVDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr vecLen origRepr
        vecCap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_shared_v_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr vecLen origRepr
    vecCap physAvail slotsAvail freeStackNeed
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag 1#64
  let d1Spec := freeBlockBudgetSpec heap block vecPtr vecCap physAvail slotsAvail freeStackNeed
  let d2Spec := freeBlockBudgetSpec heap block sharedPtr 40
    (physAvail + freePhysRefund vecCap) slotsAvail freeStackNeed
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  have hd1V2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 d1Spec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc1
  have hd2V2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 d2Spec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc2
  refine liftFn_abi_liveVen _ wireBytesSharedVDropMachCFG wireBytesSharedVDropHints
    wireBytesSharedVDropIR spec (abiC 1 0 spec) freeStackNeed hcode (sharedVDrop_liveVen hpl)
    wireBytesSharedVDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVDropLastSpec, wireBytesSharedVDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedVDropLastSpec, BytesMutSharedHeaderOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedVDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hcap [hvec [hvlen [horig hrc]]]] [hvecu [hblk1 [hblk2 hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hsh_nz, hshal, hshbnd, hvec_nz, hcap1, hcap64⟩
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal32
  iDestruct (hldV2) with [#hctx] as #hldC
  iDestruct (hd1V2) with [#hctx] as #hd1C
  iDestruct (hd2V2) with [#hctx] as #hd2C
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal32
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_capz
  · exfalso
    simp only [beq_iff_eq] at hbr_capz
    have hz : (BitVec.ofNat 64 vecCap).toNat = 0 := by rw [hbr_capz]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at hz; omega
  wp_steps
  wp_call (abiC 3 0 d1Spec)
  · exact Nat.le_refl _
  dsimp only [abiC, d1Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hvecu hblk1 hheap]
  · iSplit; · exact ⟨rfl, hvec_nz⟩
    iFrame
  iIntros hheap'
  wp_jump
  wp_steps
  iCombine horig hrc' as h24_32
  iCombine hvlen h24_32 as h16_32
  iCombine hvec h16_32 as h8_32
  iCombine hcap h8_32 as hhdr
  iMod (ptsToU64_five_to_uninit40 a0 (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr
      (1#64 + 0xffffffffffffffff#64)) with [hhdr] as hush
  wp_tail_call (abiC 3 0 d2Spec)
  · dsimp only [abiC, d2Spec, freeBlockBudgetSpec, wireBytesSharedVDropHints]; omega
  dsimp only [abiC, d2Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblk2 hheap']
  · iSplit; · exact ⟨rfl, hsh_nz⟩
    iFrame
  iIntros %_ret hpost
  iFrame

theorem shared_v_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVCloneSym) ctx
      (sharedVCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  rw [hpl.sym_shared_v_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
    refCnt dqData
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_relax") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesSharedVCloneMachCFG wireBytesSharedVCloneHints
    wireBytesSharedVCloneIR spec (abiSret 3 spec) 0 hcode (sharedVClone_liveVen hpl)
    wireBytesSharedVClone_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVCloneSpec, wireBytesSharedVCloneHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedVCloneSpec, BytesValOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedVCloneIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hdata [hrc hsret]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdbnd, hshal, hshbnd, href63, hsret32⟩
  subst hx0 hx1 hx2 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal32
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at href_b63; simp [href_b63] at hbr63
  wp_steps
  wp_ret

/-! ## 3. `shared_v_to_mut` (Unique In-Place & Shared Copy-on-Write) -/

private def sharedVToMutDead : List Nat := [8, 9, 10, 11]

private theorem sharedVToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedVToMutMachCFG.markDeadBlocks sharedVToMutDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedVToMutMachCFG.markDeadBlocks sharedVToMutDead).liveCallOffsets =
      [0x58, 0x68, 0x7c, 0x90] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl
  · exact hpl.ven_shared_v_to_mut_shim
  · exact hpl.ven_shared_v_to_mut_alloc
  · exact hpl.ven_shared_v_to_mut_memcpy
  · exact hpl.ven_shared_v_to_mut_ldadd1

theorem shared_v_to_mut_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64)
    (off len vecCap : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
      (sharedVToMutUniqueSpec sharedPtr vecPtr ptr vecLen origRepr sretPtr off len vecCap) := by
  rw [hpl.sym_shared_v_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVToMutUniqueSpec sharedPtr vecPtr ptr vecLen origRepr sretPtr off len vecCap
  refine liftFn_abi_liveVen _
    (wireBytesSharedVToMutMachCFG.markDeadBlocks sharedVToMutDead)
    wireBytesSharedVToMutHints
    (wireBytesSharedVToMutIR.markDeadBlocks sharedVToMutDead)
    spec (abiSret 3 spec) 0 hcode (sharedVToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedVToMutDead wireBytesSharedVToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVToMutUniqueSpec, wireBytesSharedVToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedVToMutUniqueSpec, BytesMutSharedHeaderOwn, BytesMutValOwn, abiSret,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals,
    VDec.V2.abiValOfVal, List.map, wireBytesSharedVToMutIR, VDec.IR.IRFn.markDeadBlocks,
    VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hcap [hvec [hvlen [horig hrc]]]] hsret]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hptr, hoff_le, hvec_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal32
  have hge : (BitVec.ofNat 64 off).toNat ≤ (BitVec.ofNat 64 vecCap).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64]
    exact hoff_le
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  wp_branch hbr_cs
  · rw [add_sub_cancel_off vecPtr off, bv_sub_ofNat_eq hoff_le hcap64]
    wp_steps
    wp_ret
  · exfalso
    rw [add_sub_cancel_off vecPtr off] at hbr_cs
    simp only [AtomSep.conditionHolds_CS_subPState, decide_eq_false_iff_not, BitVec.le_def] at hbr_cs
    exact hbr_cs hge

theorem shared_v_to_mut_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
      (sharedVToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_shared_v_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
    dqSrc bs physAvail slotsAvail allocStackNeed
  let aSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let mSpec := memcpyUninitSpec dqSrc bs
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 aSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hmemcpyV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (abiC 3 1 mSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _
    (wireBytesSharedVToMutMachCFG.markDeadBlocks sharedVToMutDead)
    wireBytesSharedVToMutHints
    (wireBytesSharedVToMutIR.markDeadBlocks sharedVToMutDead)
    spec (abiSret 3 spec) allocStackNeed hcode (sharedVToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedVToMutDead wireBytesSharedVToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVToMutSharedSpec, wireBytesSharedVToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedVToMutSharedSpec, BytesMutValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedVToMutIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hrc [hsrc [hsret hheap]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal32
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hmemcpyV2) with [#hctx] as #hmemcpyC
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    wp_branch hbr63
    · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hn_b63; simp [hn_b63] at hbr63
    wp_steps
    wp_branch hbr_z
    · exfalso
      simp only [beq_iff_eq] at hbr_z
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
      omega
    wp_steps
    wp_call (abiC 0 0 rustNoAllocShimSpec)
    dsimp only [abiC, rustNoAllocShimSpec]
    iSplitL []
    · iPureIntro
    iIntros _
    wp_steps
    wp_call (abiC 2 1 aSpec)
    · exact Nat.le_refl _
    dsimp only [abiC, aSpec, rdlAllocSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hheap]
    · iSplit
      · rw [hn_toNat]
        exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; omega, hphys, hslots⟩
      · iFrame
    iIntros %newPtr [hnew_p [hbuf [hblk hheap']]]
    iDestruct hnew_p as %hnew_p
    rcases hnew_p with ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
    rw [hn_toNat] at hnew_va hnew_64
    wp_steps
    wp_branch hbr_null
    · exfalso; exact hnew_nz (beq_iff_eq.mp hbr_null)
    wp_steps
    wp_call (abiC 3 1 mSpec)
    dsimp only [abiC, mSpec, memcpyUninitSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hsrc hbuf]
    · iSplit
      · rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc_bnd⟩
      · iFrame
    iIntros %_mc [hdst [hsrc' _]]
    wp_steps
    wp_call ldSpec
    dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hlse hrc]
    · iSplit; · exact hal32
      iFrame
    iIntros %rv [hrv_p [hlse' hrc']]
    iDestruct hrv_p as %hrv_p; rw [hrv_p]
    wp_steps
    wp_branch hbr_eq
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr_eq
      exact hrc_ne hbr_eq
    wp_jump
    wp_steps
    wp_jump
    wp_steps
    wp_ret
    rw [hn_toNat, add_neg_one_eq_sub_one refCnt,
        show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
        show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_off_eq]
    iExists newPtr
    iSplit; · exact ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
    dsimp only [ptsToU64]
    iFrame!
  · exfalso; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr_ne
    exact hrc_ne hbr_ne

/-! ## 4. `shared_v_to_vec` (Unique `mem::take` + `memmove` & Shared Copy-on-Write) -/

private def sharedVToVecDead : List Nat := [3, 10, 11, 12, 13]

private theorem sharedVToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedVToVecMachCFG.markDeadBlocks sharedVToVecDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedVToVecMachCFG.markDeadBlocks sharedVToVecDead).liveCallOffsets =
      [0x58, 0x8c, 0x9c, 0xc0, 0xd0, 0xe4, 0xf8] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpl.ven_shared_v_to_vec_ldadd1
  · exact hpl.ven_shared_v_to_vec_dealloc2
  · exact hpl.ven_shared_v_to_vec_memmove
  · exact hpl.ven_shared_v_to_vec_shim
  · exact hpl.ven_shared_v_to_vec_alloc
  · exact hpl.ven_shared_v_to_vec_memcpy
  · exact hpl.ven_shared_v_to_vec_ldadd2

theorem shared_v_to_vec_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 40 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec vecPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
      (sharedVToVecUniqueSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr ptr vecLen
        origRepr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_shared_v_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVToVecUniqueSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr ptr vecLen
    origRepr sretPtr bufBs off len physAvail slotsAvail freeStackNeed
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag 1#64
  let dSpec := freeBlockBudgetSpec heap block sharedPtr 40 physAvail slotsAvail freeStackNeed
  let mvSpec := memmoveInBufSpec vecPtr bufBs 0 off
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  have hdV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 dSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc
  have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove") (abiC 3 1 mvSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemmove
  refine liftFn_abi_liveVen _
    (wireBytesSharedVToVecMachCFG.markDeadBlocks sharedVToVecDead)
    wireBytesSharedVToVecHints
    (wireBytesSharedVToVecIR.markDeadBlocks sharedVToVecDead)
    spec (abiSret 3 spec) freeStackNeed hcode (sharedVToVec_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedVToVecDead wireBytesSharedVToVec_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVToVecUniqueSpec, wireBytesSharedVToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedVToVecUniqueSpec, BytesMutSharedHeaderOwn, VecU8HeaderOwn, abiSret,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals,
    VDec.V2.abiValOfVal, List.map, wireBytesSharedVToVecIR, VDec.IR.IRFn.markDeadBlocks,
    VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hcap [hvec [hvlen [horig hrc]]]] [hblk [hbuf [hsret hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hvec_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal32
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hldV2) with [#hctx] as #hldC
  iDestruct (hdV2) with [#hctx] as #hdC
  iDestruct (hmvV2) with [#hctx] as #hmvC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  iCombine hcap hvec as hpair
  iDestruct (AtomSep.Entails.of_eq (ptsToU64_pair_eq a0 (BitVec.ofNat 64 bufBs.length) vecPtr).symm) with [hpair] as hpair16
  iDestruct (AtomSep.Entails.of_eq (AtomSep.ptsToUninit_add (addr := s0) (m := 16) (n := 8) (by omega))) with [hsret] as [hsret0 hsret16]
  wp_steps
  iDestruct (AtomSep.Entails.of_eq (ptsToU64_pair_eq a0 (BitVec.ofNat 64 bufBs.length) vecPtr)) with [hpair16] as [hcap' hvec']
  dsimp only [ptsToU64]
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal32
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr_ne2
  · exfalso; simp at hbr_ne2
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_z
  · wp_steps
    iCombine horig hrc' as h24_32
    iCombine hvlen h24_32 as h16_32
    iCombine hvec' h16_32 as h8_32
    iCombine hcap' h8_32 as hhdr
    iMod (ptsToU64_five_to_uninit40 a0 0#64 (BitVec.zeroExtend 64 1#32) 0#64 origRepr
        (1#64 + 0xffffffffffffffff#64)) with [hhdr] as hush
    wp_call (abiC 3 0 dSpec)
    · exact Nat.le_refl _
    dsimp only [abiC, dSpec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hush hblk hheap]
    · iSplit; · exact ⟨rfl, hsh_nz⟩
      iFrame
    iIntros hheap'
    wp_jump
    have h128 : leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 bufBs.length) ++ leBytes64 vecPtr) 0) =
        leBytes64 (BitVec.ofNat 64 bufBs.length) ++ leBytes64 vecPtr := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp)]
      simp only [List.drop_zero, List.take_of_length_le (show (leBytes64 (BitVec.ofNat 64 bufBs.length) ++ leBytes64 vecPtr).length ≤ 16 by simp)]
    rw [h128]
    iDestruct (AtomSep.Entails.of_eq (ptsToU64_pair_eq s0 (BitVec.ofNat 64 bufBs.length) vecPtr)) with [hsret0] as [hs0 hs8]
    dsimp only [ptsToU64]
    wp_steps
    wp_call (abiC 3 1 mvSpec)
    dsimp only [abiC, mvSpec, memmoveInBufSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbuf]
    · iSplit
      · rw [hlen_toNat]
        exact ⟨by simp, rfl, by omega, hle, by omega, hvec_bnd⟩
      · iFrame
    iIntros %_mv [hbuf' _]
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
    wp_steps
    wp_ret
  · exfalso; simp at hbr_z

theorem shared_v_to_vec_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
      (sharedVToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_shared_v_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedVToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
    dqSrc bs physAvail slotsAvail allocStackNeed
  let aSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let mSpec := memcpyUninitSpec dqSrc bs
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 aSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hmemcpyV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (abiC 3 1 mSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _
    (wireBytesSharedVToVecMachCFG.markDeadBlocks sharedVToVecDead)
    wireBytesSharedVToVecHints
    (wireBytesSharedVToVecIR.markDeadBlocks sharedVToVecDead)
    spec (abiSret 3 spec) allocStackNeed hcode (sharedVToVec_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedVToVecDead wireBytesSharedVToVec_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedVToVecSharedSpec, wireBytesSharedVToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedVToVecSharedSpec, VecU8HeaderOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedVToVecIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hrc [hsrc [hsret hheap]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret24, hphys, hslots⟩
  subst hx0 hx1 hx2 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal32
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hmemcpyV2) with [#hctx] as #hmemcpyC
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    wp_branch hbr63
    · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hn_b63; simp [hn_b63] at hbr63
    wp_steps
    wp_branch hbr_z
    · exfalso
      simp only [beq_iff_eq] at hbr_z
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
      omega
    wp_steps
    wp_call (abiC 0 0 rustNoAllocShimSpec)
    dsimp only [abiC, rustNoAllocShimSpec]
    iSplitL []
    · iPureIntro
    iIntros _
    wp_steps
    wp_call (abiC 2 1 aSpec)
    · exact Nat.le_refl _
    dsimp only [abiC, aSpec, rdlAllocSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hheap]
    · iSplit
      · rw [hn_toNat]
        exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; omega, hphys, hslots⟩
      · iFrame
    iIntros %newPtr [hnew_p [hbuf [hblk hheap']]]
    iDestruct hnew_p as %hnew_p
    rcases hnew_p with ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
    rw [hn_toNat] at hnew_va hnew_64
    wp_steps
    wp_branch hbr_null
    · exfalso; exact hnew_nz (beq_iff_eq.mp hbr_null)
    wp_steps
    wp_call (abiC 3 1 mSpec)
    dsimp only [abiC, mSpec, memcpyUninitSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hsrc hbuf]
    · iSplit
      · rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc_bnd⟩
      · iFrame
    iIntros %_mc [hdst [hsrc' _]]
    wp_steps
    wp_call ldSpec
    dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hlse hrc]
    · iSplit; · exact hal32
      iFrame
    iIntros %rv [hrv_p [hlse' hrc']]
    iDestruct hrv_p as %hrv_p; rw [hrv_p]
    wp_steps
    wp_branch hbr_ne2
    · wp_steps
      wp_ret
      rw [hn_toNat, add_neg_one_eq_sub_one refCnt]
      iExists newPtr
      iSplit; · exact ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
      iFrame!
    · exfalso; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr_ne2
      exact hrc_ne hbr_ne2
  · exfalso; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr_ne
    exact hrc_ne hbr_ne

end LibsignalBinary.Proofs.Wire.BytesSharedMut
