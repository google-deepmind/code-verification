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
import GeneratedLean.VDec.WireBytesSharedIsUniqueDecomp
import GeneratedLean.VDec.WireBytesSharedCloneDecomp
import GeneratedLean.VDec.WireBytesSharedDropDecomp
import GeneratedLean.VDec.WireBytesSharedToVecImplDecomp
import GeneratedLean.VDec.WireBytesSharedToMutImplDecomp

/-!
# Internal `STATIC_VTABLE` & `bytes::SHARED_VTABLE` Proofs (`Wire.WireBytesVtableInternal`)

Proves the 2 internal `.rodata` vtable realization theorems and 11 function contracts across all 8
internal slot functions of `STATIC_VTABLE` and `bytes::SHARED_VTABLE` in
`GeneratedLean.WireAtoms` (`LibsignalBinary`), using ProofLib V2 for the multi-block / atomic
`shared_*` functions:
- `.rodata` vtables (`STATIC_VTABLE` `lanon_..._3Atom`, `bytes::SHARED_VTABLE`),
- `STATIC_VTABLE` slots (`static_clone`, `static_is_unique`, `static_drop`),
- `bytes::SHARED_VTABLE` slots (`shared_clone`, `shared_to_vec`, `shared_to_mut`,
  `shared_is_unique`, `shared_drop`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.WireBytesVtableInternal

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pers_dup checkRODataRelocs
  roDataAtomLoaded_extract_abs64 roDataAtomLoaded_extract_sym_abs64
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom AtomId relocSiteAt)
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
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesStaticToVecSym bytesStaticToMutSym
  ldadd8RelSym ldadd8RelaxSym cas8AcqRelSym
  WireBytesPlacement WireBytesLoadedCtx
  bytesMutOrigCapRepr bytesMutInlineData
  BytesVtableSlotsLoaded StaticVtableLoaded BytesSharedVtableLoaded
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  staticCloneSpec staticIsUniqueSpec staticDropSpec
  sharedCloneSpec
  sharedToVecUniqueSpec sharedToVecSharedSpec
  sharedToMutUniqueSpec sharedToMutSharedSpec
  sharedIsUniqueSpec sharedDropDecSpec sharedDropLastSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  reaches_pull_pure_4 max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  ptsToU64_pair_eq ptsToU64_pair_at16_eq
  shared_plus16_mod8 add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt
  shared_to_vec_impl_unique_atom_ok shared_to_mut_impl_unique_atom_ok
)
open LibsignalBinary.Proofs.Wire.WireV2Defs (
  abiC abiSret fnSpecAt_of_abi liftFn_abi_liveVen
  argsMatch_c1 argsMatch_c4 argsMatch_sret3
  isAligned_X64_of_mod8 ptsToU64_triple_to_uninit24
  entails_pure_and_left ldadd8CallSpec cas8CallSpec
)
open GeneratedLean.VDec.WireBytesSharedIsUniqueDecomp (
  wireBytesSharedIsUniqueMachCFG wireBytesSharedIsUniqueHints
  wireBytesSharedIsUniqueIR wireBytesSharedIsUnique_decompiled
)
open GeneratedLean.VDec.WireBytesSharedCloneDecomp (
  wireBytesSharedCloneMachCFG wireBytesSharedCloneHints
  wireBytesSharedCloneIR wireBytesSharedClone_decompiled
)
open GeneratedLean.VDec.WireBytesSharedDropDecomp (
  wireBytesSharedDropMachCFG wireBytesSharedDropHints
  wireBytesSharedDropIR wireBytesSharedDrop_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToVecImplDecomp (
  wireBytesSharedToVecImplMachCFG wireBytesSharedToVecImplHints
  wireBytesSharedToVecImplIR wireBytesSharedToVecImpl_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToMutImplDecomp (
  wireBytesSharedToMutImplMachCFG wireBytesSharedToMutImplHints
  wireBytesSharedToMutImplIR wireBytesSharedToMutImpl_decompiled
)

/-! ## 1. `.rodata` Atom Relocation Helpers & Vtable Realization Theorems -/

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5) := by
  have hd : P ⊢ P ∗ P := Entails.of_eq (pers_dup P)
  refine Entails.trans hd (Entails.trans (AtomSep.sepConj_mono h1 hd) ?_)
  refine AtomSep.sepConj_mono Entails.rfl (Entails.trans (AtomSep.sepConj_mono h2 hd) ?_)
  refine AtomSep.sepConj_mono Entails.rfl (Entails.trans (AtomSep.sepConj_mono h3 hd) ?_)
  exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono h4 h5)

private theorem roDataAtomLoaded_extract_atom_abs64 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (id : AtomId)
    (hok : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .atom id 0, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (pl.atomAddr id) := by
  have h := roDataAtomLoaded_extract_abs64 atom pl off (.atom id 0) 0 hok hrel
  have hr : pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rwa [hr] at h

theorem static_vtable_holds {pl : LinkPlacement} :
    WireBytesLoadedCtx pl ⊢ StaticVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold StaticVtableLoaded BytesVtableSlotsLoaded
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_atom_abs64 _ pl 0
      rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 8 bytesStaticToVecSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 16 bytesStaticToMutSym)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 24
      rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 32
      rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id))

theorem bytes_shared_vtable_holds {pl : LinkPlacement} :
    WireBytesLoadedCtx pl ⊢ BytesSharedVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold BytesSharedVtableLoaded BytesVtableSlotsLoaded
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_atom_abs64 _ pl 0
      rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 8
      rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 16
      rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 24
      rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id)
    (roDataAtomLoaded_extract_atom_abs64 _ pl 32
      rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id))

/-! ## 2. `STATIC_VTABLE` Internal Slot Proofs (`static_clone`, `static_is_unique`, `static_drop`) -/

theorem static_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptr len sretPtr : BitVec 64)
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id) ctx
      (staticCloneSpec pl ptr len sretPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticCloneSpec, BytesValOwn]
  refine reaches_pull_pure_4 fun ⟨hx1, hx2, hx8, hsret32⟩ => ?_
  subst hx1 hx2 hx8
  sym_steps
  rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8]
  sym_ret

theorem static_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id) ctx
      staticIsUniqueSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticIsUniqueSpec]
  sym_steps
  sym_ret

theorem static_drop_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id) ctx
      staticDropSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticDropSpec]
  sym_steps
  sym_ret

/-! ## 3. `bytes::SHARED_VTABLE` `shared_is_unique`, `shared_clone`, and `shared_drop` -/

private theorem sharedIsUnique_liveVen {pl : LinkPlacement} :
    ∀ off ∈ wireBytesSharedIsUniqueMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedIsUniqueMachCFG.liveCallOffsets = [] by decide] at hoff
  cases hoff

private theorem sharedClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesSharedCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedCloneMachCFG.liveCallOffsets = [0x28] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl
  exact hpl.ven_shared_clone_ldadd

private theorem sharedDrop_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesSharedDropMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id off = none := by
  intro off hoff
  rw [show wireBytesSharedDropMachCFG.liveCallOffsets = [0x20, 0x40, 0x5c] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_shared_drop_ldadd
  · exact hpl.ven_shared_drop_dealloc1
  · exact hpl.ven_shared_drop_dealloc2

theorem shared_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id) ctx
      (sharedIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc
  refine liftFn_abi_liveVen _ wireBytesSharedIsUniqueMachCFG wireBytesSharedIsUniqueHints
    wireBytesSharedIsUniqueIR spec (abiC 1 1 spec) 0 hcode sharedIsUnique_liveVen
    wireBytesSharedIsUnique_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedIsUniqueSpec, wireBytesSharedIsUniqueHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedIsUniqueSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedIsUniqueIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hdata hrc]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hdal, hdbnd, hshbnd⟩
  subst hx0
  have _ := isAligned_X64_of_mod8 hdal
  dsimp only [ptsToU64]
  wp_steps
  wp_ret

theorem shared_clone_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id) ctx
      (sharedCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
    refCnt dqData
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_relax") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesSharedCloneMachCFG wireBytesSharedCloneHints
    wireBytesSharedCloneIR spec (abiSret 3 spec) 0 hcode (sharedClone_liveVen hpl)
    wireBytesSharedClone_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedCloneSpec, wireBytesSharedCloneHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, sharedCloneSpec, BytesValOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedCloneIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hdata [hrc hsret]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdbnd, hshal, hshbnd, href63, hsret32⟩
  subst hx0 hx1 hx2 hx8
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at href_b63; simp [href_b63] at hbr63
  wp_steps
  rw [show wireBytesSharedCloneMachCFG.symSigs[1]? =
      some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
  dsimp only; rw [BitVec.add_zero]
  wp_steps
  wp_ret

theorem shared_drop_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
      (sharedDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesSharedDropMachCFG wireBytesSharedDropHints
    wireBytesSharedDropIR spec (abiC 1 0 spec) 0 hcode (sharedDrop_liveVen hpl)
    wireBytesSharedDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedDropDecSpec, wireBytesSharedDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedDropDecSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesSharedDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse hrc]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hal, hbnd, hrc_ne⟩
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  iDestruct (hldV2) with [#hctx] as #hldC
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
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

theorem shared_drop_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
    (hdealloc1 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed))
    (hdealloc2 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24
        (physAvail + freePhysRefund cap) slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
      (sharedDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
        cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
    cap physAvail slotsAvail freeStackNeed
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag 1#64
  let d1Spec := freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed
  let d2Spec := freeBlockBudgetSpec heap block sharedPtr 24
    (physAvail + freePhysRefund cap) slotsAvail freeStackNeed
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  have hd1V2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 d1Spec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc1
  have hd2V2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 d2Spec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc2
  refine liftFn_abi_liveVen _ wireBytesSharedDropMachCFG wireBytesSharedDropHints
    wireBytesSharedDropIR spec (abiC 1 0 spec) freeStackNeed hcode (sharedDrop_liveVen hpl)
    wireBytesSharedDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedDropLastSpec, wireBytesSharedDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, sharedDropLastSpec, BytesSharedHeaderOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hbuf [hcap hrc]] [hbufu [hblk1 [hblk2 hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  have _ := isAligned_X64_of_mod8 hal16
  have hcap_b63 : (BitVec.ofNat 64 cap).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  iDestruct (hldV2) with [#hctx] as #hldC
  iDestruct (hd1V2) with [#hctx] as #hd1C
  iDestruct (hd2V2) with [#hctx] as #hd2C
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hcap_b63; simp [hcap_b63] at hbr63
  wp_steps
  wp_call (abiC 3 0 d1Spec)
  · exact Nat.le_refl _
  dsimp only [abiC, d1Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hbufu hblk1 hheap]
  · iSplit; · exact ⟨rfl, hbuf_nz⟩
    iFrame
  iIntros hheap'
  wp_steps
  iCombine hcap hrc' as h8_16
  iCombine hbuf h8_16 as hhdr
  iMod (ptsToU64_triple_to_uninit24 a0 bufPtr (BitVec.ofNat 64 cap)
      (1#64 + 0xffffffffffffffff#64)) with [hhdr] as hush
  wp_tail_call (abiC 3 0 d2Spec)
  · dsimp only [abiC, d2Spec, freeBlockBudgetSpec, wireBytesSharedDropHints]; omega
  dsimp only [abiC, d2Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblk2 hheap']
  · iSplit; · exact ⟨rfl, hsh_nz⟩
    iFrame
  iIntros %_ret hpost
  iFrame

/-! ## 4. `bytes::SHARED_VTABLE` `shared_to_vec` & `shared_to_mut` (Unique & Shared COW) -/

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

theorem shared_to_vec_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
      (sharedToVecUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_tail := hpl.ven_shared_to_vec_tail
  have himpl := shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    hpl hctx hcas hdealloc hmemmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToVecUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩ => ?_
  subst hx0 hx1 hx8
  sym_steps
  rw [hx2]
  sym_call himpl

private def sharedToVecImplSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 n ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)

private def sharedToVecSharedDead : List Nat := [1, 6, 7, 8]

private theorem sharedToVecShared_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecSharedDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecSharedDead).liveCallOffsets =
      [0x34, 0x8c, 0x9c, 0xb0, 0xc4] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl | rfl
  · exact hpl.ven_shared_to_vec_cas
  · exact hpl.ven_shared_to_vec_shim
  · exact hpl.ven_shared_to_vec_alloc
  · exact hpl.ven_shared_to_vec_memcpy
  · exact hpl.ven_shared_to_vec_ldadd1

private theorem shared_to_vec_impl_shared_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag refCnt))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedToVecImplSharedSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToVecImplSharedSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
  let casSpec := cas8CallSpec lseAddr dqLse lseFlag refCnt
  let aSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let mSpec := memcpyUninitSpec dqSrc bs
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hcasV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq_rel") casSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hcas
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
    (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecSharedDead)
    wireBytesSharedToVecImplHints
    (wireBytesSharedToVecImplIR.markDeadBlocks sharedToVecSharedDead)
    spec (abiC 4 0 spec) allocStackNeed hcode (sharedToVecShared_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToVecSharedDead wireBytesSharedToVecImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToVecImplSharedSpec, wireBytesSharedToVecImplHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  dsimp only [spec, sharedToVecImplSharedSpec, VecU8HeaderOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedToVecImplIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hrc [hsrc [hsret hheap]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret24, hphys, hslots⟩
  subst hx0 hx1 hx2 hx3
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcas_val :
      (if refCnt == BitVec.zeroExtend 64 1#32 then 0#64 else refCnt) = refCnt := by
    change (if refCnt == 1#64 then 0#64 else refCnt) = refCnt
    rw [beq_eq_false_iff_ne.mpr hrc_ne]; rfl
  iDestruct (hcasV2) with [#hctx] as #hcasC
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hmemcpyV2) with [#hctx] as #hmemcpyC
  iDestruct (hldV2) with [#hctx] as #hldC
  wp_steps
  wp_call casSpec
  dsimp only [casSpec, cas8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p, hcas_val]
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
    iSplitL [hlse' hrc']
    · iSplit; · exact hal16
      iFrame
    iIntros %rv2 [hrv2_p [hlse'' hrc'']]
    iDestruct hrv2_p as %hrv2_p; rw [hrv2_p]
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

theorem shared_to_vec_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag refCnt))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
      (sharedToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_tail := hpl.ven_shared_to_vec_tail
  have himpl := shared_to_vec_impl_shared_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
    hpl hctx hcas hshim halloc hmemcpy hldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToVecSharedSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  sym_steps
  rw [hx2]
  sym_call himpl

theorem shared_to_mut_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
      (sharedToMutUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_tail := hpl.ven_shared_to_mut_tail
  have himpl := shared_to_mut_impl_unique_atom_ok heap block
    sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
    hpl hctx hdealloc
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToMutUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩ => ?_
  subst hx0 hx1 hx8
  sym_steps
  rw [hx2]
  sym_call himpl

private def sharedToMutImplSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 n ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    let nBv := BitVec.ofNat 64 n
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)

private def sharedToMutSharedDead : List Nat := [1, 10, 11, 12, 14, 15]

private theorem sharedToMutShared_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutSharedDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutSharedDead).liveCallOffsets =
      [0x9c, 0xac, 0xc0, 0xd0] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl
  · exact hpl.ven_shared_to_mut_shim
  · exact hpl.ven_shared_to_mut_alloc
  · exact hpl.ven_shared_to_mut_memcpy
  · exact hpl.ven_shared_to_mut_ldadd1

private theorem shared_to_mut_impl_shared_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr ptr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedToMutImplSharedSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToMutImplSharedSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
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
    (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutSharedDead)
    wireBytesSharedToMutImplHints
    (wireBytesSharedToMutImplIR.markDeadBlocks sharedToMutSharedDead)
    spec (abiC 4 0 spec) allocStackNeed hcode (sharedToMutShared_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToMutSharedDead wireBytesSharedToMutImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToMutImplSharedSpec, wireBytesSharedToMutImplHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  dsimp only [spec, sharedToMutImplSharedSpec, BytesMutValOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesSharedToMutImplIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hrc [hsrc [hsret hheap]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc_bnd, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx3
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal16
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
    · iSplit; · exact hal16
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

theorem shared_to_mut_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
      (sharedToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
        dqSrc bs physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_tail := hpl.ven_shared_to_mut_tail
  have himpl := shared_to_mut_impl_shared_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr ptr refCnt dqSrc bs physAvail slotsAvail allocStackNeed
    hpl hctx hshim halloc hmemcpy hldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToMutSharedSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  sym_steps
  rw [hx2]
  sym_call himpl

end LibsignalBinary.Proofs.Wire.WireBytesVtableInternal
