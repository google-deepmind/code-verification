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
import ProofLib

/-!
# Internal `STATIC_VTABLE` & `bytes::SHARED_VTABLE` Proofs (`Wire.WireBytesVtableInternal`)

Proves the 2 internal `.rodata` vtable realization theorems and 11 function contracts across all 8
internal slot functions (`81` live instructions) of `STATIC_VTABLE` and `bytes::SHARED_VTABLE` in
`GeneratedLean.WireAtoms` (`LibsignalBinary`):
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
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pers_dup ptsToUninit_add checkRODataRelocs
  roDataAtomLoaded_extract_abs64 roDataAtomLoaded_extract_sym_abs64
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom AtomId relocSiteAt)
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
  bytesSharedHeader_to_uninit24 reaches_bupd_perm
  shared_plus16_mod8 add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt
  shared_to_vec_impl_unique_atom_ok shared_to_mut_impl_unique_atom_ok
)

/-! ## 1. `.rodata` Atom Relocation Helpers & Vtable Realization Theorems -/

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5) := by
  have hd : P ⊢ P ∗ P := Entails.of_eq (pers_dup P)
  refine Entails.trans hd (Entails.trans (Carbon.sepConj_mono h1 hd) ?_)
  refine Carbon.sepConj_mono Entails.rfl (Entails.trans (Carbon.sepConj_mono h2 hd) ?_)
  refine Carbon.sepConj_mono Entails.rfl (Entails.trans (Carbon.sepConj_mono h3 hd) ?_)
  exact Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono h4 h5)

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

theorem shared_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id) ctx
      (sharedIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedIsUniqueSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hdal, hdbnd, hshbnd⟩ => ?_
  subst hx0
  sym_steps
  sym_ret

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
  have hven_ldadd := hpl.ven_shared_clone_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedCloneSpec, BytesValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdbnd, hshal, hshbnd, href63, hsret32⟩ => ?_
  subst hx0 hx1 hx2 hx8
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  sym_stack_alloc 48
  sym_steps
  sym_call hldadd
  sym_open_inv as ⟨hx0_ret, _hld⟩
  rw [hx0_ret]
  sym_steps
  rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8]
  sym_stack_free
  sym_ret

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
  have hven_ldadd := hpl.ven_shared_drop_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedDropDecSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hal, hbnd, hrc_ne⟩ => ?_
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  sym_stack_alloc 48
  sym_steps
  sym_call hldadd
  sym_open_inv as ⟨hx0_ret, _hld⟩
  rw [hx0_ret]
  sym_steps
  sym_branch hbr_ne1
  · sym_steps
    sym_stack_free
    rw [add_neg_one_eq_sub_one refCnt]
    sym_ret
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne1
    exact hrc_ne hbr_ne1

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
  have hven_ldadd := hpl.ven_shared_drop_ldadd
  have hven_d1 := hpl.ven_shared_drop_dealloc1
  have hven_d2 := hpl.ven_shared_drop_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedDropLastSpec, BytesSharedHeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩ => ?_
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  have hcap_b63 : (BitVec.ofNat 64 cap).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  sym_stack_alloc 48
  sym_steps
  sym_call hldadd
  sym_open_inv as ⟨hx0_ret, _hld⟩
  rw [hx0_ret]
  sym_steps
  sym_call hdealloc1
  sym_steps
  sym_stack_free
  have hhdr := bytesSharedHeader_to_uninit24 rb.x0 bufPtr (BitVec.ofNat 64 cap) 0#64
  unfold BytesSharedHeaderOwn at hhdr
  refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hhdr ?_
  sym_call hdealloc2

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
  have hven_cas := hpl.ven_shared_to_vec_cas
  have hven_shim := hpl.ven_shared_to_vec_shim
  have hven_alloc := hpl.ven_shared_to_vec_alloc
  have hven_memcpy := hpl.ven_shared_to_vec_memcpy
  have hven_ldadd := hpl.ven_shared_to_vec_ldadd1
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToVecImplSharedSpec, VecU8HeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsret_split :
      ptsToUninit rb.x0 24 = (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) :=
    ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by omega)
  rw [hsret_split]
  sym_stack_alloc 80
  sym_steps
  rw [hx3]
  sym_call hcas
  sym_open_inv as ⟨hx0_cas, _hcas⟩
  have hcas_val :
      (if refCnt == (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) then 0#64 else refCnt) =
        refCnt := by
    change (if refCnt == 1#64 then 0#64 else refCnt) = refCnt
    have hbeq : (refCnt == 1#64) = false := beq_eq_false_iff_ne.mpr hrc_ne
    rw [hbeq]; rfl
  rw [hx0_cas, hcas_val]
  sym_steps
  sym_branch hbr_ne1
  · sym_steps
    sym_branch hbr_z
    · exfalso
      simp only [beq_iff_eq] at hbr_z
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
      omega
    · sym_call hshim
      sym_steps
      have hpure_alloc :
          1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
          (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 bs.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
        rw [hn_toNat]
        change 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ bs.length ∧
          mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail
        exact ⟨hn1, hnMax, by omega, hn1, hphys, hslots⟩
      sym_call halloc
      rw [hn_toNat]
      sym_open_inv as ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
      let newPtr := rb_ret.x0
      sym_branch hbr_null
      · exfalso; simp only [beq_iff_eq] at hbr_null; exact hnew_nz hbr_null
      · sym_steps
        have hpure_cpy :
            bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
            newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
            rb.x2.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc⟩
        conv => arg 3; rw [← hn_toNat]
        sym_call hmemcpy
        rw [hn_toNat]
        sym_steps
        sym_call hldadd
        sym_open_inv as ⟨hx0_ld, _hld⟩
        rw [hx0_ld]
        sym_steps
        rw [add_neg_one_eq_sub_one refCnt, ptsToU64_pair_eq rb.x0]
        sym_stack_free
        sym_ret
        sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne1
    exact hrc_ne hbr_ne1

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
  have hven_shim := hpl.ven_shared_to_mut_shim
  have hven_alloc := hpl.ven_shared_to_mut_alloc
  have hven_memcpy := hpl.ven_shared_to_mut_memcpy
  have hven_ldadd := hpl.ven_shared_to_mut_ldadd1
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToMutImplSharedSpec, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 80
  sym_steps
  rw [hx3]
  sym_branch hbr_ne1
  · sym_steps
    sym_branch hbr_z
    · exfalso
      simp only [beq_iff_eq] at hbr_z
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
      omega
    · sym_call hshim
      sym_steps
      have hpure_alloc :
          1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
          (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 bs.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ slotsAvail := by
        rw [hn_toNat]
        change 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ bs.length ∧
          mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail
        exact ⟨hn1, hnMax, by omega, hn1, hphys, hslots⟩
      sym_call halloc
      rw [hn_toNat]
      sym_open_inv as ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
      let newPtr := rb_ret.x0
      sym_branch hbr_null
      · exfalso; simp only [beq_iff_eq] at hbr_null; exact hnew_nz hbr_null
      · sym_steps
        have hpure_cpy :
            bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
            newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
            rb.x2.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc⟩
        conv => arg 3; rw [← hn_toNat]
        sym_call hmemcpy
        rw [hn_toNat]
        sym_steps
        sym_call hldadd
        sym_open_inv as ⟨hx0_ld, _hld⟩
        rw [hx0_ld]
        sym_steps
        sym_branch hbr_ld_eq1
        · exfalso
          simp only [beq_iff_eq] at hbr_ld_eq1
          exact hrc_ne hbr_ld_eq1
        · sym_steps
          rw [add_neg_one_eq_sub_one refCnt,
              ptsToU64_pair_eq rb.x0, ptsToU64_pair_at16_eq rb.x0,
              ← inline_data_zero_off_eq (BitVec.ofNat 64 bs.length)]
          sym_stack_free
          sym_ret
          sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne1
    exact hrc_ne hbr_ne1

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
