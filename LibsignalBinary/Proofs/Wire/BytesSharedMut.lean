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
# `bytes_mut` Shared Vtable Function Proofs (`Wire.BytesSharedMut`)

Proves the 8 `bytes_mut::shared_v_*` contracts of `WireBytesContracts` (`LibsignalBinary`):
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
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
  bupd_mono bupd_sepConj ptsToUninit_add array_leBytes128_append64
)
open Carbon.ObjLink (LinkPlacement)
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
  reaches_pull_pure_4 max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  ptsToU64_to_uninit8 ptsToU64_pair_eq ptsToU64_pair_at16_eq
  reaches_bupd_perm add_sub_cancel_off add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  getLsbD_63_false_of_toNat_lt readSlice_pair64_w0 readSlice_pair64_w8
  writeSlice_zero_readSlice_eq bv_sub_ofNat_eq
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
      |==> ptsToUninit addr 40 := by
  unfold BytesMutSharedHeaderOwn
  have h0 := ptsToU64_to_uninit8 addr vecCap
  have h8 := ptsToU64_to_uninit8 (addr + 8#64) vecPtr
  have h16 := ptsToU64_to_uninit8 (addr + 16#64) vecLen
  have h24 := ptsToU64_to_uninit8 (addr + 24#64) origRepr
  have h32 := ptsToU64_to_uninit8 (addr + 32#64) refCnt
  have hstep :
      (ptsToU64 addr .full vecCap ∗ ptsToU64 (addr + 8#64) .full vecPtr ∗
        ptsToU64 (addr + 16#64) .full vecLen ∗ ptsToU64 (addr + 24#64) .full origRepr ∗
        ptsToU64 (addr + 32#64) .full refCnt) ⊢
      |==> (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗
        ptsToUninit (addr + 16#64) 8 ∗ ptsToUninit (addr + 24#64) 8 ∗
        ptsToUninit (addr + 32#64) 8) := by
    refine Entails.trans
      (Carbon.sepConj_mono h0 (Carbon.sepConj_mono h8
        (Carbon.sepConj_mono h16 (Carbon.sepConj_mono h24 h32)))) ?_
    refine Entails.trans
      (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl
        (Carbon.sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
    refine Entails.trans
      (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
    refine Entails.trans (Carbon.sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact bupd_sepConj _ _
  refine Entails.trans hstep (bupd_mono ?_)
  have e32 : (addr + 24#64) + 8#64 = addr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : (addr + 16#64) + 8#64 = addr + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  have m4 : (ptsToUninit (addr + 24#64) 8 ∗ ptsToUninit (addr + 32#64) 8) =
      ptsToUninit (addr + 24#64) 16 := by
    rw [← e32]; exact (ptsToUninit_add (addr := addr + 24#64) (m := 8) (n := 8) (by omega)).symm
  have m3 : (ptsToUninit (addr + 16#64) 8 ∗ ptsToUninit (addr + 24#64) 16) =
      ptsToUninit (addr + 16#64) 24 := by
    rw [← e24]; exact (ptsToUninit_add (addr := addr + 16#64) (m := 8) (n := 16) (by omega)).symm
  have m2 : (ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 16#64) 24) =
      ptsToUninit (addr + 8#64) 32 := by
    rw [← e16]; exact (ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 24) (by omega)).symm
  have m1 : (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 32) =
      ptsToUninit addr 40 :=
    (ptsToUninit_add (addr := addr) (m := 8) (n := 32) (by omega)).symm
  rw [m4, m3, m2, m1]
  exact Entails.rfl

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

/-! ## 2. `shared_v_is_unique`, `shared_v_drop`, and `shared_v_clone` -/

theorem shared_v_is_unique_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr sharedVIsUniqueSym) ctx
      (sharedVIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  rw [hpl.sym_shared_v_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVIsUniqueSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hdal, hdbnd, hshal, hshbnd⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  sym_steps
  sym_ret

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
  have hven_ldadd := hpl.ven_shared_v_drop_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVDropDecSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hshal, hshbnd, hrc_ne⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  sym_stack_alloc 32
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
  have hven_ldadd := hpl.ven_shared_v_drop_ldadd
  have hven_d1 := hpl.ven_shared_v_drop_dealloc1
  have hven_d2 := hpl.ven_shared_v_drop_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVDropLastSpec, BytesMutSharedHeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hsh_nz, hshal, hshbnd, hvec_nz, hcap1, hcap64⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  sym_stack_alloc 32
  sym_steps
  sym_call hldadd
  sym_open_inv as ⟨hx0_ret, _hld⟩
  rw [hx0_ret]
  sym_steps
  sym_branch hbr_capz
  · exfalso
    simp only [beq_iff_eq] at hbr_capz
    have hz : (BitVec.ofNat 64 vecCap).toNat = 0 := by rw [hbr_capz]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at hz
    omega
  · sym_steps
    sym_call hdealloc1
    sym_steps
    sym_stack_free
    have hhdr := bytesMutSharedHeader_to_uninit40
      rb.x0 (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 0#64
    unfold BytesMutSharedHeaderOwn at hhdr
    refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hhdr ?_
    sym_call hdealloc2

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
  have hven_ldadd := hpl.ven_shared_v_clone_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVCloneSpec, BytesValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdbnd, hshal, hshbnd, href63, hsret32⟩ => ?_
  subst hx0 hx1 hx2 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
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

/-! ## 3. `shared_v_to_mut` (Unique In-Place & Shared Copy-on-Write) -/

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
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVToMutUniqueSpec, BytesMutSharedHeaderOwn, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hptr, hoff_le, hvec_bnd, hcap64, hsret32⟩ => ?_
  subst hptr
  subst hx0 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hpair_in :
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 vecCap) ∗
        (ptsToU64 (rb.x0 + 8#64) .full vecPtr ∗
          (ptsToU64 (rb.x0 + 16#64) .full vecLen ∗
            (ptsToU64 (rb.x0 + 24#64) .full origRepr ∗
              ptsToU64 (rb.x0 + 32#64) .full 1#64)))) =
      (ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 vecCap) ++ leBytes64 vecPtr) ∗
        (ptsToU64 (rb.x0 + 16#64) .full vecLen ∗
          (ptsToU64 (rb.x0 + 24#64) .full origRepr ∗
            ptsToU64 (rb.x0 + 32#64) .full 1#64))) := by
    rw [ptsToU64_pair_eq]
    exact (Carbon.sepConj_assoc _ _ _).symm
  sym_stack_alloc 64
  sep_rw [Entails.of_eq hpair_in]
  sym_steps
  rw [hx1, hx2]
  try rw [readSlice_pair64_w0, readSlice_pair64_w8]
  rw [add_sub_cancel_off vecPtr off]
  have hge :
      (BitVec.ofNat 64 off).toNat ≤ (BitVec.ofNat 64 vecCap).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64]
    exact hoff_le
  have hsub := bv_sub_ofNat_eq hoff_le hcap64
  sym_branch hbr_hs
  · rw [hsub]
    sym_steps
    rw [ptsToU64_pair_eq rb.x0, ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8]
    sym_stack_free
    sym_ret
  · exfalso
    simp only [BitVec.le_def, decide_eq_false_iff_not] at hbr_hs
    exact hbr_hs hge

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
  have hven_shim := hpl.ven_shared_v_to_mut_shim
  have hven_alloc := hpl.ven_shared_v_to_mut_alloc
  have hven_memcpy := hpl.ven_shared_v_to_mut_memcpy
  have hven_ldadd := hpl.ven_shared_v_to_mut_ldadd1
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVToMutSharedSpec, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 64
  sym_steps
  rw [hx2]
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
            rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc⟩
        conv => arg 3; rw [← hn_toNat]
        sym_call hmemcpy
        rw [hn_toNat]
        sym_steps
        sym_call hldadd
        sym_open_inv as ⟨hx0_ret, _hld⟩
        rw [hx0_ret]
        sym_steps
        sym_branch hbr_eq1
        · exfalso; simp only [beq_iff_eq] at hbr_eq1; exact hrc_ne hbr_eq1
        · sym_steps
          rw [add_neg_one_eq_sub_one refCnt,
              ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8,
              ← inline_data_zero_off_eq (BitVec.ofNat 64 bs.length)]
          sym_stack_free
          sym_ret
          sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne1
    exact hrc_ne hbr_ne1

/-! ## 4. `shared_v_to_vec` (Unique `mem::take` + `memmove` & Shared Copy-on-Write) -/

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
  have hven_ldadd := hpl.ven_shared_v_to_vec_ldadd1
  have hven_d2 := hpl.ven_shared_v_to_vec_dealloc2
  have hven_mv := hpl.ven_shared_v_to_vec_memmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVToVecUniqueSpec, BytesMutSharedHeaderOwn, VecU8HeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hvec_bnd, hsret24⟩ => ?_
  subst hptr
  subst hx0 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpair_in :
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bufBs.length) ∗
        (ptsToU64 (rb.x0 + 8#64) .full vecPtr ∗
          (ptsToU64 (rb.x0 + 16#64) .full vecLen ∗
            (ptsToU64 (rb.x0 + 24#64) .full origRepr ∗
              ptsToU64 (rb.x0 + 32#64) .full 1#64)))) =
      (ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 bufBs.length) ++ leBytes64 vecPtr) ∗
        (ptsToU64 (rb.x0 + 16#64) .full vecLen ∗
          (ptsToU64 (rb.x0 + 24#64) .full origRepr ∗
            ptsToU64 (rb.x0 + 32#64) .full 1#64))) := by
    rw [ptsToU64_pair_eq]
    exact (Carbon.sepConj_assoc _ _ _).symm
  have hsret_split :
      ptsToUninit rb.x8 24 = (ptsToUninit rb.x8 16 ∗ ptsToUninit (rb.x8 + 16#64) 8) :=
    ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by omega)
  sym_stack_alloc 64
  sep_rw [Entails.of_eq hpair_in]
  rw [hsret_split]
  sym_steps
  rw [hx1, hx2, array_leBytes128_append64 vecPtr (BitVec.ofNat 64 bufBs.length),
      ptsToU64_pair_eq rb.x8, ptsToU64_pair_eq rb.x0]
  sym_call hldadd
  sym_open_inv as ⟨hx0_ret, _hld⟩
  rw [hx0_ret]
  sym_steps
  have hhdr := bytesMutSharedHeader_to_uninit40 rb.x0 0#64 1#64 0#64 origRepr 0#64
  unfold BytesMutSharedHeaderOwn at hhdr
  refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hhdr ?_
  sym_call hdealloc
  sym_steps
  have hpure_mv :
      vecPtr = vecPtr + BitVec.ofNat 64 0 ∧
      vecPtr + BitVec.ofNat 64 off = vecPtr + BitVec.ofNat 64 off ∧
      0 + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      off + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      (BitVec.ofNat 64 len).toNat < 2 ^ 63 ∧
      vecPtr.toNat + bufBs.length ≤ 2 ^ 64 := by
    rw [hlen_toNat]
    exact ⟨by simp, rfl, by omega, hle, by omega, hvec_bnd⟩
  sym_call hmemmove
  rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
  sym_steps
  sym_stack_free
  sym_ret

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
  have hven_shim := hpl.ven_shared_v_to_vec_shim
  have hven_alloc := hpl.ven_shared_v_to_vec_alloc
  have hven_memcpy := hpl.ven_shared_v_to_vec_memcpy
  have hven_ldadd := hpl.ven_shared_v_to_vec_ldadd2
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedVToVecSharedSpec, VecU8HeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hshal, hshbnd, hrc_ne, hn1, hnMax, hsrc, hsret24, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 64
  sym_steps
  rw [hx2]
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
            rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrc⟩
        conv => arg 3; rw [← hn_toNat]
        sym_call hmemcpy
        rw [hn_toNat]
        sym_steps
        sym_call hldadd
        sym_open_inv as ⟨hx0_ret, _hld⟩
        rw [hx0_ret]
        sym_steps
        rw [add_neg_one_eq_sub_one refCnt, ptsToU64_pair_eq rb.x8]
        sym_stack_free
        sym_ret
        sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne1
    exact hrc_ne hbr_ne1

end LibsignalBinary.Proofs.Wire.BytesSharedMut
