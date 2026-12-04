/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import ProofLib

/-!
# `bytes` Static, Vtable, `From<Vec<u8>>`, `is_unique`, and `drop` Proofs (`Wire.BytesStaticPromotable`)

Proves the first 21 contracts of `WireBytesContracts` (`LibsignalBinary`):
- `.rodata` vtables (`PROMOTABLE_EVEN_VTABLE`, `PROMOTABLE_ODD_VTABLE`, `bytes_mut::SHARED_VTABLE`),
- diverging helpers (`bytes::abort`, `bytes::panic_advance`),
- `<Bytes as From<Vec<u8>>>::from` (empty, even inline, odd inline, shared `Arc`),
- `static_to_vec` and `static_to_mut` (empty and non-empty),
- `promotable_is_unique` (inline and `Arc`) and `promotable_{odd,even}_drop` (inline, `Arc` dec, `Arc` last).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesStaticPromotable

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pers_dup false_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj ptsTo_uninit_of_full ptsToUninit_add
  roDataAtomLoaded_extract_sym_abs64
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  divergeSpec rustNoAllocShimSpec rdlAllocSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (panicFmtSym aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvCs4UbzI4zCyis_5bytes5abortAtom
  rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom
  rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesAbortSym bytesPanicAdvanceSym bytesFromVecSym
  bytesStaticToVecSym bytesStaticToMutSym
  promotableEvenVtableSym promotableOddVtableSym promotableIsUniqueSym
  promotableOddDropSym promotableEvenDropSym
  promotableOddCloneSym promotableEvenCloneSym
  promotableOddToVecSym promotableEvenToVecSym
  promotableOddToMutSym promotableEvenToMutSym
  bytesMutSharedVtableSym sharedVIsUniqueSym sharedVDropSym
  sharedVCloneSym sharedVToMutSym sharedVToVecSym
  ldadd8RelSym
  WireBytesPlacement WireBytesLoadedCtx
  bytesMutOrigCapRepr bytesMutInlineData
  BytesVtableSlotsLoaded PromotableEvenVtableLoaded PromotableOddVtableLoaded
  BytesMutSharedVtableLoaded
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  bytesFromVecEmptySpec bytesFromVecEvenSpec bytesFromVecOddSpec bytesFromVecSharedSpec
  staticToVecEmptySpec staticToVecNonemptySpec
  staticToMutEmptySpec staticToMutNonemptySpec
  promotableIsUniqueInlineSpec promotableIsUniqueArcSpec
  promotableDropInlineSpec promotableDropArcDecSpec promotableDropArcLastSpec
)

/-! ## 1. Shared Pure & Spatial Helpers (Re-used Across `Bytes` Modules) -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hn]

theorem ptsToU64_to_uninit8 (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (leBytes64 v).length = 8 := by simp
  unfold ptsToU64
  rw [← hlen]
  exact ptsTo_uninit_of_full addr (leBytes64 v)

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have happ := Carbon.ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  simpa [ptsToU64] using happ

theorem ptsToU64_pair_at8_eq (addr a b : BitVec 64) :
    ptsTo (addr + 8#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 8#64) .full a ∗ ptsToU64 (addr + 16#64) .full b) := by
  have h16 : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ptsToU64_pair_eq, h16]

theorem ptsToU64_pair_at16_eq (addr a b : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 16#64) .full a ∗ ptsToU64 (addr + 24#64) .full b) := by
  have h24 : (addr + 16#64) + 8#64 = addr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ptsToU64_pair_eq, h24]

theorem bytesSharedHeader_to_uninit24 (addr bufPtr cap refCnt : BitVec 64) :
    BytesSharedHeaderOwn addr bufPtr cap refCnt ⊢ |==> ptsToUninit addr 24 := by
  unfold BytesSharedHeaderOwn
  have h0 := ptsToU64_to_uninit8 addr bufPtr
  have h8 := ptsToU64_to_uninit8 (addr + 8#64) cap
  have h16 := ptsToU64_to_uninit8 (addr + 16#64) refCnt
  have hstep1 :
      (ptsToU64 addr .full bufPtr ∗ ptsToU64 (addr + 8#64) .full cap ∗
        ptsToU64 (addr + 16#64) .full refCnt) ⊢
      |==> (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗
        ptsToUninit (addr + 16#64) 8) := by
    refine Entails.trans (Carbon.sepConj_mono h0 (Carbon.sepConj_mono h8 h16)) ?_
    refine Entails.trans (Carbon.sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact bupd_sepConj _ _
  refine Entails.trans hstep1 (bupd_mono ?_)
  have h16_eq : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hm2 : (ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 16#64) 8) =
      ptsToUninit (addr + 8#64) 16 := by
    rw [← h16_eq]
    exact (ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 8) (by omega)).symm
  have hm1 : (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 16) =
      ptsToUninit addr 24 :=
    (ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by omega)).symm
  rw [hm2, hm1]
  exact Entails.rfl

theorem reaches_bupd_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre P Q Rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Pre ⊢ P ∗ Rest) (hupd : P ⊢ |==> Q)
    (hk : Reaches onExit pc (Q ∗ Rest) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left
      (Entails.trans (Carbon.sepConj_mono hupd Entails.rfl) (bupd_frame_r Q Rest)) hk)

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5) := by
  have hd : P ⊢ P ∗ P := Entails.of_eq (pers_dup P)
  refine Entails.trans hd (Entails.trans (Carbon.sepConj_mono h1 hd) ?_)
  refine Carbon.sepConj_mono Entails.rfl (Entails.trans (Carbon.sepConj_mono h2 hd) ?_)
  refine Carbon.sepConj_mono Entails.rfl (Entails.trans (Carbon.sepConj_mono h3 hd) ?_)
  exact Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono h4 h5)

/-! ## 2. `.rodata` Vtable Realization Theorems -/

theorem promotable_even_vtable_holds {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    WireBytesLoadedCtx pl ⊢ PromotableEvenVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold PromotableEvenVtableLoaded BytesVtableSlotsLoaded
  rw [hpl.sym_promotable_even_vtable]
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_sym_abs64 _ pl 0 promotableEvenCloneSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 8 promotableEvenToVecSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 16 promotableEvenToMutSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 24 promotableIsUniqueSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 32 promotableEvenDropSym))

theorem promotable_odd_vtable_holds {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    WireBytesLoadedCtx pl ⊢ PromotableOddVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold PromotableOddVtableLoaded BytesVtableSlotsLoaded
  rw [hpl.sym_promotable_odd_vtable]
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_sym_abs64 _ pl 0 promotableOddCloneSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 8 promotableOddToVecSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 16 promotableOddToMutSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 24 promotableIsUniqueSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 32 promotableOddDropSym))

theorem bytes_mut_shared_vtable_holds {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    WireBytesLoadedCtx pl ⊢ BytesMutSharedVtableLoaded pl := by
  have hro : WireBytesLoadedCtx pl ⊢
      RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom pl := by
    unfold WireBytesLoadedCtx; sep_cancel
  unfold BytesMutSharedVtableLoaded BytesVtableSlotsLoaded
  rw [hpl.sym_bytes_mut_shared_vtable]
  exact Entails.trans hro (persistent_dup5
    (roDataAtomLoaded_extract_sym_abs64 _ pl 0 sharedVCloneSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 8 sharedVToVecSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 16 sharedVToMutSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 24 sharedVIsUniqueSym)
    (roDataAtomLoaded_extract_sym_abs64 _ pl 32 sharedVDropSym))

/-! ## 3. Diverging Helpers (`bytes::abort`, `bytes::panic_advance`) -/

theorem bytes_abort_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fmtStack : Nat) (P : SepProp)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hpfmt : AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P)) :
    AbiCallOk onExit (pl.symAddr bytesAbortSym) ctx (divergeSpec (16 + fmtStack) P) := by
  rw [hpl.sym_abort]
  have hcode : ctx ⊢ CodeAtomLoaded rNvCs4UbzI4zCyis_5bytes5abortAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven := hpl.ven_abort_panic
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call hpfmt
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

theorem bytes_panic_advance_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fmtStack : Nat) (P : SepProp)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hpfmt : AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P)) :
    AbiCallOk onExit (pl.symAddr bytesPanicAdvanceSym) ctx (divergeSpec (48 + fmtStack) P) := by
  rw [hpl.sym_panic_advance]
  have hcode : ctx ⊢ CodeAtomLoaded rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven := hpl.ven_panic_advance_panic
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [divergeSpec]
  sym_stack_alloc 48
  sym_steps
  sym_call hpfmt
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

/-! ## 4. `<Bytes as From<Vec<u8>>>::from` (Empty, Even Inline, Odd Inline, Shared `Arc`) -/

theorem bytes_from_vec_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
      (bytesFromVecEmptySpec pl vecPtr bufPtr sretPtr dq) := by
  rw [hpl.sym_from_vec]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesFromVecEmptySpec, VecU8HeaderOwn, BytesValOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx8, hvec24, hsret32⟩ => ?_
  subst hx0 hx8
  sym_stack_alloc 48
  sym_steps
  sym_stack_free
  sym_ret

theorem bytes_from_vec_even_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
      (bytesFromVecEvenSpec pl vecPtr bufPtr sretPtr len dq) := by
  rw [hpl.sym_from_vec]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesFromVecEvenSpec, VecU8HeaderOwn, BytesValOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx8, hlen_nz, hbit0, hvec24, hsret32⟩ => ?_
  subst hx0 hx8
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_zero
  · exfalso
    simp only [beq_iff_eq] at hbr_zero
    exact hlen_nz hbr_zero
  · sym_steps
    rw [ptsToU64_pair_at8_eq]
    sym_stack_free
    sym_ret

theorem bytes_from_vec_odd_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
      (bytesFromVecOddSpec pl vecPtr bufPtr sretPtr len dq) := by
  rw [hpl.sym_from_vec]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesFromVecOddSpec, VecU8HeaderOwn, BytesValOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx8, hlen_nz, hbit0, hvec24, hsret32⟩ => ?_
  subst hx0 hx8
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_zero
  · exfalso
    simp only [beq_iff_eq] at hbr_zero
    exact hlen_nz hbr_zero
  · sym_steps
    rw [ptsToU64_pair_at8_eq]
    sym_stack_free
    sym_ret

theorem bytes_from_vec_shared_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr sretPtr cap len : BitVec 64) (dq : Dfrac)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
      (bytesFromVecSharedSpec pl heap block vecPtr bufPtr sretPtr cap len dq
        physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_from_vec]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_shim := hpl.ven_from_vec_shim
  have hven_alloc := hpl.ven_from_vec_alloc
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesFromVecSharedSpec, VecU8HeaderOwn, BytesValOwn, BytesSharedHeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hx8, hne, hvec24, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx8
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_ne
  · sym_call hshim
    sym_steps
    have h24_lt : 24 ≤ MAX_MALLOC_REQ := by decide
    have hpure_alloc :
        1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat ≤ MAX_MALLOC_REQ ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
          (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat ∧
        mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat ≤ physAvail ∧
        mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat ≤ slotsAvail := by
      change 1 ≤ 24 ∧ 24 ≤ MAX_MALLOC_REQ ∧ 8 ≤ 16 ∧ 8 ≤ 24 ∧
        mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail
      exact ⟨by omega, h24_lt, by omega, by omega, hphys, hslots⟩
    sym_call halloc
    have h24 : (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat = 24 := rfl
    rw [h24]
    sym_open_inv as ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
    sym_branch hbr_null
    · exfalso
      simp only [beq_iff_eq] at hbr_null
      exact hsh_nz hbr_null
    · sym_steps
      rw [ptsToU64_pair_at8_eq rb_ret.x0, ptsToU64_pair_at8_eq rb.x8]
      sym_stack_free
      sym_ret
      sym_pack_post [rb_ret.x0]
  · exfalso
    simp only [bne_eq_false_iff_eq] at hbr_ne
    exact hne hbr_ne

/-! ## 5. `static_to_vec` & `static_to_mut` (Empty and Non-Empty) -/

theorem static_to_vec_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx (staticToVecEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticToVecEmptySpec, VecU8HeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx2, hx8, hsret24⟩ => ?_
  subst hx8
  sym_stack_alloc 48
  sym_steps 5
  rw [hx2]
  sym_steps
  rw [ptsToU64_pair_eq]
  sym_stack_free
  sym_ret

theorem static_to_vec_nonempty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx
      (staticToVecNonemptySpec heap block srcPtr sretPtr dq bs
        physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_static_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_shim := hpl.ven_static_to_vec_shim
  have hven_alloc := hpl.ven_static_to_vec_alloc
  have hven_memcpy := hpl.ven_static_to_vec_memcpy
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticToVecNonemptySpec, VecU8HeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx1, hx2, hx8, hn1, hnMax, hsrc, hsret, hphys, hslots⟩ => ?_
  subst hx1 hx8
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 : (BitVec.ofNat 64 bs.length).getLsbD 63 = false := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps 5
  rw [hx2]
  sym_steps
  sym_branch hbr_z
  · exfalso
    simp only [beq_iff_eq] at hbr_z
    have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
    omega
  · sym_steps
    sym_call hshim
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
    · exfalso
      simp only [beq_iff_eq] at hbr_null
      exact hnew_nz hbr_null
    · sym_steps
      have hpure_cpy :
          bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
          newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
          rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hn_toNat]
        exact ⟨rfl, hnew_64, hsrc⟩
      conv =>
        arg 3
        rw [← hn_toNat]
      sym_call hmemcpy
      rw [hn_toNat]
      sym_steps
      rw [ptsToU64_pair_eq rb.x8]
      sym_stack_free
      sym_ret
      sym_pack_post [newPtr]

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

theorem static_to_mut_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx (staticToMutEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticToMutEmptySpec, BytesMutValOwn]
  refine reaches_pull_pure_4 fun ⟨hx2, hx8, hsret32⟩ => ?_
  subst hx8
  sym_stack_alloc 48
  sym_steps 5
  rw [hx2]
  sym_steps
  rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8]
  sym_stack_free
  sym_ret

theorem static_to_mut_nonempty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx
      (staticToMutNonemptySpec heap block srcPtr sretPtr dq bs
        physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_static_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_shim := hpl.ven_static_to_mut_shim
  have hven_alloc := hpl.ven_static_to_mut_alloc
  have hven_memcpy := hpl.ven_static_to_mut_memcpy
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [staticToMutNonemptySpec, BytesMutValOwn]
  refine reaches_pull_pure_4 fun ⟨hx1, hx2, hx8, hn1, hnMax, hsrc, hsret, hphys, hslots⟩ => ?_
  subst hx1 hx8
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps 5
  rw [hx2]
  sym_steps
  sym_branch hbr_z
  · exfalso
    simp only [beq_iff_eq] at hbr_z
    have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_z]; rfl
    omega
  · sym_steps
    sym_call hshim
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
    · exfalso
      simp only [beq_iff_eq] at hbr_null
      exact hnew_nz hbr_null
    · sym_steps
      have hpure_cpy :
          bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
          newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
          rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
        rw [hn_toNat]
        exact ⟨rfl, hnew_64, hsrc⟩
      conv =>
        arg 3
        rw [← hn_toNat]
      sym_call hmemcpy
      rw [hn_toNat]
      sym_steps
      rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8]
      sym_stack_free
      rw [← inline_data_zero_off_eq (BitVec.ofNat 64 bs.length)]
      sym_ret
      sym_pack_post [newPtr]

/-! ## 6. `promotable_is_unique` & `promotable_{odd,even}_drop` -/

theorem promotable_is_unique_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr dataVal : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx
      (promotableIsUniqueInlineSpec dataPtr dataVal dq) := by
  rw [hpl.sym_promotable_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableIsUniqueInlineSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hal, hbnd, hbit0⟩ => ?_
  subst hx0
  sym_steps
  sym_ret

theorem promotable_is_unique_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx
      (promotableIsUniqueArcSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  rw [hpl.sym_promotable_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableIsUniqueArcSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hal, hbnd, hbit0, hsh24⟩ => ?_
  subst hx0
  sym_steps
  sym_ret

theorem add_sub_cancel_off (origPtr : BitVec 64) (off : Nat) :
    (origPtr + BitVec.ofNat 64 off) - origPtr = BitVec.ofNat 64 off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem bv_add_ofNat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv_add_no_carry_of_lt64 {a b : Nat} (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat < 2 ^ 64 := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hab

theorem shared_plus16_mod8 {sharedPtr : BitVec 64}
    (hal : sharedPtr.toNat % 8 = 0) (hbnd : sharedPtr.toNat + 24 ≤ 2 ^ 64) :
    (sharedPtr + 16#64).toNat % 8 = 0 := by
  have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
  have hlt : sharedPtr.toNat + 16 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, h16, Nat.mod_eq_of_lt hlt]
  omega

theorem add_neg_one_eq_sub_one (x : BitVec 64) :
    x + 0xffffffffffffffff#64 = x - 1#64 := by
  have h : (0xffffffffffffffff#64 : BitVec 64) = -1#64 := rfl
  rw [h, BitVec.sub_eq_add_neg]

theorem promotable_odd_drop_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block dataVal (off + len) physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
      (promotableDropInlineSpec false heap block dataVal slicePtr off len
        physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_dealloc3 := hpl.ven_odd_drop_dealloc3
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableDropInlineSpec, Bool.false_eq_true, ↓reduceIte]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩ => ?_
  subst hsl
  subst hx0
  have hcap_b63 : (BitVec.ofNat 64 (off + len)).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off rb.x0 off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  have hsum := bv_add_ofNat_eq off len
  sym_branch hbr_ovf
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf
    omega
  · rw [hsum]
    sym_steps
    sym_stack_free
    sym_call hdealloc

theorem promotable_even_drop_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block (dataVal &&& 0xfffffffffffffffe#64) (off + len)
        physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (promotableDropInlineSpec true heap block dataVal slicePtr off len
        physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_dealloc3 := hpl.ven_even_drop_dealloc3
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableDropInlineSpec, ↓reduceIte]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩ => ?_
  subst hsl
  subst hx0
  have hcap_b63 : (BitVec.ofNat 64 (off + len)).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off (rb.x0 &&& 0xfffffffffffffffe#64) off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  have hsum := bv_add_ofNat_eq off len
  sym_branch hbr_ovf
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf
    omega
  · rw [hsum]
    sym_steps
    sym_stack_free
    sym_call hdealloc

theorem promotable_odd_drop_arc_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
      (promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  rw [hpl.sym_promotable_odd_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_ldadd := hpl.ven_odd_drop_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableDropArcDecSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hbit0, hal, hbnd, hrc_ne⟩ => ?_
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

theorem promotable_even_drop_arc_dec_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
  rw [hpl.sym_promotable_even_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_ldadd := hpl.ven_even_drop_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableDropArcDecSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hbit0, hal, hbnd, hrc_ne⟩ => ?_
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

theorem promotable_odd_drop_arc_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
      (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
        cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_ldadd := hpl.ven_odd_drop_ldadd
  have hven_d1 := hpl.ven_odd_drop_dealloc1
  have hven_d2 := hpl.ven_odd_drop_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableDropArcLastSpec, BytesSharedHeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hbit0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩ => ?_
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

theorem promotable_even_drop_arc_last_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
        cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_ldadd := hpl.ven_even_drop_ldadd
  have hven_d1 := hpl.ven_even_drop_dealloc1
  have hven_d2 := hpl.ven_even_drop_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableDropArcLastSpec, BytesSharedHeaderOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hbit0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩ => ?_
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

end LibsignalBinary.Proofs.Wire.BytesStaticPromotable
