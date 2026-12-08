/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import ProofLib
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Wire.WireV2Defs
import GeneratedLean.VDec.WireBytesFromVecDecomp
import GeneratedLean.VDec.WireBytesStaticToVecDecomp
import GeneratedLean.VDec.WireBytesStaticToMutDecomp
import GeneratedLean.VDec.WireBytesPromotableIsUniqueDecomp
import GeneratedLean.VDec.WireBytesPromotableOddDropDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenDropDecomp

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
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pers_dup false_elim
  bupd_frame_r roDataAtomLoaded_extract_sym_abs64
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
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
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3AtomId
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
open LibsignalBinary.Proofs.Wire.WireV2Defs (
  abiC abiSret fnSpecAt_of_abi liftFn_abi_liveVen
  argsMatch_c1 argsMatch_c3 argsMatch_sret1 argsMatch_sret3
  isAligned_X64_of_mod8 shared_plus_mod8
  ptsToU64_triple_to_uninit24 entails_pure_and_left ldadd8CallSpec
)
open GeneratedLean.VDec.WireBytesFromVecDecomp (
  wireBytesFromVecMachCFG wireBytesFromVecHints wireBytesFromVecIR wireBytesFromVec_decompiled
)
open GeneratedLean.VDec.WireBytesStaticToVecDecomp (
  wireBytesStaticToVecMachCFG wireBytesStaticToVecHints wireBytesStaticToVecIR
  wireBytesStaticToVec_decompiled
)
open GeneratedLean.VDec.WireBytesStaticToMutDecomp (
  wireBytesStaticToMutMachCFG wireBytesStaticToMutHints wireBytesStaticToMutIR
  wireBytesStaticToMut_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableIsUniqueDecomp (
  wireBytesPromotableIsUniqueMachCFG wireBytesPromotableIsUniqueHints
  wireBytesPromotableIsUniqueIR wireBytesPromotableIsUnique_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableOddDropDecomp (
  wireBytesPromotableOddDropMachCFG wireBytesPromotableOddDropHints
  wireBytesPromotableOddDropIR wireBytesPromotableOddDrop_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenDropDecomp (
  wireBytesPromotableEvenDropMachCFG wireBytesPromotableEvenDropHints
  wireBytesPromotableEvenDropIR wireBytesPromotableEvenDrop_decompiled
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
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  WireV2Defs.ptsToU64_to_uninit8 addr v

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) :=
  WireV2Defs.ptsToU64_pair_eq addr a b

theorem ptsToU64_pair_at8_eq (addr a b : BitVec 64) :
    ptsTo (addr + 8#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 8#64) .full a ∗ ptsToU64 (addr + 16#64) .full b) := by
  rw [WireV2Defs.ptsToU64_pair_eq, BitVec.add_assoc]; rfl

theorem ptsToU64_pair_at16_eq (addr a b : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 16#64) .full a ∗ ptsToU64 (addr + 24#64) .full b) :=
  WireV2Defs.ptsToU64_pair_at16_eq addr a b

theorem bytesSharedHeader_to_uninit24 (addr bufPtr cap refCnt : BitVec 64) :
    BytesSharedHeaderOwn addr bufPtr cap refCnt ⊢ |==> ptsToUninit addr 24 :=
  ptsToU64_triple_to_uninit24 addr bufPtr cap refCnt

theorem reaches_bupd_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre P Q Rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Pre ⊢ P ∗ Rest) (hupd : P ⊢ |==> Q)
    (hk : Reaches onExit pc (Q ∗ Rest) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left
      (Entails.trans (AtomSep.sepConj_mono hupd Entails.rfl) (bupd_frame_r Q Rest)) hk)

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
    (sharedPtr + 16#64).toNat % 8 = 0 :=
  shared_plus_mod8 (k := 16) (by decide) hal (by omega)

theorem add_neg_one_eq_sub_one (x : BitVec 64) :
    x + 0xffffffffffffffff#64 = x - 1#64 :=
  WireV2Defs.add_neg_one_eq_sub_one x

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5) := by
  have hd : P ⊢ P ∗ P := Entails.of_eq (pers_dup P)
  refine Entails.trans hd (Entails.trans (AtomSep.sepConj_mono h1 hd) ?_)
  refine AtomSep.sepConj_mono Entails.rfl (Entails.trans (AtomSep.sepConj_mono h2 hd) ?_)
  refine AtomSep.sepConj_mono Entails.rfl (Entails.trans (AtomSep.sepConj_mono h3 hd) ?_)
  exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono h4 h5)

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

private theorem fromVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesFromVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id off = none := by
  intro off hoff
  rw [show wireBytesFromVecMachCFG.liveCallOffsets = [0x5c, 0x68] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl
  · exact hpl.ven_from_vec_shim
  · exact hpl.ven_from_vec_alloc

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
  let spec := bytesFromVecEmptySpec pl vecPtr bufPtr sretPtr dq
  refine liftFn_abi_liveVen _ wireBytesFromVecMachCFG wireBytesFromVecHints wireBytesFromVecIR
    spec (abiSret 1 spec) 0 hcode (fromVec_liveVen hpl) wireBytesFromVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, bytesFromVecEmptySpec, wireBytesFromVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, rfl⟩ := argsMatch_sret1 hmatch
  dsimp only [spec, bytesFromVecEmptySpec, VecU8HeaderOwn, BytesValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesFromVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hcap [hptr hlen]] hsret]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx8, hvec24, hsret32⟩; subst hx0 hx8
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  wp_branch hbr_z
  · wp_steps
    rw [show wireBytesFromVecMachCFG.symSigs[4]? =
        some (.atom lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3AtomId 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]
    wp_steps
    wp_ret
  · exfalso; simp at hbr_z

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
  let spec := bytesFromVecEvenSpec pl vecPtr bufPtr sretPtr len dq
  refine liftFn_abi_liveVen _ wireBytesFromVecMachCFG wireBytesFromVecHints wireBytesFromVecIR
    spec (abiSret 1 spec) 0 hcode (fromVec_liveVen hpl) wireBytesFromVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, bytesFromVecEvenSpec, wireBytesFromVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, rfl⟩ := argsMatch_sret1 hmatch
  dsimp only [spec, bytesFromVecEvenSpec, VecU8HeaderOwn, BytesValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesFromVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hcap [hptr hlen]] hsret]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx8, hlen_nz, hbit0, hvec24, hsret32⟩; subst hx0 hx8
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  wp_branch hbr_z
  · exfalso; exact hlen_nz (beq_iff_eq.mp hbr_z)
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_ret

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
  let spec := bytesFromVecOddSpec pl vecPtr bufPtr sretPtr len dq
  refine liftFn_abi_liveVen _ wireBytesFromVecMachCFG wireBytesFromVecHints wireBytesFromVecIR
    spec (abiSret 1 spec) 0 hcode (fromVec_liveVen hpl) wireBytesFromVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, bytesFromVecOddSpec, wireBytesFromVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, rfl⟩ := argsMatch_sret1 hmatch
  dsimp only [spec, bytesFromVecOddSpec, VecU8HeaderOwn, BytesValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesFromVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hcap [hptr hlen]] hsret]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx8, hlen_nz, hbit0, hvec24, hsret32⟩; subst hx0 hx8
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  wp_branch hbr_z
  · exfalso; exact hlen_nz (beq_iff_eq.mp hbr_z)
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_ret
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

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
  let spec := bytesFromVecSharedSpec pl heap block vecPtr bufPtr sretPtr cap len dq
    physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 allocSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  refine liftFn_abi_liveVen _ wireBytesFromVecMachCFG wireBytesFromVecHints wireBytesFromVecIR
    spec (abiSret 1 spec) allocStackNeed hcode (fromVec_liveVen hpl) wireBytesFromVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, bytesFromVecSharedSpec, wireBytesFromVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, rfl⟩ := argsMatch_sret1 hmatch
  dsimp only [spec, bytesFromVecSharedSpec, VecU8HeaderOwn, BytesValOwn, BytesSharedHeaderOwn,
    abiSret, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals,
    VDec.V2.abiValOfVal, List.map, wireBytesFromVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hcap [hptr hlen]] [hsret hheap]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx8, hne, hvec24, hsret32, hphys, hslots⟩
  subst hx0 hx8
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    wp_call (abiC 0 0 rustNoAllocShimSpec)
    dsimp only [abiC, rustNoAllocShimSpec]
    iSplitL []; · iPureIntro
    iIntros _
    wp_steps
    wp_call (abiC 2 1 allocSpec)
    · exact Nat.le_refl _
    dsimp only [abiC, allocSpec, rdlAllocSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hheap]
    · iSplit
      · exact ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
      · iFrame
    iIntros %sharedPtr [hsh_p [hu24 [hblk hheap']]]
    iDestruct hsh_p as %hsh_p; rcases hsh_p with ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
    rw [show (BitVec.zeroExtend 64 0x18#32).toNat = 24 from rfl] at hsh_va hsh_64 ⊢
    wp_steps
    wp_branch hbr_null
    · exfalso; exact hsh_nz (beq_iff_eq.mp hbr_null)
    wp_steps
    rw [show wireBytesFromVecMachCFG.symSigs[3]? =
        some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]
    wp_steps
    wp_ret
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    iExists sharedPtr
    iSplit; · exact ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
    iFrame!
  · exfalso; simp at hbr_ne; exact hne hbr_ne

/-! ## 5. `static_to_vec` & `static_to_mut` (Empty and Non-Empty) -/

private theorem staticToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesStaticToVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom.id off = none := by
  intro off hoff
  rw [show wireBytesStaticToVecMachCFG.liveCallOffsets = [0x24, 0x34, 0x48] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_static_to_vec_shim
  · exact hpl.ven_static_to_vec_alloc
  · exact hpl.ven_static_to_vec_memcpy

theorem static_to_vec_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx (staticToVecEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := staticToVecEmptySpec sretPtr
  refine liftFn_abi_liveVen _ wireBytesStaticToVecMachCFG wireBytesStaticToVecHints
    wireBytesStaticToVecIR spec (abiSret 3 spec) 0 hcode (staticToVec_liveVen hpl)
    wireBytesStaticToVec_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, staticToVecEmptySpec, wireBytesStaticToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, staticToVecEmptySpec, VecU8HeaderOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesStaticToVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre hsret] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx2, hx8, hsret24⟩; subst hx2 hx8
  wp_steps
  wp_branch hbr63
  · exfalso; simp at hbr63
  wp_steps
  wp_branch hbr_z
  · wp_steps
    wp_ret
  · exfalso; simp at hbr_z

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
  let spec := staticToVecNonemptySpec heap block srcPtr sretPtr dq bs physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 allocSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hmcV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (abiC 3 1 (memcpyUninitSpec dq bs)) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy
  refine liftFn_abi_liveVen _ wireBytesStaticToVecMachCFG wireBytesStaticToVecHints
    wireBytesStaticToVecIR spec (abiSret 3 spec) allocStackNeed hcode (staticToVec_liveVen hpl)
    wireBytesStaticToVec_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, staticToVecNonemptySpec, wireBytesStaticToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, staticToVecNonemptySpec, VecU8HeaderOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesStaticToVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hsrc [hsret hheap]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx1, hx2, hx8, hn1, hnMax, hsrcB, hsretB, hphys, hslots⟩
  subst hx1 hx2 hx8
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_b63 : (BitVec.ofNat 64 bs.length).getLsbD 63 = false := getLsbD_63_false_of_lt hn_lt63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hmcV2) with [#hctx] as #hmcC
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hn_b63; simp [hn_b63] at hbr63
  wp_steps
  wp_branch hbr_z
  · exfalso
    have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [beq_iff_eq.mp hbr_z]; rfl
    omega
  wp_steps
  wp_call (abiC 0 0 rustNoAllocShimSpec)
  dsimp only [abiC, rustNoAllocShimSpec]
  iSplitL []; · iPureIntro
  iIntros _
  wp_steps
  wp_call (abiC 2 1 allocSpec)
  · exact Nat.le_refl _
  dsimp only [abiC, allocSpec, rdlAllocSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hheap]
  · iSplit
    · rw [hn_toNat]
      exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; exact hn1, hphys, hslots⟩
    · iFrame
  iIntros %newPtr [hnew_p [huninit [hblk hheap']]]
  iDestruct hnew_p as %hnew_p; rcases hnew_p with ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
  rw [hn_toNat] at hnew_va hnew_64
  wp_steps
  wp_branch hbr_null
  · exfalso; exact hnew_nz (beq_iff_eq.mp hbr_null)
  wp_steps
  wp_call (abiC 3 1 (memcpyUninitSpec dq bs))
  dsimp only [abiC, memcpyUninitSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [huninit hsrc]
  · iSplit
    · rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrcB⟩
    · iFrame
  iIntros %_mc [hnew_bs hsrc']
  wp_steps
  wp_ret
  dsimp only [ptsToU64]
  rw [hn_toNat]
  iExists newPtr
  iSplit; · exact ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
  iFrame!

private theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

private theorem staticToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesStaticToMutMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom.id off = none := by
  intro off hoff
  rw [show wireBytesStaticToMutMachCFG.liveCallOffsets = [0x20, 0x2c, 0x40] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_static_to_mut_shim
  · exact hpl.ven_static_to_mut_alloc
  · exact hpl.ven_static_to_mut_memcpy

theorem static_to_mut_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx (staticToMutEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := staticToMutEmptySpec sretPtr
  refine liftFn_abi_liveVen _ wireBytesStaticToMutMachCFG wireBytesStaticToMutHints
    wireBytesStaticToMutIR spec (abiSret 3 spec) 0 hcode (staticToMut_liveVen hpl)
    wireBytesStaticToMut_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, staticToMutEmptySpec, wireBytesStaticToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, staticToMutEmptySpec, BytesMutValOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesStaticToMutIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre hsret] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx2, hx8, hsret32⟩; subst hx2 hx8
  wp_steps
  wp_branch hbr_z
  · wp_steps
    wp_jump
    wp_steps
    wp_ret
  · exfalso; simp at hbr_z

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
  let spec := staticToMutNonemptySpec heap block srcPtr sretPtr dq bs physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 allocSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hmcV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (abiC 3 1 (memcpyUninitSpec dq bs)) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy
  refine liftFn_abi_liveVen _ wireBytesStaticToMutMachCFG wireBytesStaticToMutHints
    wireBytesStaticToMutIR spec (abiSret 3 spec) allocStackNeed hcode (staticToMut_liveVen hpl)
    wireBytesStaticToMut_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, staticToMutNonemptySpec, wireBytesStaticToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, staticToMutNonemptySpec, BytesMutValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesStaticToMutIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hsrc [hsret hheap]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx1, hx2, hx8, hn1, hnMax, hsrcB, hsretB, hphys, hslots⟩
  subst hx1 hx2 hx8
  have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
  have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hmcV2) with [#hctx] as #hmcC
  wp_steps
  wp_branch hbr_z
  · exfalso
    have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [beq_iff_eq.mp hbr_z]; rfl
    omega
  wp_steps
  wp_call (abiC 0 0 rustNoAllocShimSpec)
  dsimp only [abiC, rustNoAllocShimSpec]
  iSplitL []; · iPureIntro
  iIntros _
  wp_steps
  wp_call (abiC 2 1 allocSpec)
  · exact Nat.le_refl _
  dsimp only [abiC, allocSpec, rdlAllocSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hheap]
  · iSplit
    · rw [hn_toNat]
      exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; exact hn1, hphys, hslots⟩
    · iFrame
  iIntros %newPtr [hnew_p [huninit [hblk hheap']]]
  iDestruct hnew_p as %hnew_p; rcases hnew_p with ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
  rw [hn_toNat] at hnew_va hnew_64
  wp_steps
  wp_branch hbr_null
  · exfalso; exact hnew_nz (beq_iff_eq.mp hbr_null)
  wp_steps
  wp_call (abiC 3 1 (memcpyUninitSpec dq bs))
  dsimp only [abiC, memcpyUninitSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [huninit hsrc]
  · iSplit
    · rw [hn_toNat]; exact ⟨rfl, hnew_64, hsrcB⟩
    · iFrame
  iIntros %_mc [hnew_bs hsrc']
  wp_jump
  wp_steps
  wp_ret
  dsimp only [ptsToU64]
  rw [hn_toNat,
      show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
      show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_off_eq]
  iExists newPtr
  iSplit; · exact ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
  iFrame!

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
  let spec := promotableIsUniqueInlineSpec dataPtr dataVal dq
  refine liftFn_abi_liveVen _ wireBytesPromotableIsUniqueMachCFG wireBytesPromotableIsUniqueHints
    wireBytesPromotableIsUniqueIR spec (abiC 1 1 spec) 0 hcode (fun _ h => by cases h)
    wireBytesPromotableIsUnique_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableIsUniqueInlineSpec, wireBytesPromotableIsUniqueHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, promotableIsUniqueInlineSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableIsUniqueIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre hdata] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hal, hbnd, hbit0⟩; subst hx0
  have _ := isAligned_X64_of_mod8 hal
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_ret
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

theorem promotable_is_unique_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx
      (promotableIsUniqueArcSpec dataPtr sharedPtr refCnt dqData dqRc) := by
  rw [hpl.sym_promotable_is_unique]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableIsUniqueArcSpec dataPtr sharedPtr refCnt dqData dqRc
  refine liftFn_abi_liveVen _ wireBytesPromotableIsUniqueMachCFG wireBytesPromotableIsUniqueHints
    wireBytesPromotableIsUniqueIR spec (abiC 1 1 spec) 0 hcode (fun _ h => by cases h)
    wireBytesPromotableIsUnique_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableIsUniqueArcSpec, wireBytesPromotableIsUniqueHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, rfl⟩ := argsMatch_c1 hmatch
  dsimp only [spec, promotableIsUniqueArcSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableIsUniqueIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hdata hrc]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hal, hbnd, hbit0, hsh24⟩; subst hx0
  have _ := isAligned_X64_of_mod8 hal
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_ret

private theorem oddDrop_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableOddDropMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableOddDropMachCFG.liveCallOffsets = [0x24, 0x44, 0x60, 0x84] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl
  · exact hpl.ven_odd_drop_ldadd
  · exact hpl.ven_odd_drop_dealloc1
  · exact hpl.ven_odd_drop_dealloc2
  · exact hpl.ven_odd_drop_dealloc3

private theorem evenDrop_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableEvenDropMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableEvenDropMachCFG.liveCallOffsets = [0x24, 0x44, 0x60, 0x88] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl
  · exact hpl.ven_even_drop_ldadd
  · exact hpl.ven_even_drop_dealloc1
  · exact hpl.ven_even_drop_dealloc2
  · exact hpl.ven_even_drop_dealloc3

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
  let spec := promotableDropInlineSpec false heap block dataVal slicePtr off len
    physAvail slotsAvail freeStackNeed
  let dSpec := freeBlockBudgetSpec heap block dataVal (off + len) physAvail slotsAvail freeStackNeed
  have hdeallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 dSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc
  refine liftFn_abi_liveVen _ wireBytesPromotableOddDropMachCFG wireBytesPromotableOddDropHints
    wireBytesPromotableOddDropIR spec (abiC 3 0 spec) freeStackNeed hcode (oddDrop_liveVen hpl)
    wireBytesPromotableOddDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropInlineSpec, wireBytesPromotableOddDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropInlineSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddDropIR, VDec.IR.allocasUninit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iIntros [#hctx [[hpre [hu [hblk hheap]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩
  subst hx0 hx1 hx2 hsl
  iDestruct (hdeallocV2) with [#hctx] as #hdC
  have hcap_b63 : (BitVec.ofNat 64 (off + len)).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off a0 off] at hbr_ovf; simp at hbr_ovf; omega
    wp_steps
    wp_branch hbr63
    · exfalso
      rw [add_sub_cancel_off a0 off, bv_add_ofNat_eq] at hbr63
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hcap_b63; simp [hcap_b63] at hbr63
    wp_steps
    rw [add_sub_cancel_off a0 off, bv_add_ofNat_eq]
    wp_tail_call (abiC 3 0 dSpec)
    · dsimp only [dSpec, freeBlockBudgetSpec, abiC, CallSig.c, wireBytesPromotableOddDropHints]; omega
    dsimp only [abiC, dSpec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu hblk hheap]
    · iSplit
      · exact ⟨rfl, hnz⟩
      · iFrame
    iIntros %_ret hpost
    iFrame
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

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
  let spec := promotableDropInlineSpec true heap block dataVal slicePtr off len
    physAvail slotsAvail freeStackNeed
  let dSpec := freeBlockBudgetSpec heap block (dataVal &&& 0xfffffffffffffffe#64) (off + len)
    physAvail slotsAvail freeStackNeed
  have hdeallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 dSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenDropMachCFG wireBytesPromotableEvenDropHints
    wireBytesPromotableEvenDropIR spec (abiC 3 0 spec) freeStackNeed hcode (evenDrop_liveVen hpl)
    wireBytesPromotableEvenDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropInlineSpec, wireBytesPromotableEvenDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropInlineSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenDropIR, VDec.IR.allocasUninit]
  simp only [↓reduceIte]
  iIntros [#hctx [[hpre [hu [hblk hheap]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩
  subst hx0 hx1 hx2 hsl
  iDestruct (hdeallocV2) with [#hctx] as #hdC
  have hcap_b63 : (BitVec.ofNat 64 (off + len)).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off] at hbr_ovf; simp at hbr_ovf; omega
    wp_steps
    wp_branch hbr63
    · exfalso
      rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off, bv_add_ofNat_eq] at hbr63
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hcap_b63; simp [hcap_b63] at hbr63
    wp_steps
    rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off, bv_add_ofNat_eq]
    wp_tail_call (abiC 3 0 dSpec)
    · dsimp only [dSpec, freeBlockBudgetSpec, abiC, CallSig.c, wireBytesPromotableEvenDropHints]; omega
    dsimp only [abiC, dSpec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu hblk hheap]
    · iSplit
      · exact ⟨rfl, hnz⟩
      · iFrame
    iIntros %_ret hpost
    iFrame
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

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
  let spec := promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesPromotableOddDropMachCFG wireBytesPromotableOddDropHints
    wireBytesPromotableOddDropIR spec (abiC 3 0 spec) 0 hcode (oddDrop_liveVen hpl)
    wireBytesPromotableOddDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropArcDecSpec, wireBytesPromotableOddDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropArcDecSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse hrc]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hbit0, hal, hbnd, hrc_ne⟩; subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  iDestruct (hldV2) with [#hctx] as #hldC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; subst hrv_p
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    wp_ret
    rw [add_neg_one_eq_sub_one rv]
    iFrame
  · exfalso; simp at hbr_ne; exact hrc_ne hbr_ne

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
  let spec := promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_rel") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenDropMachCFG wireBytesPromotableEvenDropHints
    wireBytesPromotableEvenDropIR spec (abiC 3 0 spec) 0 hcode (evenDrop_liveVen hpl)
    wireBytesPromotableEvenDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropArcDecSpec, wireBytesPromotableEvenDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropArcDecSpec, abiC, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse hrc]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hbit0, hal, hbnd, hrc_ne⟩; subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  iDestruct (hldV2) with [#hctx] as #hldC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; subst hrv_p
  wp_steps
  wp_branch hbr_ne
  · wp_steps
    wp_ret
    rw [add_neg_one_eq_sub_one rv]
    iFrame
  · exfalso; simp at hbr_ne; exact hrc_ne hbr_ne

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
  let spec := promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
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
  refine liftFn_abi_liveVen _ wireBytesPromotableOddDropMachCFG wireBytesPromotableOddDropHints
    wireBytesPromotableOddDropIR spec (abiC 3 0 spec) freeStackNeed hcode (oddDrop_liveVen hpl)
    wireBytesPromotableOddDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropArcLastSpec, wireBytesPromotableOddDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropArcLastSpec, BytesSharedHeaderOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableOddDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hbuf [hcap hrc]] [hubuf [hblkbuf [hblksh hheap]]]]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hbit0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  have _ := isAligned_X64_of_mod8 hal16
  have hcap_b63 : (BitVec.ofNat 64 cap).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  iDestruct (hldV2) with [#hctx] as #hldC
  iDestruct (hd1V2) with [#hctx] as #hd1C
  iDestruct (hd2V2) with [#hctx] as #hd2C
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; subst hrv_p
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
  iSplitL [hubuf hblkbuf hheap]
  · iSplit
    · exact ⟨rfl, hbuf_nz⟩
    · iFrame
  iIntros hheap'
  wp_steps
  iCombine hcap hrc' as hcap_rc
  iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a0 bufPtr (BitVec.ofNat 64 cap) (1#64 + 0xffffffffffffffff#64))
    with [hhdr] as hush
  wp_tail_call (abiC 3 0 d2Spec)
  · dsimp only [d2Spec, freeBlockBudgetSpec, abiC, CallSig.c, wireBytesPromotableOddDropHints]; omega
  dsimp only [abiC, d2Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblksh hheap']
  · iSplit
    · exact ⟨rfl, hsh_nz⟩
    · iFrame
  iIntros %_ret hheap''
  iFrame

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
  let spec := promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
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
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenDropMachCFG wireBytesPromotableEvenDropHints
    wireBytesPromotableEvenDropIR spec (abiC 3 0 spec) freeStackNeed hcode (evenDrop_liveVen hpl)
    wireBytesPromotableEvenDrop_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableDropArcLastSpec, wireBytesPromotableEvenDropHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, rfl⟩ := argsMatch_c3 hmatch
  dsimp only [spec, promotableDropArcLastSpec, BytesSharedHeaderOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableEvenDropIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hbuf [hcap hrc]] [hubuf [hblkbuf [hblksh hheap]]]]]] _]]
  iDestruct hpre as %hpre; rcases hpre with ⟨hx0, hbit0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩
  subst hx0
  have hal16 := shared_plus16_mod8 hal hbnd
  have _ := isAligned_X64_of_mod8 hal16
  have hcap_b63 : (BitVec.ofNat 64 cap).getLsbD 63 = false := getLsbD_63_false_of_lt hcap63
  iDestruct (hldV2) with [#hctx] as #hldC
  iDestruct (hd1V2) with [#hctx] as #hd1C
  iDestruct (hd2V2) with [#hctx] as #hd2C
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_call ldSpec
  dsimp only [ldSpec, ldadd8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; subst hrv_p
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
  iSplitL [hubuf hblkbuf hheap]
  · iSplit
    · exact ⟨rfl, hbuf_nz⟩
    · iFrame
  iIntros hheap'
  wp_steps
  iCombine hcap hrc' as hcap_rc
  iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a0 bufPtr (BitVec.ofNat 64 cap) (1#64 + 0xffffffffffffffff#64))
    with [hhdr] as hush
  wp_tail_call (abiC 3 0 d2Spec)
  · dsimp only [d2Spec, freeBlockBudgetSpec, abiC, CallSig.c, wireBytesPromotableEvenDropHints]; omega
  dsimp only [abiC, d2Spec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblksh hheap']
  · iSplit
    · exact ⟨rfl, hsh_nz⟩
    · iFrame
  iIntros %_ret hheap''
  iFrame

end LibsignalBinary.Proofs.Wire.BytesStaticPromotable
