/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.WireV5BytesAbortDecomp
import GeneratedLean.VDec.WireV5BytesPanicAdvanceDecomp
import GeneratedLean.VDec.WireV5BytesFromVecDecomp
import GeneratedLean.VDec.WireV5BytesStaticToVecDecomp
import GeneratedLean.VDec.WireV5BytesStaticToMutDecomp
import GeneratedLean.VDec.WireV5BytesPromotableIsUniqueDecomp
import GeneratedLean.VDec.WireV5BytesPromotableOddDropDecomp
import GeneratedLean.VDec.WireV5BytesPromotableEvenDropDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `bytes` Static, Vtable, `From<Vec<u8>>`, `is_unique`, and `drop` Proofs (`Wire.BytesStaticPromotable`)

Proves the first 21 contracts of `WireBytesContracts` (`LibsignalBinary`) via ProofLib V5:
- `.rodata` vtables (`PROMOTABLE_EVEN_VTABLE`, `PROMOTABLE_ODD_VTABLE`, `bytes_mut::SHARED_VTABLE`),
- diverging helpers (`bytes::abort`, `bytes::panic_advance`),
- `<Bytes as From<Vec<u8>>>::from` (empty, even inline, odd inline, shared `Arc`),
- `static_to_vec` and `static_to_mut` (empty and non-empty),
- `promotable_is_unique` (inline and `Arc`) and `promotable_{odd,even}_drop` (inline, `Arc` dec, `Arc` last).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesStaticPromotable
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded false_elim bupd_frame_r
  roDataAtomLoaded_extract_sym_abs64)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId CallConv CallConvId CallConvTable MemW Op SymId Term V4CallSpec V4Fn Val
  envGet envGetList wpOps wpTerm)
open ProofLib.V4.Tactics (wpOps_assert_erased)
open ProofLib.Arm64.V4 (Arm64AbiLowerSoundTermNoTpidrWith Arm64AtomCalleeDesc Arm64AtomHints
  Arm64EnvCtx Arm64Loc AtomLiveVeneersLoaded FrameChunksAbLayout aapcs64CallConv
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers arm64V4Arch
  atomLiveVeneersLoaded_of_relocs callConvToCallSig? checkArm64Atom fnUsesTlsBase)
open ProofLib.Arm64.V4.V4CallSpec (toCallSpec)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtCallee aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  abiCallOk_of_wpProgCall_sret_first arm64ExtSound_empty arm64ExtSound_withCall
  arm64ProgLinked_empty arm64ProgLinked_midFn_ext arm64WpProgTerm_tailCall_ext
  arm64WpProgTerm_tailCall_ext_bupd matchGprList)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym divergeSpec
  rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (panicFmtSym aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvCs4UbzI4zCyis_5bytes5abortAtom rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom
  rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3AtomId lanon_e60681f8ad92655ef3bad5a7b9d4cd97_6AtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_9AtomId lanon_e60681f8ad92655ef3bad5a7b9d4cd97_10AtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_11AtomId lanon_e60681f8ad92655ef3bad5a7b9d4cd97_12AtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_47AtomId lanon_e60681f8ad92655ef3bad5a7b9d4cd97_48AtomId
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_76AtomId str1_1_off6dAtomId)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesAbortSym bytesPanicAdvanceSym bytesFromVecSym bytesStaticToVecSym bytesStaticToMutSym
  promotableEvenVtableSym promotableOddVtableSym promotableIsUniqueSym
  promotableOddDropSym promotableEvenDropSym promotableOddCloneSym promotableEvenCloneSym
  promotableOddToVecSym promotableEvenToVecSym promotableOddToMutSym promotableEvenToMutSym
  bytesMutSharedVtableSym sharedVIsUniqueSym sharedVDropSym sharedVCloneSym sharedVToMutSym
  sharedVToVecSym ldadd8RelSym WireBytesPlacement WireBytesLoadedCtx BytesVtableSlotsLoaded
  PromotableEvenVtableLoaded PromotableOddVtableLoaded BytesMutSharedVtableLoaded VecU8HeaderOwn
  BytesValOwn BytesSharedHeaderOwn BytesMutValOwn bytesMutOrigCapRepr bytesMutInlineData
  bytesFromVecEmptySpec bytesFromVecEvenSpec bytesFromVecOddSpec bytesFromVecSharedSpec
  staticToVecEmptySpec staticToVecNonemptySpec staticToMutEmptySpec staticToMutNonemptySpec
  promotableIsUniqueInlineSpec promotableIsUniqueArcSpec promotableDropInlineSpec
  promotableDropArcDecSpec promotableDropArcLastSpec)
open GeneratedLean.VDec.WireV5BytesAbortDecomp (bytesAbort_hints bytesAbort_l2 bytesAbort_lowerSoundWith)
open GeneratedLean.VDec.WireV5BytesPanicAdvanceDecomp (bytesPanicAdvance_hints bytesPanicAdvance_l2 bytesPanicAdvance_lowerSoundWith)
open GeneratedLean.VDec.WireV5BytesFromVecDecomp (bytesFromVec_cc bytesFromVec_ccTable bytesFromVec_hints bytesFromVec_l1)
open GeneratedLean.VDec.WireV5BytesStaticToVecDecomp (bytesStaticToVec_cc bytesStaticToVec_ccTable bytesStaticToVec_hints bytesStaticToVec_l1)
open GeneratedLean.VDec.WireV5BytesStaticToMutDecomp (bytesStaticToMut_cc bytesStaticToMut_ccTable bytesStaticToMut_hints bytesStaticToMut_l1)
open GeneratedLean.VDec.WireV5BytesPromotableIsUniqueDecomp (bytesPromotableIsUnique_ccTable bytesPromotableIsUnique_hints bytesPromotableIsUnique_l2 bytesPromotableIsUnique_lowerSoundWith)
open GeneratedLean.VDec.WireV5BytesPromotableOddDropDecomp (bytesPromotableOddDrop_cc bytesPromotableOddDrop_ccTable bytesPromotableOddDrop_hints bytesPromotableOddDrop_l1)
open GeneratedLean.VDec.WireV5BytesPromotableEvenDropDecomp (bytesPromotableEvenDrop_cc bytesPromotableEvenDrop_ccTable bytesPromotableEvenDrop_hints bytesPromotableEvenDrop_l1)

/-! ## 1. Shared Pure & Spatial Helpers (Re-used Across `Bytes` Modules) -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hn]

theorem ptsToU64_to_uninit8 (addr v : BitVec 64) : ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  AtomSep.ptsToU64_to_uninit addr v

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  unfold ptsToU64; rw [AtomSep.ptsTo_append (by simp), ProofLib.Core.V5.leBytes64_len]

theorem ptsToU64_pair_at8_eq (addr a b : BitVec 64) :
    ptsTo (addr + 8#64) .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 (addr + 8#64) .full a ∗ ptsToU64 (addr + 16#64) .full b) := by
  rw [ptsToU64_pair_eq, BitVec.add_assoc]; rfl

theorem ptsToU64_pair_at16_eq (addr a b : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 (addr + 16#64) .full a ∗ ptsToU64 (addr + 24#64) .full b) := by
  rw [ptsToU64_pair_eq, BitVec.add_assoc]; rfl

private theorem ptsToU64_triple_to_uninit24 (addr a b c : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗ ptsToU64 (addr + 16#64) .full c) ⊢ |==> ptsToUninit addr 24 := by
  have h1 := (ptsToU64_pair_eq addr a b).symm
  have h2 : (ptsTo addr .full (leBytes64 a ++ leBytes64 b) ∗ ptsToU64 (addr + 16#64) .full c) =
      ptsTo addr .full ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c) := by
    symm; unfold ptsToU64
    rw [AtomSep.ptsTo_append (by simp), List.length_append, ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes64_len]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) ∗ ptsToU64 (addr + 16#64) .full c) ?_
  rw [h1, h2]
  exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo_len (L := arm64V4Arch.logic) addr _ 24 (by simp)

theorem bytesSharedHeader_to_uninit24 (addr bufPtr cap refCnt : BitVec 64) :
    BytesSharedHeaderOwn addr bufPtr cap refCnt ⊢ |==> ptsToUninit addr 24 :=
  ptsToU64_triple_to_uninit24 addr bufPtr cap refCnt

theorem reaches_bupd_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre P Q Rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Pre ⊢ P ∗ Rest) (hupd : P ⊢ |==> Q) (hk : Reaches onExit pc (Q ∗ Rest) post) : Reaches onExit pc Pre post :=
  Reaches.mono_pre hperm (Reaches.bupd_left (Entails.trans (AtomSep.sepConj_mono hupd Entails.rfl) (bupd_frame_r Q Rest)) hk)

theorem add_sub_cancel_off (origPtr : BitVec 64) (off : Nat) :
    (origPtr + BitVec.ofNat 64 off) - origPtr = BitVec.ofNat 64 off := by rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem bv_add_ofNat_eq (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv_add_no_carry_of_lt64 {a b : Nat} (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat < 2 ^ 64 := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hab

theorem shared_plus16_mod8 {sharedPtr : BitVec 64} (hal : sharedPtr.toNat % 8 = 0) (hbnd : sharedPtr.toNat + 24 ≤ 2 ^ 64) :
    (sharedPtr + 16#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (16 : Nat) % 2 ^ 64 = 16 by decide]
  rw [Nat.mod_eq_of_lt (a := sharedPtr.toNat + 16) (b := 2 ^ 64) (by omega)]; omega

theorem add_neg_one_eq_sub_one (x : BitVec 64) : x + 0xffffffffffffffff#64 = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-! ## 1b. Private ProofLib V5 Infrastructure -/

private theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) : P ⊢ Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5 := by
  have hdup : ∀ {A B : SepProp}, (P ⊢ A) → (P ⊢ B) → (P ⊢ A ∗ B) := fun ha hb =>
    Entails.trans (by rw [← AtomSep.pers_dup P]; exact Entails.rfl) (AtomSep.sepConj_mono ha hb)
  exact hdup h1 (hdup h2 (hdup h3 (hdup h4 h5)))

private theorem and1_eq_zero_of_lsb_false {x : BitVec 64} (h : x.getLsbD 0 = false) : x &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  cases i with | zero => simpa [BitVec.getLsbD_eq_getElem] using h | succ _ => simp [Nat.testBit_succ]

private theorem and1_ne_zero_of_lsb_true {x : BitVec 64} (h : x.getLsbD 0 = true) : x &&& 1#64 ≠ 0#64 := by
  intro heq; have h0 := congrArg (fun v : BitVec 64 => v.getLsbD 0) heq; rw [BitVec.getLsbD_and, h] at h0; simp at h0

private theorem and63_eq_zero_of_lsb_false {x : BitVec 64} (h : x.getLsbD 63 = false) :
    x &&& 9223372036854775808#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i; rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  by_cases hi : i = 63
  · subst hi; simp [BitVec.getLsbD_eq_getElem] at h; simp [h]
  · rw [show (9223372036854775808 : Nat) = 2 ^ 63 by decide, Nat.testBit_two_pow]; simp [Ne.symm hi]

private theorem and7_eq_zero_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) : x &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simpa [Nat.and_two_pow_sub_one_eq_mod x.toNat 3] using h

private def patchDeadHints (deadOffs : List Nat) (dropAlloca : Bool) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with chunks := if dropAlloca then h.chunks.map (fun | .localAlloca _ sz => .pad sz | c => c) else h.chunks
           spills := if dropAlloca then [] else h.spills
           blocks := h.blocks.map fun b => if deadOffs.contains b.off then { b with dead := true } else b }

private def patchDeadFn (deadOffs : List Nat) (dropAlloca : Bool) (h : Arm64AtomHints) (fn : V4Fn) : V4Fn :=
  { fn with allocas := if dropAlloca then [] else fn.allocas
            blocks := (h.blocks.zip fn.blocks).map fun (bh, b) =>
              if deadOffs.contains bh.off then { b with ops := [], term := .unreachable } else b }

private theorem atomVeneers_of_allowed {ctx : SepProp} (atom : CodeAtom) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r => !(r.kind == .call26 || r.kind == .jump26) || allowed.contains r.offset) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) : ctx ⊢ AtomVeneersLoaded atom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have h1 := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  simp [hk] at h1; exact hnone r.offset h1

private theorem liveVeneers_of_allowed {ctx : SepProp} (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r => !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
      allowed.contains r.offset) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) : ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  obtain ⟨b, hbMem, hbDead, hbLo, hbHi⟩ := hlive
  have hany : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
  simp [hk, hany] at h1; exact hnone r.offset h1

private theorem ptsToUninit_split3 (base : BitVec 64) :
    ptsToUninit base 24 = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 := by
  rw [AtomSep.ptsToUninit_split base 8 16 (by omega), AtomSep.ptsToUninit_split_at base 8 8 8 (by omega)]

private theorem ptsToUninit_split4 (base : BitVec 64) :
    ptsToUninit base 32 = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 := by
  rw [AtomSep.ptsToUninit_split base 8 24 (by omega), AtomSep.ptsToUninit_split_at base 8 8 16 (by omega), AtomSep.ptsToUninit_split_at base 16 8 8 (by omega)]

private theorem ptsToUninit_split_8_8_16 (base : BitVec 64) :
    ptsToUninit base 32 = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 16 := by
  rw [AtomSep.ptsToUninit_split base 8 24 (by omega), AtomSep.ptsToUninit_split_at base 8 8 16 (by omega)]

private theorem ptsTo_leBytes128_eq (addr a b : BitVec 64) (v : BitVec 128)
    (h : AsmCore.leBytes128 v = leBytes64 a ++ leBytes64 b) :
    ptsTo addr .full (AsmCore.leBytes128 v) = (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  rw [h, ptsToU64_pair_eq]

private theorem arm64WpProgOps_assert_erased {P : MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {cond : ProofLib.V4.VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (hTrue : (envGet env cond).asBool = true)
    (hCont : Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.assert cond :: rest) env k :=
  wpOps_assert_erased (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hTrue hCont

set_option hygiene false in
local macro "mk_patched_lower" atom:term:max ccTbl:ident cc:ident hints:ident l1:ident l2:ident
    noTls:ident lv:ident ok:ident envCtx:ident maxStk:term:max stkFn:term:max hpl:ident hctx:ident
    hStkLe:term:max hCalls:term:max hSyms:term:max : term => `(
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := $l2) (fnLo := $l1) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx) $l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit $atom pl ctx $ccTbl $cc $hints $l1
      $envCtx $maxStk $stkFn rfl (fun _ h => h) $noTls
      (Entails.trans $hctx (by unfold WireBytesLoadedCtx; sep_cancel)) ($lv $hpl) $ok
      $hStkLe $hCalls (hTailTop := Or.inl (by decide +kernel)) (hSyms := $hSyms)))

private theorem stackOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {sym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv)) (hnot : sym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf sym entryStack callees sym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons c cs ih =>
      have hne : sym ≠ c.sym := fun h => hnot (by simp [h])
      show (if (sym == c.sym) = true then c.stackNeed else Arm64ExtCallee.stackOf sym entryStack cs sym) = entryStack
      rw [beq_eq_false_iff_ne.mpr hne]; exact ih (fun h => hnot (by simp [h]))

private theorem symAddrOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {sym : SymId} {entryAddr : BitVec 64} {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv)) (hnot : sym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr sym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons c cs ih =>
      have hne : sym ≠ c.sym := fun h => hnot (by simp [h])
      show (if (sym == c.sym) = true then c.addr else Arm64ExtCallee.symAddrOf sym entryAddr cs extraSymAddr sym) = entryAddr
      rw [beq_eq_false_iff_ne.mpr hne]; exact ih (fun h => hnot (by simp [h]))

private def mkDivergeCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (fmtStack : Nat) (P : SepProp) (hOk : AbiCallOk onExit addr ctx (divergeSpec fmtStack P) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 0 addr (fun _ => P) (fun _ _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkNoAllocShimCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx rustNoAllocShimSpec .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0 addr (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkAllocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail allocStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun | [req, align] => ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
            mallocPhysCost req.toNat ≤ physAvail ∧ mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗ heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun | [req, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗ heap (physAvail - mallocPhysCost req.toNat) (slotsAvail - mallocSlotsCost req.toNat)
         | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkMemcpyCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (hOk : AbiCallOk onExit addr ctx (memcpyUninitSpec dq bs) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 1 addr
    (fun | [dst, src, n] => ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src dq bs
         | _ => ⌜False⌝)
    (fun | [dst, src, _], [r0] => ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkDeallocCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr : BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail freeStackNeed : Nat)
    (hOk : AbiCallOk onExit addr ctx (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail freeStackNeed) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 0 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 0 addr
    (fun | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => heap (physAvail + freePhysRefund req) slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk hCc

private def mkLdadd8V4Spec (ccId : CallConvId) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
    (fun | [_, x1] => ⌜x1.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 x1 .full old0 | _ => ⌜False⌝)
    (fun | [x0, x1], [r0] => ⌜r0 = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 x1 .full (old0 + x0) | _, _ => ⌜False⌝)

private def mkLdadd8Callee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (addr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64)
    (hOk : AbiCallOk onExit addr ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag old0) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1 addr
    (fun | [_, x1] => ⌜x1.toNat % 8 = 0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 x1 .full old0 | _ => ⌜False⌝)
    (fun | [x0, x1], [r0] => ⌜r0 = old0⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 x1 .full (old0 + x0) | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => AtomSep.sepConj_mono (AtomSep.pure_elim fun ⟨h, _⟩ => AtomSep.pure_intro h) Entails.rfl) hOk hCc

private def mkDeallocV4Spec (ccId : CallConvId) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 0
    (fun | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail | _ => ⌜False⌝)
    (fun _ _ => heap (physAvail + freePhysRefund req) slotsAvail)

private theorem abiCallOk_midFn_ext_syms {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (entryStack : Nat) (extraSymAddr : SymId → BitVec 64)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx), envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) → envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c → callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s) (toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) entryStack .sysv abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr) { tlsBase := 0#64 } (fun o _ => onExit o)
        sym ccId (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by dsimp +zetaDelta only [List.map, mkDivergeCallee, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, mkDeallocCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by dsimp +zetaDelta only [List.map, mkDivergeCallee, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, mkDeallocCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hSt := stackOf_entry_not_mem (entryStack := entryStack) callees hSelfNotIn
  have hSa := symAddrOf_entry_not_mem (entryAddr := entryAddr) (extraSymAddr := extraSymAddr) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hSt]; exact hStack) preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, hSa] using hRes

private theorem abiCallOk_midFn_ext_sret_first_syms {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {cc : CallConv Arm64Loc} {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (entryStack : Nat) (extraSymAddr : SymId → BitVec 64)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx), envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) → envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c → callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s) (toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack .sysv abPred fn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs → (ctx ∗ preFn sretPtr xs) ⊢
      wpProgCall arm64V4Arch .erased (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr) { tlsBase := 0#64 } (fun o _ => onExit o)
        sym ccId ((sretPtr :: xs).map (Val.int .w64)) (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack .sysv = some (CallSig.sret nArgs entryStack .sysv) := by rfl)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by dsimp +zetaDelta only [List.map, mkDivergeCallee, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, mkDeallocCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by dsimp +zetaDelta only [List.map, mkDivergeCallee, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, mkDeallocCallee, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hSt := stackOf_entry_not_mem (entryStack := entryStack) callees hSelfNotIn
  have hSa := symAddrOf_entry_not_mem (entryAddr := entryAddr) (extraSymAddr := extraSymAddr) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hSt]; exact hStack) preFn postFn hPre hPost hWp (by rw [hSt]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, hSa] using hRes

/-! ## 2. `.rodata` Vtable Realization & Diverging Helpers -/

set_option hygiene false in
local macro "vtable_sym_thm" name:ident pred:ident atom:ident symField:ident s0:ident s1:ident s2:ident s3:ident s4:ident : command => `(
  theorem $name {pl : LinkPlacement} (hpl : WireBytesPlacement pl) : WireBytesLoadedCtx pl ⊢ $pred pl := by
    have hro : WireBytesLoadedCtx pl ⊢ RODataAtomLoaded $atom pl := by unfold WireBytesLoadedCtx; sep_cancel
    unfold $pred BytesVtableSlotsLoaded; rw [hpl.$symField]
    exact Entails.trans hro (persistent_dup5 (roDataAtomLoaded_extract_sym_abs64 _ pl 0 $s0)
      (roDataAtomLoaded_extract_sym_abs64 _ pl 8 $s1) (roDataAtomLoaded_extract_sym_abs64 _ pl 16 $s2)
      (roDataAtomLoaded_extract_sym_abs64 _ pl 24 $s3) (roDataAtomLoaded_extract_sym_abs64 _ pl 32 $s4)))

vtable_sym_thm promotable_even_vtable_holds PromotableEvenVtableLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom sym_promotable_even_vtable
  promotableEvenCloneSym promotableEvenToVecSym promotableEvenToMutSym promotableIsUniqueSym promotableEvenDropSym
vtable_sym_thm promotable_odd_vtable_holds PromotableOddVtableLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom sym_promotable_odd_vtable
  promotableOddCloneSym promotableOddToVecSym promotableOddToMutSym promotableIsUniqueSym promotableOddDropSym
vtable_sym_thm bytes_mut_shared_vtable_holds BytesMutSharedVtableLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom sym_bytes_mut_shared_vtable
  sharedVCloneSym sharedVToVecSym sharedVToMutSym sharedVIsUniqueSym sharedVDropSym

theorem bytes_abort_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (fmtStack : Nat) (P : SepProp) (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hpfmt : AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P)) :
    AbiCallOk onExit (pl.symAddr bytesAbortSym) ctx (divergeSpec (16 + fmtStack) P) := by
  rw [hpl.sym_abort]
  let extra : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_9AtomId
    else if s == 1 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_10AtomId else 0#64
  refine abiCallOk_midFn_ext_syms 10 0 0 1 bytesAbort_l2 [mkDivergeCallee 2 1 (pl.symAddr panicFmtSym) fmtStack P hpfmt]
    (16 + fmtStack) extra (fun _ => P) (fun _ _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx hSym _ _ hEnvCalls =>
      bytesAbort_lowerSoundWith onExit pl ctx envCtx fmtStack
        (fun d => Arm64ExtCallee.stackOf 10 (16 + fmtStack) [mkDivergeCallee 2 1 (pl.symAddr panicFmtSym) fmtStack P hpfmt] d.sym)
        (Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel))
        (atomVeneers_of_allowed _ pl [0x1c] (by decide +kernel) (fun _ h => by simp at h; subst h; exact hpl.ven_abort_panic))
        (by intro d hd; simp [bytesAbort_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [bytesAbort_hints] at hd; subst hd; refine ⟨rfl, rfl, ?_⟩; simp [Arm64ExtCallee.symAddrOf, mkDivergeCallee, Arm64ExtCallee.ofAbiCallOk, panicFmtSym]))
        (by intro d hd; simp [bytesAbort_hints] at hd; rcases hd with rfl | rfl <;> simp [hSym, Arm64ExtCallee.symAddrOf, mkDivergeCallee, Arm64ExtCallee.ofAbiCallOk, extra]))
    (fun xs hLen => by cases xs with | cons _ _ => simp at hLen | nil => prog_inline; intro ab _; prog_steps_block; prog_ext_call! => _; exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _))
    (hEntryCc := by decide) (hStack := Nat.le_refl _)

theorem bytes_panic_advance_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (fmtStack : Nat) (P : SepProp) (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hpfmt : AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P)) :
    AbiCallOk onExit (pl.symAddr bytesPanicAdvanceSym) ctx (divergeSpec (48 + fmtStack) P) := by
  rw [hpl.sym_panic_advance]
  let extra : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt"
    else if s == 1 then pl.atomAddr str1_1_off6dAtomId
    else if s == 2 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_6AtomId else 0#64
  refine abiCallOk_midFn_ext_syms 10 0 1 1 bytesPanicAdvance_l2 [mkDivergeCallee 3 1 (pl.symAddr panicFmtSym) fmtStack P hpfmt]
    (48 + fmtStack) extra (fun _ => P) (fun _ _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx hSym _ _ hEnvCalls =>
      bytesPanicAdvance_lowerSoundWith onExit pl ctx envCtx fmtStack
        (fun d => Arm64ExtCallee.stackOf 10 (48 + fmtStack) [mkDivergeCallee 3 1 (pl.symAddr panicFmtSym) fmtStack P hpfmt] d.sym)
        (Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel))
        (atomVeneers_of_allowed _ pl [0x34] (by decide +kernel) (fun _ h => by simp at h; subst h; exact hpl.ven_panic_advance_panic))
        (by intro d hd; simp [bytesPanicAdvance_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; simp [bytesPanicAdvance_hints] at hd; subst hd; refine ⟨rfl, rfl, ?_⟩; simp [Arm64ExtCallee.symAddrOf, mkDivergeCallee, Arm64ExtCallee.ofAbiCallOk, panicFmtSym]))
        (by intro d hd; simp [bytesPanicAdvance_hints] at hd; rcases hd with rfl | rfl | rfl <;> simp [hSym, Arm64ExtCallee.symAddrOf, mkDivergeCallee, Arm64ExtCallee.ofAbiCallOk, extra]))
    (fun xs _ => by match xs with | [x0] => prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 8, 8, 8]; prog_steps_block; prog_ext_call! => _; exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _))
    (hEntryCc := by decide) (hStack := Nat.le_refl _)

/-! ## 3. `<Bytes as From<Vec<u8>>>::from` (Empty, Even Inline, Odd Inline, Shared `Arc`) -/

private def fromVecHints' : Arm64AtomHints := patchDeadHints [0xf0] false bytesFromVec_hints
private def fromVecL1' : V4Fn := patchDeadFn [0xf0] false bytesFromVec_hints bytesFromVec_l1
private def fromVecL2' : V4Fn := ProofLib.V4.L2.raiseFn .erased fromVecL1' ProofLib.V4.L2.L2Hints.default
private theorem fromVec_ok' : checkArm64Atom rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom bytesFromVec_ccTable fromVecHints' fromVecL1' = true := by decide +kernel
private theorem fromVec_noTls' : fnUsesTlsBase fromVecL1' = false := by decide +kernel
private theorem fromVec_liveVen {ctx : SepProp} {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom fromVecHints' pl :=
  liveVeneers_of_allowed _ fromVecHints' pl [0x5c, 0x68] (by decide +kernel) fun _ h => by
    simp at h; rcases h with rfl | rfl; exact hpl.ven_from_vec_shim; exact hpl.ven_from_vec_alloc

private def fromVecExtraSyms (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 0 then pl.symAddr promotableEvenVtableSym else if s == 1 then pl.symAddr rustNoAllocShimSym
  else if s == 2 then pl.symAddr rustAllocSym else if s == 3 then pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
  else if s == 4 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3AtomId else if s == 5 then pl.symAddr promotableOddVtableSym
  else if s == 6 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" else 0#64

private theorem fromVec_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {abiSpec : AbiSpec}
    (callees : List (Arm64ExtCallee onExit ctx bytesFromVec_ccTable .sysv)) (maxCalleeStack : Nat) (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals 1 rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals 1 rb) ⊢ abiSpec.post rb rb')
    (hStackLe : ∀ d ∈ fromVecHints'.callees, Arm64ExtCallee.stackOf 10 (48 + maxCalleeStack) callees d.sym ≤ maxCalleeStack)
    (hAddrOk : ∀ d ∈ fromVecHints'.callees, d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend = Arm64ExtCallee.symAddrOf 10 (pl.atomAddr rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id) callees (fromVecExtraSyms pl) d.sym)
    (hSymOk : ∀ d ∈ fromVecHints'.syms, Arm64ExtCallee.symAddrOf 10 (pl.atomAddr rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id) callees (fromVecExtraSyms pl) d.sym = pl.resolveTarget d.target d.addend)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = 1 → (ctx ∗ preFn sretPtr xs) ⊢ wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 10 0 fromVecL2' (FrameChunksAbLayout fromVecHints'.frameSize fromVecHints'.chunks))
        (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id) callees (fromVecExtraSyms pl))
        { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 ((sretPtr :: xs).map (Val.int .w64)) (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hStack : 48 + maxCalleeStack ≤ abiSpec.stackNeed := by exact Nat.le_refl _)
    (hNodup : (callees.map (·.sym)).Nodup := by dsimp +zetaDelta only [List.map, mkNoAllocShimCallee, mkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn : 10 ∉ callees.map (·.sym) := by dsimp +zetaDelta only [List.map, mkNoAllocShimCallee, mkAllocCallee, Arm64ExtCallee.ofAbiCallOk]; decide) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx abiSpec .sysv := by
  rw [hpl.sym_from_vec]
  exact abiCallOk_midFn_ext_sret_first_syms 10 0 1 fromVecL2' callees (48 + maxCalleeStack) (fromVecExtraSyms pl) preFn postFn hPre hPost
    (fun envCtx hSym _ _ hEnvCalls =>
      mk_patched_lower _ bytesFromVec_ccTable bytesFromVec_cc fromVecHints' fromVecL1' fromVecL2'
        fromVec_noTls' fromVec_liveVen fromVec_ok' envCtx maxCalleeStack
        (fun d => Arm64ExtCallee.stackOf 10 (48 + maxCalleeStack) callees d.sym) hpl hctx
        hStackLe (Arm64ExtCallee.lowerCallsBridge hEnvCalls hAddrOk) (fun d hd => by rw [hSym]; exact hSymOk d hd))
    hWp (by decide) rfl hStack hNodup hSelfNotIn

private theorem fromVec_nil_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abiSpec : AbiSpec}
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals 1 rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals 1 rb) ⊢ abiSpec.post rb rb')
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = 1 → (ctx ∗ preFn sretPtr xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 10 0 fromVecL2' (FrameChunksAbLayout fromVecHints'.frameSize fromVecHints'.chunks))
        (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id)
          ([] : List (Arm64ExtCallee onExit ctx bytesFromVec_ccTable .sysv)) (fromVecExtraSyms pl))
        { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 ((sretPtr :: xs).map (Val.int .w64)) (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hStack : 48 ≤ abiSpec.stackNeed := by exact Nat.le_refl _) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx abiSpec .sysv :=
  fromVec_abi ([] : List (Arm64ExtCallee onExit ctx bytesFromVec_ccTable .sysv)) 0 preFn postFn hpl hctx hPre hPost
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf])
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, fromVecExtraSyms, rustNoAllocShimSym, rustAllocSym])
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.symAddrOf, fromVecExtraSyms, promotableEvenVtableSym, promotableOddVtableSym])
    hWp hStack

theorem bytes_from_vec_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx (bytesFromVecEmptySpec pl vecPtr bufPtr sretPtr dq) :=
  fromVec_nil_abi
    (fun | s0, [v0] => ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗ ptsToUninit sretPtr 32 | _, _ => ⌜False⌝)
    (fun _ _ => VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗ BytesValOwn sretPtr (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3AtomId) 1#64 0#64 0#64)
    hpl hctx (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun s0 xs _ => by
      match xs with
      | [v0] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hv, hs, _, _⟩ => ?_
          subst hv hs; dsimp only [VecU8HeaderOwn, BytesValOwn]
          prog_steps_block; prog_enter; prog_steps_block; prog_enter
          rw [ptsToUninit_split_8_8_16 s0]; prog_steps_block
          dsimp only [matchGprList, Val.encodeLE, ProofLib.Core.V5.progArch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf, fromVecExtraSyms, ptsToU64]
          rw [ptsTo_leBytes128_eq (s0 + 16#64) 0#64 0#64 0#128 (by decide), show s0 + 16#64 + 8#64 = s0 + 24#64 by bv_omega]
          dsimp only [ptsToU64]; sep_perm)

set_option hygiene false in
local macro "from_vec_inline_thm" name:ident specName:ident lsbVal:term:max vtableSym:ident
    dataExpr:term:max lsbLemma:ident : command => `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx ($specName pl vecPtr bufPtr sretPtr len dq) :=
    fromVec_nil_abi
      (fun | s0, [v0] => ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = $lsbVal ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ VecU8HeaderOwn vecPtr dq len bufPtr len ∗ ptsToUninit sretPtr 32 | _, _ => ⌜False⌝)
      (fun _ _ => VecU8HeaderOwn vecPtr dq len bufPtr len ∗ BytesValOwn sretPtr (pl.symAddr $vtableSym) bufPtr len $dataExpr)
      hpl hctx (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (fun s0 xs _ => by
        match xs with
        | [v0] =>
            prog_inline; intro ab _; dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = $lsbVal ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hv, hs, hnz, hb0, _, _⟩ => ?_
            subst hv hs; have hb0' := $lsbLemma hb0; dsimp only [VecU8HeaderOwn, BytesValOwn]
            prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch
            prog_enter; prog_steps_block; prog_branch; prog_enter
            rw [ptsToUninit_split4 s0]; prog_steps_block
            dsimp only [matchGprList, Val.encodeLE, ProofLib.Core.V5.progArch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf, fromVecExtraSyms, ptsToU64]
            sep_perm))

from_vec_inline_thm bytes_from_vec_even_holds bytesFromVecEvenSpec false promotableEvenVtableSym (bufPtr ||| 1#64) and1_eq_zero_of_lsb_false
from_vec_inline_thm bytes_from_vec_odd_holds bytesFromVecOddSpec true promotableOddVtableSym bufPtr and1_ne_zero_of_lsb_true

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
  let callees : List (Arm64ExtCallee onExit ctx bytesFromVec_ccTable .sysv) :=
    [ mkNoAllocShimCallee 1 1 (pl.symAddr rustNoAllocShimSym) hshim,
      mkAllocCallee 2 2 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc ]
  exact fromVec_abi callees allocStackNeed
    (fun s0 xs => match xs with
      | [v0] => ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ len ≠ cap ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
          mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
          VecU8HeaderOwn vecPtr dq cap bufPtr len ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => ∃ₛ sharedPtr : BitVec 64,
        ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
          sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        VecU8HeaderOwn vecPtr dq cap bufPtr len ∗ BytesSharedHeaderOwn sharedPtr bufPtr cap 1#64 ∗
        block sharedPtr 24 ∗
        BytesValOwn sretPtr (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId) bufPtr len sharedPtr ∗
        heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hpl hctx (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.stackOf, callees, mkNoAllocShimCallee, mkAllocCallee,
            Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec])
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;>
          simp [Arm64ExtCallee.symAddrOf, callees, mkNoAllocShimCallee, mkAllocCallee,
            Arm64ExtCallee.ofAbiCallOk, fromVecExtraSyms, rustNoAllocShimSym, rustAllocSym])
    (by intro d hd; dsimp only [fromVecHints', patchDeadHints, bytesFromVec_hints] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          simp [Arm64ExtCallee.symAddrOf, callees, mkNoAllocShimCallee, mkAllocCallee,
            Arm64ExtCallee.ofAbiCallOk, fromVecExtraSyms, promotableEvenVtableSym, promotableOddVtableSym])
    (fun s0 xs _ => by
      match xs with
      | [v0] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜v0 = vecPtr ∧ s0 = sretPtr ∧ len ≠ cap ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hv, hs, hne, _, _, hphys, hslots⟩ => ?_
          subst hv hs; dsimp only [VecU8HeaderOwn, BytesValOwn, BytesSharedHeaderOwn]
          prog_steps_block; prog_branch; prog_enter; prog_ext_call! => _
          prog_steps_block; prog_ext_call! => sharedPtr
          refine Entails.trans (by sep_perm : _ ⊢ ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧ sharedPtr.toNat + (24#64).toNat ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + (24#64).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩ => ?_
          prog_steps_block; prog_branch; prog_enter
          rw [show (24#64).toNat = 24 from rfl] at hsh_va hsh_64 ⊢
          rw [ptsToUninit_split3 sharedPtr, ptsToUninit_split4 s0]; prog_steps_block
          dsimp only [matchGprList, Val.encodeLE, ProofLib.Core.V5.progArch,
            Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf, callees,
            mkNoAllocShimCallee, mkAllocCallee, Arm64ExtCallee.ofAbiCallOk, fromVecExtraSyms, ptsToU64]
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ sharedPtr)
          exact AtomSep.pure_sepConj_intro_left ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩ (by sep_perm))

/-! ## 4. `static_to_vec` & `static_to_mut` (Empty and Non-Empty) -/

private def staticToVecHints' : Arm64AtomHints := patchDeadHints [0x80] false bytesStaticToVec_hints
private def staticToVecL1' : V4Fn := patchDeadFn [0x80] false bytesStaticToVec_hints bytesStaticToVec_l1
private def staticToVecL2' : V4Fn := ProofLib.V4.L2.raiseFn .erased staticToVecL1' ProofLib.V4.L2.L2Hints.default

private theorem staticToVec_ok' :
    checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom
      bytesStaticToVec_ccTable staticToVecHints' staticToVecL1' = true := by
  decide +kernel

private theorem staticToVec_noTls' : fnUsesTlsBase staticToVecL1' = false := by decide +kernel

private theorem staticToVec_liveVen {ctx : SepProp} {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom staticToVecHints' pl :=
  liveVeneers_of_allowed _ staticToVecHints' pl [0x24, 0x34, 0x48] (by decide +kernel) fun _ h => by
    simp at h; rcases h with rfl | rfl | rfl
    · exact hpl.ven_static_to_vec_shim
    · exact hpl.ven_static_to_vec_alloc
    · exact hpl.ven_static_to_vec_memcpy

private def staticToVecExtraSyms (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 0 then pl.symAddr rustNoAllocShimSym
  else if s == 1 then pl.symAddr rustAllocSym
  else if s == 2 then pl.symAddr "memcpy"
  else if s == 3 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  else 0#64

theorem static_to_vec_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx (staticToVecEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_vec]
  refine abiCallOk_midFn_ext_sret_first_syms (ccTable := bytesStaticToVec_ccTable) 10 0 3 staticToVecL2' [] 48 (staticToVecExtraSyms pl)
    (fun | s0, [_, _, x2] => ⌜x2 = 0#64 ∧ s0 = sretPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24 | _, _ => ⌜False⌝)
    (fun _ _ => VecU8HeaderOwn sretPtr .full 0#64 1#64 0#64) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mk_patched_lower _ bytesStaticToVec_ccTable bytesStaticToVec_cc staticToVecHints' staticToVecL1' staticToVecL2'
        staticToVec_noTls' staticToVec_liveVen staticToVec_ok' envCtx 0 (fun d => Arm64ExtCallee.stackOf 10 48 [] d.sym) hpl hctx
        (by intro d hd; dsimp only [staticToVecHints', patchDeadHints, bytesStaticToVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [staticToVecHints', patchDeadHints, bytesStaticToVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, staticToVecExtraSyms, rustNoAllocShimSym, rustAllocSym]))
        (by intro _ h; cases h))
    (fun s0 xs _ => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x2 = 0#64 ∧ s0 = sretPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx2, hs, _⟩ => ?_
          subst hx2 hs; dsimp only [VecU8HeaderOwn]
          prog_steps_block; prog_enter; prog_steps_block; prog_enter
          rw [ptsToUninit_split3 s0]; prog_steps_block
          rw [ptsTo_leBytes128_eq s0 0#64 1#64 18446744073709551616#128 (by decide)]
          dsimp only [matchGprList, Val.encodeLE, ptsToU64]; sep_perm)
    (hEntryCc := by decide) (hSig := rfl) (hStack := Nat.le_refl _)

theorem static_to_vec_nonempty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx
      (staticToVecNonemptySpec heap block srcPtr sretPtr dq bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_static_to_vec]
  let callees : List (Arm64ExtCallee onExit ctx bytesStaticToVec_ccTable .sysv) :=
    [ mkNoAllocShimCallee 0 1 (pl.symAddr rustNoAllocShimSym) hshim,
      mkAllocCallee 1 2 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc,
      mkMemcpyCallee 2 3 (pl.symAddr "memcpy") dq bs hmemcpy ]
  refine abiCallOk_midFn_ext_sret_first_syms 10 0 3 staticToVecL2' callees (48 + allocStackNeed) (staticToVecExtraSyms pl)
    (fun | s0, [_, x1, x2] => let n := bs.length; ⌜x1 = srcPtr ∧ x2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧ 1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ srcPtr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗ ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail | _, _ => ⌜False⌝)
    (fun _ _ => let n := bs.length; ∃ₛ newPtr : BitVec 64, ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗ ptsTo srcPtr dq bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗ VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗ heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mk_patched_lower _ bytesStaticToVec_ccTable bytesStaticToVec_cc staticToVecHints' staticToVecL1' staticToVecL2'
        staticToVec_noTls' staticToVec_liveVen staticToVec_ok' envCtx allocStackNeed (fun d => Arm64ExtCallee.stackOf 10 (48 + allocStackNeed) callees d.sym) hpl hctx
        (by intro d hd; dsimp only [staticToVecHints', patchDeadHints, bytesStaticToVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, callees, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [staticToVecHints', patchDeadHints, bytesStaticToVec_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, callees, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk, staticToVecExtraSyms, rustNoAllocShimSym, rustAllocSym]))
        (by intro _ h; cases h))
    (fun s0 xs _ => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x1 = srcPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧ s0 = sretPtr ∧ 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx1, hx2, hs, hn1, hnMax, hsrcB, hsretB, hphys, hslots⟩ => ?_
          subst hx1 hx2 hs
          have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
          have hn_b63' := and63_eq_zero_of_lsb_false (getLsbD_63_false_of_lt hn_lt63)
          have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hn_nz : BitVec.ofNat 64 bs.length ≠ 0#64 := fun hz => by have h0 : (BitVec.ofNat 64 bs.length).toNat = 0 := (by rw [hz]; rfl); omega
          dsimp only [VecU8HeaderOwn]
          prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
          prog_ext_call! => _; prog_steps_block; prog_ext_call! => newPtr
          · rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; exact hn1, hphys, hslots⟩
          refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
          rw [hn_toNat] at hnew_va hnew_64
          prog_steps_block; prog_branch; prog_enter; rw [ptsToUninit_split3 s0]
          prog_steps_block; prog_ext_call! => mcRet; prog_steps_block
          dsimp only [matchGprList, Val.encodeLE, ptsToU64]; rw [hn_toNat]
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
          exact AtomSep.pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ (by sep_perm))
    (hEntryCc := by decide) (hSig := rfl) (hStack := Nat.le_refl _)

private def staticToMutHints' : Arm64AtomHints := patchDeadHints [0x88] false bytesStaticToMut_hints
private def staticToMutL1' : V4Fn := patchDeadFn [0x88] false bytesStaticToMut_hints bytesStaticToMut_l1
private def staticToMutL2' : V4Fn := ProofLib.V4.L2.raiseFn .erased staticToMutL1' ProofLib.V4.L2.L2Hints.default
private theorem staticToMut_ok' : checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom bytesStaticToMut_ccTable staticToMutHints' staticToMutL1' = true := by decide +kernel
private theorem staticToMut_noTls' : fnUsesTlsBase staticToMutL1' = false := by decide +kernel
private theorem staticToMut_liveVen {ctx : SepProp} {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom staticToMutHints' pl :=
  liveVeneers_of_allowed _ staticToMutHints' pl [0x20, 0x2c, 0x40] (by decide +kernel) fun _ h => by
    simp at h; rcases h with rfl | rfl | rfl; exact hpl.ven_static_to_mut_shim; exact hpl.ven_static_to_mut_alloc; exact hpl.ven_static_to_mut_memcpy

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) : ProofLib.V4.bvClz v = AsmCore.countLeadingZeros v := by
  suffices h : ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k from h n
  intro k; induction k with | zero => rfl | succ k ih => unfold ProofLib.V4.bvClz.go AsmCore.countLeadingZeros.loop; rw [ih]

private theorem inline_data_eq (cap : BitVec 64) :
    1#64 ||| ((if (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10))).ult 7#64 = true then
        64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (cap >>> 10)) else 7#64) <<< 2) = bytesMutInlineData 0#64 cap := by
  rw [bvClz_eq_countLeadingZeros]; dsimp only [bytesMutInlineData, bytesMutOrigCapRepr]
  have hlt : ((64#64 - BitVec.ofNat 64 (AsmCore.countLeadingZeros (cap >>> 10))).ult 7#64 = true) ↔
      (64#64 - BitVec.ofNat 64 (AsmCore.countLeadingZeros (cap >>> 10)) < 7#64) := BitVec.ult_iff_lt
  by_cases h : 64#64 - BitVec.ofNat 64 (AsmCore.countLeadingZeros (cap >>> 10)) < 7#64
  · simp [hlt.mpr h, h, BitVec.zero_shiftLeft, BitVec.add_zero]
  · simp [show ¬ ((64#64 - BitVec.ofNat 64 (AsmCore.countLeadingZeros (cap >>> 10))).ult 7#64 = true) from mt hlt.mp h, h, BitVec.zero_shiftLeft, BitVec.add_zero]

theorem static_to_mut_empty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr : BitVec 64)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx (staticToMutEmptySpec sretPtr) := by
  rw [hpl.sym_static_to_mut]
  refine abiCallOk_midFn_ext_sret_first_syms (ccTable := bytesStaticToMut_ccTable) 10 0 3 staticToMutL2' [] 48 (staticToVecExtraSyms pl)
    (fun | s0, [_, _, x2] => ⌜x2 = 0#64 ∧ s0 = sretPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 32 | _, _ => ⌜False⌝)
    (fun _ _ => BytesMutValOwn sretPtr 1#64 0#64 0#64 (bytesMutInlineData 0#64 0#64)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mk_patched_lower _ bytesStaticToMut_ccTable bytesStaticToMut_cc staticToMutHints' staticToMutL1' staticToMutL2'
        staticToMut_noTls' staticToMut_liveVen staticToMut_ok' envCtx 0 (fun d => Arm64ExtCallee.stackOf 10 48 [] d.sym) hpl hctx
        (by intro d hd; dsimp only [staticToMutHints', patchDeadHints, bytesStaticToMut_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [staticToMutHints', patchDeadHints, bytesStaticToMut_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, staticToVecExtraSyms, rustNoAllocShimSym, rustAllocSym]))
        (by intro _ h; cases h))
    (fun s0 xs _ => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x2 = 0#64 ∧ s0 = sretPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx2, hs, _⟩ => ?_
          subst hx2 hs; dsimp only [BytesMutValOwn]
          prog_steps_block; prog_enter; prog_steps_block; prog_enter
          rw [ptsToUninit_split4 s0]; prog_steps_block
          rw [show (1#64 ||| 0#64 <<< 2) = bytesMutInlineData 0#64 0#64 by decide]
          dsimp only [matchGprList, Val.encodeLE, ptsToU64]; sep_perm)
    (hEntryCc := by decide) (hSig := rfl) (hStack := Nat.le_refl _)

theorem static_to_mut_nonempty_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx
      (staticToMutNonemptySpec heap block srcPtr sretPtr dq bs physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_static_to_mut]
  let callees : List (Arm64ExtCallee onExit ctx bytesStaticToMut_ccTable .sysv) :=
    [ mkNoAllocShimCallee 0 1 (pl.symAddr rustNoAllocShimSym) hshim,
      mkAllocCallee 1 2 (pl.symAddr rustAllocSym) heap block physAvail slotsAvail allocStackNeed halloc,
      mkMemcpyCallee 2 3 (pl.symAddr "memcpy") dq bs hmemcpy ]
  refine abiCallOk_midFn_ext_sret_first_syms 10 0 3 staticToMutL2' callees (48 + allocStackNeed) (staticToVecExtraSyms pl)
    (fun | s0, [_, x1, x2] => let n := bs.length; ⌜x1 = srcPtr ∧ x2 = BitVec.ofNat 64 n ∧ s0 = sretPtr ∧ 1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧ srcPtr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗ ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ heap physAvail slotsAvail | _, _ => ⌜False⌝)
    (fun _ _ => let n := bs.length; let nBv := BitVec.ofNat 64 n; ∃ₛ newPtr : BitVec 64, ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗ ptsTo srcPtr dq bs ∗ ptsTo newPtr .full bs ∗ block newPtr n ∗ BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗ heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mk_patched_lower _ bytesStaticToMut_ccTable bytesStaticToMut_cc staticToMutHints' staticToMutL1' staticToMutL2'
        staticToMut_noTls' staticToMut_liveVen staticToMut_ok' envCtx allocStackNeed (fun d => Arm64ExtCallee.stackOf 10 (48 + allocStackNeed) callees d.sym) hpl hctx
        (by intro d hd; dsimp only [staticToMutHints', patchDeadHints, bytesStaticToMut_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, callees, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [staticToMutHints', patchDeadHints, bytesStaticToMut_hints] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, callees, mkNoAllocShimCallee, mkAllocCallee, mkMemcpyCallee, Arm64ExtCallee.ofAbiCallOk, staticToVecExtraSyms, rustNoAllocShimSym, rustAllocSym]))
        (by intro _ h; cases h))
    (fun s0 xs _ => by
      match xs with
      | [x0, x1, x2] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x1 = srcPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧ s0 = sretPtr ∧ 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx1, hx2, hs, hn1, hnMax, hsrcB, hsretB, hphys, hslots⟩ => ?_
          subst hx1 hx2 hs
          have hn_lt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hnMax max_malloc_req_lt_pow63
          have hn_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hn_nz : BitVec.ofNat 64 bs.length ≠ 0#64 := fun hz => by have h0 : (BitVec.ofNat 64 bs.length).toNat = 0 := (by rw [hz]; rfl); omega
          dsimp only [BytesMutValOwn]; rw [ptsToUninit_split4 s0]
          prog_steps_block; prog_branch; prog_enter; prog_steps_block
          prog_ext_call! => _; prog_steps_block; prog_ext_call! => newPtr
          · rw [hn_toNat]; exact ⟨hn1, hnMax, by decide, by change 1 ≤ bs.length; exact hn1, hphys, hslots⟩
          refine Entails.trans (by sep_perm : _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ => ?_
          rw [hn_toNat] at hnew_va hnew_64
          prog_steps_block; prog_branch; prog_enter; prog_steps_block
          prog_ext_call! => mcRet; prog_steps_block
          dsimp only [matchGprList, Val.encodeLE, ptsToU64]; rw [hn_toNat]
          refine Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
          rw [← inline_data_eq (BitVec.ofNat 64 bs.length)]
          exact AtomSep.pure_sepConj_intro_left ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩ (by sep_perm))
    (hEntryCc := by decide) (hSig := rfl) (hStack := Nat.le_refl _)

/-! ## 5. `promotable_is_unique` & `promotable_{odd,even}_drop` -/

private theorem isUnique_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abiSpec : AbiSpec}
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals 1 rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals 1 rb) (aapcs64GprVals 1 rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ xs : List (BitVec 64), xs.length = 1 → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 10 0 bytesPromotableIsUnique_l2
          (FrameChunksAbLayout bytesPromotableIsUnique_hints.frameSize bytesPromotableIsUnique_hints.chunks))
        (Arm64ExtCallee.envCtxOf 10 (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom.id)
          ([] : List (Arm64ExtCallee onExit ctx bytesPromotableIsUnique_ccTable .sysv)) (fun _ => 0#64))
        { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 (xs.map (Val.int .w64)) (fun rets => matchGprList 1 rets (postFn xs)))
    (hStack : 0 ≤ abiSpec.stackNeed := Nat.zero_le _) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx abiSpec .sysv := by
  rw [hpl.sym_promotable_is_unique]
  exact abiCallOk_midFn_ext_syms (ccTable := bytesPromotableIsUnique_ccTable) 10 0 1 1 bytesPromotableIsUnique_l2 [] 0 (fun _ => 0#64)
    preFn postFn hPre hPost
    (fun envCtx _ _ _ _ => bytesPromotableIsUnique_lowerSoundWith onExit pl ctx envCtx
      (Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel))
      (atomVeneers_of_allowed _ pl [] (by decide +kernel) (fun _ h => nomatch h)))
    hWp (by decide) hStack

theorem promotable_is_unique_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr dataVal : BitVec 64) (dq : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx (promotableIsUniqueInlineSpec dataPtr dataVal dq) :=
  isUnique_abi
    (fun | [x0] => ⌜x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ dataVal.getLsbD 0 = true⌝ ∗ ptsToU64 dataPtr dq dataVal | _ => ⌜False⌝)
    (fun | _, [r0] => ⌜r0 = 1#64⌝ ∗ ptsToU64 dataPtr dq dataVal | _, _ => ⌜False⌝)
    hpl hctx (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs _ => by
      match xs with
      | [x0] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ dataVal.getLsbD 0 = true⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hal, _, hbit0⟩ => ?_
          subst hx0; have hbit0' := and1_ne_zero_of_lsb_true hbit0
          prog_enter; prog_pure_n 4; refine arm64WpProgOps_assert_erased ?_ ?_
          · simp [envGet, and7_eq_zero_of_mod8 hal]
          · prog_steps_block; prog_branch; prog_enter; prog_steps_block
            dsimp only [matchGprList, ptsToU64]; exact AtomSep.pure_sepConj_intro_left rfl (by sep_perm))

theorem promotable_is_unique_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx (promotableIsUniqueArcSpec dataPtr sharedPtr refCnt dqData dqRc) :=
  isUnique_abi
    (fun | [x0] => ⌜x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 16#64) dqRc refCnt | _ => ⌜False⌝)
    (fun | _, [r0] => ⌜r0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗ ptsToU64 dataPtr dqData sharedPtr ∗ ptsToU64 (sharedPtr + 16#64) dqRc refCnt | _, _ => ⌜False⌝)
    hpl hctx (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs _ => by
      match xs with
      | [x0] =>
          prog_inline; intro ab _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hal, _, hbit0, _⟩ => ?_
          subst hx0; have hbit0' := and1_eq_zero_of_lsb_false hbit0
          prog_enter; prog_pure_n 4; refine arm64WpProgOps_assert_erased ?_ ?_
          · simp [envGet, and7_eq_zero_of_mod8 hal]
          · prog_steps_block; prog_branch; prog_enter; prog_steps_block
            dsimp only [matchGprList, ptsToU64]
            have hres : BitVec.zeroExtend 64 (if (refCnt != 1#64) = true then 0#32 else 1#32) = (if refCnt == 1#64 then 1#64 else 0#64) := by
              by_cases h : refCnt = 1#64 <;> simp [h]
            exact AtomSep.pure_sepConj_intro_left hres (by sep_perm))

private def oddDropHints' : Arm64AtomHints := patchDeadHints [0x98, 0xa4, 0xc8] true bytesPromotableOddDrop_hints
private def oddDropL1' : V4Fn := patchDeadFn [0x98, 0xa4, 0xc8] true bytesPromotableOddDrop_hints bytesPromotableOddDrop_l1
private def oddDropL2' : V4Fn := ProofLib.V4.L2.raiseFn .erased oddDropL1' ProofLib.V4.L2.L2Hints.default
private theorem oddDrop_ok' : checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom bytesPromotableOddDrop_ccTable oddDropHints' oddDropL1' = true := by decide +kernel
private theorem oddDrop_noTls' : fnUsesTlsBase oddDropL1' = false := by decide +kernel
private theorem oddDrop_liveVen {ctx : SepProp} {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom oddDropHints' pl :=
  liveVeneers_of_allowed _ oddDropHints' pl [0x24, 0x44, 0x60, 0x84] (by decide +kernel) fun _ h => by
    simp at h; rcases h with rfl | rfl | rfl | rfl; exact hpl.ven_odd_drop_ldadd; exact hpl.ven_odd_drop_dealloc1; exact hpl.ven_odd_drop_dealloc2; exact hpl.ven_odd_drop_dealloc3

private def evenDropHints' : Arm64AtomHints := patchDeadHints [0x9c, 0xa8, 0xcc] true bytesPromotableEvenDrop_hints
private def evenDropL1' : V4Fn := patchDeadFn [0x9c, 0xa8, 0xcc] true bytesPromotableEvenDrop_hints bytesPromotableEvenDrop_l1
private def evenDropL2' : V4Fn := ProofLib.V4.L2.raiseFn .erased evenDropL1' ProofLib.V4.L2.L2Hints.default
private theorem evenDrop_ok' : checkArm64Atom rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom bytesPromotableEvenDrop_ccTable evenDropHints' evenDropL1' = true := by decide +kernel
private theorem evenDrop_noTls' : fnUsesTlsBase evenDropL1' = false := by decide +kernel
private theorem evenDrop_liveVen {ctx : SepProp} {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom evenDropHints' pl :=
  liveVeneers_of_allowed _ evenDropHints' pl [0x24, 0x44, 0x60, 0x88] (by decide +kernel) fun _ h => by
    simp at h; rcases h with rfl | rfl | rfl | rfl; exact hpl.ven_even_drop_ldadd; exact hpl.ven_even_drop_dealloc1; exact hpl.ven_even_drop_dealloc2; exact hpl.ven_even_drop_dealloc3

private def dropExtraSyms (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 0 then pl.symAddr ldadd8RelSym else if s == 1 then pl.symAddr rustDeallocSym
  else if s == 2 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_47AtomId
  else if s == 3 then pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  else if s == 4 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_12AtomId
  else if s == 5 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_11AtomId
  else if s == 6 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_48AtomId
  else if s == 7 then pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  else if s == 8 then pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_76AtomId else 0#64

set_option hygiene false in
local macro "promotable_drop_inline_thm" name:ident sym:ident symF:ident atom:ident cc:ident ccTbl:ident
    hints0:ident hintsP:ident l1P:ident l2P:ident okThm:ident noTlsThm:ident lvThm:ident isEven:term:max origFn:term:max : command => do
  let h0L ← `(Lean.Parser.Tactic.simpLemma| $hints0:term)
  let hPL ← `(Lean.Parser.Tactic.simpLemma| $hintsP:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (dataVal slicePtr : BitVec 64)
      (off len physAvail slotsAvail freeStackNeed : Nat) (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block ($origFn dataVal) (off + len) physAvail slotsAvail freeStackNeed)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx (promotableDropInlineSpec $isEven heap block dataVal slicePtr off len physAvail slotsAvail freeStackNeed) := by
    rw [hpl.$symF]
    let callees : List (Arm64ExtCallee onExit ctx $ccTbl .sysv) :=
      [mkDeallocCallee 1 2 (pl.symAddr rustDeallocSym) heap block ($origFn dataVal) (off + len) physAvail slotsAvail freeStackNeed hdealloc]
    refine abiCallOk_midFn_ext_syms 10 0 3 0 $l2P callees (48 + freeStackNeed) (dropExtraSyms pl)
      (fun | [x0, x1, x2] => let origPtr := $origFn dataVal; let cap := off + len; ⌜x0 = dataVal ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 len ∧ dataVal.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧ slicePtr = origPtr + BitVec.ofNat 64 off ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ origPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToUninit origPtr cap ∗ block origPtr cap ∗ heap physAvail slotsAvail | _ => ⌜False⌝)
      (fun _ _ => heap (physAvail + freePhysRefund (off + len)) slotsAvail)
      (fun rb => by dsimp only [promotableDropInlineSpec, aapcs64GprVals]; exact Entails.rfl) (fun _ _ => Entails.rfl)
      (fun envCtx hSym _ _ hEnvCalls =>
        mk_patched_lower $atom $ccTbl $cc $hintsP $l1P $l2P $noTlsThm $lvThm $okThm envCtx freeStackNeed
          (fun d => Arm64ExtCallee.stackOf 10 (48 + freeStackNeed) callees d.sym) hpl hctx
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, callees, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, freeBlockBudgetSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, callees, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, dropExtraSyms, ldadd8RelSym, rustDeallocSym]))
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [hSym, Arm64ExtCallee.symAddrOf, callees, mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, dropExtraSyms]))
      (fun xs _ => by
        match xs with
        | [a0, a1, a2] =>
            prog_inline; intro ab _; dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ⌜a0 = dataVal ∧ a1 = slicePtr ∧ a2 = BitVec.ofNat 64 len ∧ dataVal.getLsbD 0 = true ∧ ($origFn dataVal) ≠ 0#64 ∧ slicePtr = ($origFn dataVal) + BitVec.ofNat 64 off ∧ 1 ≤ off + len ∧ off + len < 2 ^ 63 ∧ ($origFn dataVal).toNat + (off + len) ≤ 2 ^ 64⌝ ∗ _) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩ => ?_
            subst hx0 hx1 hx2 hsl; dsimp only at hnz horig_bnd hdealloc ⊢
            have hbit0' := and1_ne_zero_of_lsb_true hbit0
            have hcap_b63' := and63_eq_zero_of_lsb_false (getLsbD_63_false_of_lt hcap63)
            have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
            have haddU : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 off) (BitVec.ofNat 64 len) = false := by
              dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; exact decide_eq_false (Nat.not_le.mpr hnc)
            prog_steps_block; prog_branch; prog_enter; prog_steps_block
            rw [add_sub_cancel_off, bv_add_ofNat_eq, haddU]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block; prog_branch; prog_enter; prog_steps_block
            refine arm64WpProgTerm_tailCall_ext
              (spec := (mkDeallocCallee (ccTable := $ccTbl) 1 2 (pl.symAddr rustDeallocSym) heap block ($origFn a0) (off + len) physAvail slotsAvail freeStackNeed hdealloc).spec)
              (F := ctx) rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ (fun rets => ?_)
            · simp only [mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, mkV4GprSpec, matchGprList, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ($origFn a0) (off + len) ∗ block ($origFn a0) (off + len) ∗ heap physAvail slotsAvail) ∗ ctx) ?_
              exact AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left ⟨trivial, hnz⟩ Entails.rfl) Entails.rfl
            · simp only [mkDeallocCallee, Arm64ExtCallee.ofAbiCallOk, mkV4GprSpec, matchGprList, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              cases rets with | nil => dsimp only [matchGprList]; sep_cancel | cons _ _ => dsimp only [matchGprList]; exact AtomSep.pure_sepConj_elim_left fun h => False.elim h)
      (hEntryCc := by decide) (hStack := Nat.le_refl _))

promotable_drop_inline_thm promotable_odd_drop_inline_holds promotableOddDropSym sym_promotable_odd_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom bytesPromotableOddDrop_cc bytesPromotableOddDrop_ccTable
  bytesPromotableOddDrop_hints oddDropHints' oddDropL1' oddDropL2' oddDrop_ok' oddDrop_noTls' oddDrop_liveVen false (fun x => x)

promotable_drop_inline_thm promotable_even_drop_inline_holds promotableEvenDropSym sym_promotable_even_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom bytesPromotableEvenDrop_cc bytesPromotableEvenDrop_ccTable
  bytesPromotableEvenDrop_hints evenDropHints' evenDropL1' evenDropL2' evenDrop_ok' evenDrop_noTls' evenDrop_liveVen true (fun x => x &&& 0xfffffffffffffffe#64)

set_option hygiene false in
local macro "promotable_drop_arc_dec_thm" name:ident sym:ident symF:ident atom:ident cc:ident ccTbl:ident
    hints0:ident hintsP:ident l1P:ident l2P:ident okThm:ident noTlsThm:ident lvThm:ident : command => do
  let h0L ← `(Lean.Parser.Tactic.simpLemma| $hints0:term)
  let hPL ← `(Lean.Parser.Tactic.simpLemma| $hintsP:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (sharedPtr refCnt : BitVec 64)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx (promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt) := by
    rw [hpl.$symF]
    let callees : List (Arm64ExtCallee onExit ctx $ccTbl .sysv) :=
      [mkLdadd8Callee 0 1 (pl.symAddr ldadd8RelSym) lseAddr dqLse lseFlag refCnt hldadd]
    refine abiCallOk_midFn_ext_syms 10 0 3 0 $l2P callees 48 (dropExtraSyms pl)
      (fun | [x0, _, _] => ⌜x0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full refCnt | _ => ⌜False⌝)
      (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (fun envCtx hSym _ _ hEnvCalls =>
        mk_patched_lower $atom $ccTbl $cc $hintsP $l1P $l2P $noTlsThm $lvThm $okThm envCtx 0
          (fun d => Arm64ExtCallee.stackOf 10 48 callees d.sym) hpl hctx
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, aarch64Ldadd8Spec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [Arm64ExtCallee.symAddrOf, callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, dropExtraSyms, ldadd8RelSym, rustDeallocSym]))
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [hSym, Arm64ExtCallee.symAddrOf, callees, mkLdadd8Callee, Arm64ExtCallee.ofAbiCallOk, dropExtraSyms]))
      (fun xs _ => by
        match xs with
        | [a0, a1, a2] =>
            prog_inline; intro ab _; dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ⌜a0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64⌝ ∗ _) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbit0, hal, hbnd, hrc_ne⟩ => ?_
            subst hx0; have hbit0' := and1_eq_zero_of_lsb_false hbit0
            have hal16 := shared_plus16_mod8 hal hbnd; have hrc_ne' : refCnt - 1#64 ≠ 0#64 := by bv_omega
            prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_ext_call! => rv
            refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = refCnt⌝ ∗ _) ?_
            refine AtomSep.pure_sepConj_elim_left fun hrv => ?_; subst rv
            prog_steps_block; prog_branch; prog_enter; prog_steps_block
            dsimp only [matchGprList]; rw [add_neg_one_eq_sub_one refCnt]; sep_perm)
      (hEntryCc := by decide) (hStack := Nat.le_refl _))

promotable_drop_arc_dec_thm promotable_odd_drop_arc_dec_holds promotableOddDropSym sym_promotable_odd_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom bytesPromotableOddDrop_cc bytesPromotableOddDrop_ccTable
  bytesPromotableOddDrop_hints oddDropHints' oddDropL1' oddDropL2' oddDrop_ok' oddDrop_noTls' oddDrop_liveVen

promotable_drop_arc_dec_thm promotable_even_drop_arc_dec_holds promotableEvenDropSym sym_promotable_even_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom bytesPromotableEvenDrop_cc bytesPromotableEvenDrop_ccTable
  bytesPromotableEvenDrop_hints evenDropHints' evenDropL1' evenDropL2' evenDrop_ok' evenDrop_noTls' evenDrop_liveVen

set_option hygiene false in
local macro "promotable_drop_arc_last_thm" name:ident sym:ident symF:ident atom:ident cc:ident ccTbl:ident
    hints0:ident hintsP:ident l1P:ident l2P:ident okThm:ident noTlsThm:ident lvThm:ident : command => do
  let h0L ← `(Lean.Parser.Tactic.simpLemma| $hints0:term)
  let hPL ← `(Lean.Parser.Tactic.simpLemma| $hintsP:term)
  `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (lseAddr : BitVec 64) (dqLse : Dfrac)
      (lseFlag : BitVec 8) (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat)
      (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
      (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64))
      (hdealloc1 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed))
      (hdealloc2 : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec heap block sharedPtr 24 (physAvail + freePhysRefund cap) slotsAvail freeStackNeed)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr cap physAvail slotsAvail freeStackNeed) := by
    rw [hpl.$symF]
    let entryAddr := pl.atomAddr ($atom).id
    let symAddr : SymId → BitVec 64 := fun s => if s == 10 then entryAddr else dropExtraSyms pl s
    let stackOf : SymId → Nat := fun s => if s == 10 then 48 + freeStackNeed else if s == 1 then freeStackNeed else 0
    let ldV4 := mkLdadd8V4Spec 1 lseAddr dqLse lseFlag 1#64
    let d1V4 := mkDeallocV4Spec 2 heap block bufPtr cap physAvail slotsAvail
    let d2V4 := mkDeallocV4Spec 2 heap block sharedPtr 24 (physAvail + freePhysRefund cap) slotsAvail
    let ext : arm64V4Arch.EnvCtx := (((Arm64EnvCtx.empty symAddr $ccTbl).withCall 0 1 ldV4).withCall 1 2 d1V4).withCall 1 2 d2V4
    let prog : MidProg := MidProg.empty.add 10 { cc := 0, fn := $l2P, abPred := FrameChunksAbLayout ($hintsP).frameSize ($hintsP).chunks }
    have hldSound : ctx ⊢ FnSpecAt onExit (pl.symAddr ldadd8RelSym) (toCallSpec (CallSig.c 2 1 0 .sysv) ldV4) :=
      AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => AtomSep.sepConj_mono (AtomSep.pure_elim fun ⟨h, _⟩ => AtomSep.pure_intro h) Entails.rfl) hldadd
    have hd1Sound : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym) (toCallSpec (CallSig.c 3 0 freeStackNeed .sysv) d1V4) :=
      AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc1
    have hd2Sound : ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym) (toCallSpec (CallSig.c 3 0 freeStackNeed .sysv) d2V4) :=
      AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc2
    have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
      arm64ExtSound_withCall (cc := aapcs64CallConv 3 0 0 0 false) (sig := CallSig.c 3 0 freeStackNeed .sysv)
        (arm64ExtSound_withCall (cc := aapcs64CallConv 3 0 0 0 false) (sig := CallSig.c 3 0 freeStackNeed .sysv)
          (arm64ExtSound_withCall (cc := aapcs64CallConv 2 1 0 0 false) (sig := CallSig.c 2 1 0 .sysv)
            (arm64ExtSound_empty symAddr $ccTbl stackOf) (by dsimp only [Arm64EnvCtx.withCall, Arm64EnvCtx.empty]; decide) rfl (by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, dropExtraSyms] using hldSound))
          (by dsimp only [Arm64EnvCtx.withCall, Arm64EnvCtx.empty]; decide) rfl (by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, dropExtraSyms] using hd1Sound))
        (by dsimp only [Arm64EnvCtx.withCall, Arm64EnvCtx.empty]; decide) rfl (by simpa [Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, dropExtraSyms] using hd2Sound)
    have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
      (arm64ProgLinked_empty hExtSound).add rfl fun envCtx hSym _ _ hEnvCalls =>
        mk_patched_lower $atom $ccTbl $cc $hintsP $l1P $l2P $noTlsThm $lvThm $okThm envCtx freeStackNeed (fun d => stackOf d.sym) hpl hctx
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, dropExtraSyms, ldadd8RelSym, rustDeallocSym]))
          (by intro d hd; dsimp only [$hPL, patchDeadHints, $h0L] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [hSym, ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, dropExtraSyms])
    have hRes : AbiCallOk onExit (ext.symAddr 10) ctx (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr cap physAvail slotsAvail freeStackNeed) .sysv :=
      abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 0) (tp := 0#64) hLinked
        (by dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty]; decide) (Nat.le_refl _)
        (fun | [x0, _, _] => ⌜x0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ block sharedPtr 24 ∗ heap physAvail slotsAvail | _ => ⌜False⌝)
        (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ heap (physAvail + freePhysRefund cap + freePhysRefund 24) slotsAvail)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (fun xs _ => by
          match xs with
          | [a0, a1, a2] =>
              prog_inline; intro ab _; dsimp only
              refine Entails.trans (by sep_perm : _ ⊢ ⌜a0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧ sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63⌝ ∗ _) ?_
              refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbit0, hsh_nz, hal, hbnd, hbuf_nz, hcap1, hcap63⟩ => ?_
              subst hx0; have hbit0' := and1_eq_zero_of_lsb_false hbit0
              have hal16 := shared_plus16_mod8 hal hbnd; have hal16_7 := and7_eq_zero_of_mod8 hal16
              have hcap_b63' := and63_eq_zero_of_lsb_false (getLsbD_63_false_of_lt hcap63)
              dsimp only [BytesSharedHeaderOwn]
              prog_steps_block; prog_branch; prog_enter; prog_steps_block; prog_ext_call! => rv
              refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = 1#64⌝ ∗ _) ?_
              refine AtomSep.pure_sepConj_elim_left fun hrv => ?_; subst hrv
              prog_steps_block; prog_enter; prog_pure_n 4; refine arm64WpProgOps_assert_erased ?_ ?_
              · simp [envGet, hal16_7]
              · prog_steps_block; prog_branch; prog_enter; prog_steps_block
                have hd1Call : ext.calls 1 2 d1V4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
                prog_ext_call! hd1Call => _; prog_steps_block
                refine arm64WpProgTerm_tailCall_ext_bupd (spec := d2V4) (F := ptsToU8 lseAddr dqLse lseFlag ∗ ctx) rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ (fun rets => ?_)
                · refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 a0 .full bufPtr ∗ ptsToU64 (a0 + 8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (a0 + 16#64) .full (1#64 + 0xffffffffffffffff#64)) ∗ _) ?_
                  refine Entails.trans (AtomSep.sepConj_mono (ptsToU64_triple_to_uninit24 a0 bufPtr (BitVec.ofNat 64 cap) (1#64 + 0xffffffffffffffff#64)) Entails.rfl) ?_
                  refine Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
                  simp only [d2V4, mkDeallocV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit a0 24 ∗ block a0 24 ∗ heap (physAvail + freePhysRefund cap) slotsAvail) ∗ (ptsToU8 lseAddr dqLse lseFlag ∗ ctx)) ?_
                  exact AtomSep.sepConj_mono (AtomSep.pure_sepConj_intro_left ⟨trivial, hsh_nz⟩ Entails.rfl) Entails.rfl
                · simp only [d2V4, mkDeallocV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                  cases rets with | nil => dsimp only [matchGprList]; sep_cancel | cons _ _ => dsimp only [matchGprList]; exact AtomSep.pure_sepConj_elim_left fun h => False.elim h)
    simpa [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hRes)

promotable_drop_arc_last_thm promotable_odd_drop_arc_last_holds promotableOddDropSym sym_promotable_odd_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom bytesPromotableOddDrop_cc bytesPromotableOddDrop_ccTable
  bytesPromotableOddDrop_hints oddDropHints' oddDropL1' oddDropL2' oddDrop_ok' oddDrop_noTls' oddDrop_liveVen

promotable_drop_arc_last_thm promotable_even_drop_arc_last_holds promotableEvenDropSym sym_promotable_even_drop
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom bytesPromotableEvenDrop_cc bytesPromotableEvenDrop_ccTable
  bytesPromotableEvenDrop_hints evenDropHints' evenDropL1' evenDropL2' evenDrop_ok' evenDrop_noTls' evenDrop_liveVen

end LibsignalBinary.Proofs.Wire.BytesStaticPromotable
