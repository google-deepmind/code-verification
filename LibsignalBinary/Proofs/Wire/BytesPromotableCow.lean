/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import LibsignalBinary.Proofs.Wire.WireV2Defs
import ProofLib
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import GeneratedLean.VDec.WireBytesPromotableOddCloneDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenCloneDecomp
import GeneratedLean.VDec.WireBytesShallowCloneVecDecomp
import GeneratedLean.VDec.WireBytesPromotableOddToVecDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenToVecDecomp
import GeneratedLean.VDec.WireBytesSharedToVecImplDecomp
import GeneratedLean.VDec.WireBytesPromotableOddToMutDecomp
import GeneratedLean.VDec.WireBytesPromotableEvenToMutDecomp
import GeneratedLean.VDec.WireBytesSharedToMutImplDecomp

/-!
# `bytes` Promotable `clone`, `to_vec`, and `to_mut` Proofs (`Wire.BytesPromotableCow`)

Proves the 12 promotable clone / conversion contracts of `WireBytesContracts` (`LibsignalBinary`)
via ProofLib V2 (`wp_steps` / `wp_call` / `wp_tail_call` / `liftFn_abi_liveVen`):
- `promotable_{odd,even}_clone` (`KIND_ARC` increment and `KIND_VEC` `shallow_clone_vec` CAS promotion),
- `promotable_{odd,even}_to_vec` (`KIND_VEC` inline `memmove` and unique `KIND_ARC` `shared_to_vec_impl`),
- `promotable_{odd,even}_to_mut` (`KIND_VEC` inline conversion and unique `KIND_ARC` `shared_to_mut_impl`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesPromotableCow

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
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
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Generated.Wire (
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  promotableOddCloneSym promotableEvenCloneSym
  promotableOddToVecSym promotableEvenToVecSym
  promotableOddToMutSym promotableEvenToMutSym
  ldadd8RelaxSym cas8AcqRelSym
  WireBytesPlacement WireBytesLoadedCtx
  bytesMutOrigCapRepr bytesMutInlineData
  VecU8HeaderOwn BytesValOwn BytesSharedHeaderOwn BytesMutValOwn
  promotableCloneArcSpec promotableCloneInlineSpec
  promotableToVecInlineSpec promotableToVecArcUniqueSpec
  promotableToMutInlineSpec promotableToMutArcUniqueSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  getLsbD_63_false_of_lt
  add_sub_cancel_off bv_add_ofNat_eq bv_add_no_carry_of_lt64 shared_plus16_mod8
)
open LibsignalBinary.Proofs.Wire.WireV2Defs (
  abiC abiSret fnSpecAt_of_abi liftFn_abi_liveVen
  argsMatch_c4 argsMatch_c6 argsMatch_sret3
  isAligned_X64_of_mod8 ptsToU64_triple_to_uninit24
  entails_pure_and_left ldadd8CallSpec cas8CallSpec
)
open GeneratedLean.VDec.WireBytesPromotableOddCloneDecomp (
  wireBytesPromotableOddCloneMachCFG wireBytesPromotableOddCloneHints
  wireBytesPromotableOddCloneIR wireBytesPromotableOddClone_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenCloneDecomp (
  wireBytesPromotableEvenCloneMachCFG wireBytesPromotableEvenCloneHints
  wireBytesPromotableEvenCloneIR wireBytesPromotableEvenClone_decompiled
)
open GeneratedLean.VDec.WireBytesShallowCloneVecDecomp (
  wireBytesShallowCloneVecMachCFG wireBytesShallowCloneVecHints
  wireBytesShallowCloneVecIR wireBytesShallowCloneVec_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableOddToVecDecomp (
  wireBytesPromotableOddToVecMachCFG wireBytesPromotableOddToVecHints
  wireBytesPromotableOddToVecIR wireBytesPromotableOddToVec_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenToVecDecomp (
  wireBytesPromotableEvenToVecMachCFG wireBytesPromotableEvenToVecHints
  wireBytesPromotableEvenToVecIR wireBytesPromotableEvenToVec_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToVecImplDecomp (
  wireBytesSharedToVecImplMachCFG wireBytesSharedToVecImplHints
  wireBytesSharedToVecImplIR wireBytesSharedToVecImpl_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableOddToMutDecomp (
  wireBytesPromotableOddToMutMachCFG wireBytesPromotableOddToMutHints
  wireBytesPromotableOddToMutIR wireBytesPromotableOddToMut_decompiled
)
open GeneratedLean.VDec.WireBytesPromotableEvenToMutDecomp (
  wireBytesPromotableEvenToMutMachCFG wireBytesPromotableEvenToMutHints
  wireBytesPromotableEvenToMutIR wireBytesPromotableEvenToMut_decompiled
)
open GeneratedLean.VDec.WireBytesSharedToMutImplDecomp (
  wireBytesSharedToMutImplMachCFG wireBytesSharedToMutImplHints
  wireBytesSharedToMutImplIR wireBytesSharedToMutImpl_decompiled
)

/-! ## 1. Pure Slice, BitVector & Pair-Load Helpers -/

theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have h : BitVec.ofNat 64 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  rw [← h]
  exact getLsbD_63_false_of_lt hx

theorem readSlice_pair64_w0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
    List.take_of_length_le (by simp)
  rw [h]; exact AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

theorem readSlice_pair64_w8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
    List.take_of_length_le (by simp)
  rw [h, AtomSep.word64OfBytesLE_append_leBytes64_eight]; exact AtomSep.word64OfBytesLE_leBytes64 b

theorem writeSlice_zero_readSlice_eq (bufBs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bufBs.length) :
    AtomSep.Pure.writeSlice bufBs 0 (AtomSep.Pure.readSlice bufBs off len) =
      (bufBs.drop off).take len ++ bufBs.drop len := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  have hlen : ((bufBs.drop off).take len).length = len := by simp [List.length_take]; omega
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hlen]

private theorem lsr59_zero_of_lt {off : Nat} (hoff : off < 2 ^ 59) :
    (BitVec.ofNat 64 off) >>> 59 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem add_ofNat_ne_self_of_pos_lt {base : BitVec 64} {off : Nat}
    (hpos : 0 < off) (hlt : off < 2 ^ 64) : base + BitVec.ofNat 64 off ≠ base := by
  intro heq
  have h0 : BitVec.ofNat 64 off = 0#64 := by
    simpa [BitVec.add_comm base, BitVec.add_sub_cancel] using congrArg (· - base) heq
  have htn : (BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at htn; omega

theorem bv_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm b d, ← bv_add_ofNat_eq d b, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem bv_not_lt_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega

private theorem csel_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = true then 0#64
      else BitVec.ofNat 64 a - BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [decide_eq_false (bv_not_lt_of_le hle ha)]; exact bv_sub_ofNat_eq hle ha

private theorem inline_data_zero_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) =
      bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

private theorem inline_data_off_eq (off cap : BitVec 64) :
    ((1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) + (off <<< 5)) =
      bytesMutInlineData off cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

/-! ## 2. `promotable_{odd,even}_clone` (`KIND_ARC` & `shallow_clone_vec` `KIND_VEC`) -/

private theorem oddClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableOddCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableOddCloneMachCFG.liveCallOffsets = [0x2c, 0x78] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl
  · exact hpl.ven_odd_clone_ldadd
  · exact hpl.ven_odd_clone_shallow

private theorem evenClone_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableEvenCloneMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableEvenCloneMachCFG.liveCallOffsets = [0x2c, 0x78] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl
  · exact hpl.ven_even_clone_ldadd
  · exact hpl.ven_even_clone_shallow

theorem promotable_odd_clone_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
      (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  rw [hpl.sym_promotable_odd_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
    refCnt dqData
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_relax") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesPromotableOddCloneMachCFG wireBytesPromotableOddCloneHints
    wireBytesPromotableOddCloneIR spec (abiSret 3 spec) 0 hcode (oddClone_liveVen hpl)
    wireBytesPromotableOddClone_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableCloneArcSpec, wireBytesPromotableOddCloneHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableCloneArcSpec, BytesValOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddCloneIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hdata [hrc hsret]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩
  subst hx0 hx1 hx2 hx8
  have _ := isAligned_X64_of_mod8 hdal
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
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
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at href_b63; simp [href_b63] at hbr63
  wp_steps
  rw [show wireBytesPromotableOddCloneMachCFG.symSigs[2]? =
      some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
  dsimp only; rw [BitVec.add_zero]
  wp_steps
  wp_ret

theorem promotable_even_clone_arc_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
      (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
        refCnt dqData) := by
  rw [hpl.sym_promotable_even_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
    refCnt dqData
  let ldSpec := ldadd8CallSpec lseAddr dqLse lseFlag refCnt
  have hldV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_ldadd8_relax") ldSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hldadd
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenCloneMachCFG wireBytesPromotableEvenCloneHints
    wireBytesPromotableEvenCloneIR spec (abiSret 3 spec) 0 hcode (evenClone_liveVen hpl)
    wireBytesPromotableEvenClone_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableCloneArcSpec, wireBytesPromotableEvenCloneHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableCloneArcSpec, BytesValOwn, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenCloneIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hdata [hrc hsret]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩
  subst hx0 hx1 hx2 hx8
  have _ := isAligned_X64_of_mod8 hdal
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have href_b63 := getLsbD_63_false_of_toNat_lt href63
  iDestruct (hldV2) with [#hctx] as #hldC
  dsimp only [ptsToU64]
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
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  wp_steps
  wp_branch hbr63
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at href_b63; simp [href_b63] at hbr63
  wp_steps
  rw [show wireBytesPromotableEvenCloneMachCFG.symSigs[2]? =
      some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
  dsimp only; rw [BitVec.add_zero]
  wp_steps
  wp_ret

/-- Internal `shallow_clone_vec(sretPtr, dataPtr, dataVal, origPtr, ptr, len)` contract. -/
private def shallowCloneVecSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let cap := off + len
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = dataVal ∧
      rb.x3 = origPtr ∧ rb.x4 = ptr ∧ rb.x5 = BitVec.ofNat 64 len ∧
      dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      ptr = origPtr + BitVec.ofNat 64 off ∧
      origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr .full dataVal ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := off + len
    ∃ₛ sharedPtr : BitVec 64,
      ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
        sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 dataPtr .full sharedPtr ∗
      BytesSharedHeaderOwn sharedPtr origPtr (BitVec.ofNat 64 cap) 2#64 ∗
      block sharedPtr 24 ∗
      BytesValOwn sretPtr
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
        ptr (BitVec.ofNat 64 len) sharedPtr ∗
      heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)

private def shallowCloneVecDead : List Nat := [4, 5]

private theorem shallowCloneVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead).liveCallOffsets =
      [0x30, 0x3c, 0x6c] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_shallow_shim
  · exact hpl.ven_shallow_alloc
  · exact hpl.ven_shallow_cas

private theorem shallow_clone_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr dataPtr dataVal origPtr ptr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id) ctx
      (shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal origPtr ptr off len physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let casSpec := cas8CallSpec lseAddr dqLse lseFlag dataVal
  have hshimV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (abiC 0 0 rustNoAllocShimSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hallocV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") (abiC 2 1 allocSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hcasV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq_rel") casSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hcas
  refine liftFn_abi_liveVen _
    (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead)
    wireBytesShallowCloneVecHints
    (wireBytesShallowCloneVecIR.markDeadBlocks shallowCloneVecDead)
    spec (abiC 6 0 spec) allocStackNeed hcode (shallowCloneVec_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks shallowCloneVecDead wireBytesShallowCloneVec_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, shallowCloneVecSpec, wireBytesShallowCloneVecHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := argsMatch_c6 hmatch
  dsimp only [spec, shallowCloneVecSpec, BytesSharedHeaderOwn, BytesValOwn, abiC, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesShallowCloneVecIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hdata [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hdal, hdbnd, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx3 hx4 hx5 hptr
  iDestruct (hshimV2) with [#hctx] as #hshimC
  iDestruct (hallocV2) with [#hctx] as #hallocC
  iDestruct (hcasV2) with [#hctx] as #hcasC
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
    · exact ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
    · iFrame
  iIntros %sharedPtr [hsh_p [hu24 [hblk hheap']]]
  iDestruct hsh_p as %hsh_p; rcases hsh_p with ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
  rw [show (BitVec.zeroExtend 64 0x18#32).toNat = 24 from rfl] at hsh_va hsh_64 ⊢
  wp_steps
  wp_branch hbr_null
  · exfalso; exact hsh_nz (beq_iff_eq.mp hbr_null)
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  wp_steps
  wp_branch hbr_ovf
  · exfalso; rw [add_sub_cancel_off a3 off] at hbr_ovf; simp at hbr_ovf; omega
  rw [add_sub_cancel_off a3 off, bv_add_ofNat_eq off len]
  wp_steps
  wp_call casSpec
  dsimp only [casSpec, cas8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hdata]
  · iSplit; · exact hdal
    iFrame
  iIntros %rv [hrv_p [hlse' hdata']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  rw [show (wireBytesShallowCloneVecMachCFG.markDeadBlocks shallowCloneVecDead).symSigs[5]? =
      some (.atom rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtomId 0, 0, 0) from rfl]
  dsimp only; rw [BitVec.add_zero]
  wp_steps
  wp_ret
  rw [show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
  iExists sharedPtr
  iSplit; · exact ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
  iFrame!

theorem promotable_odd_clone_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal ptr sretPtr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
      (promotableCloneInlineSpec false pl heap block lseAddr dqLse lseFlag
        dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_promotable_odd_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableCloneInlineSpec false pl heap block lseAddr dqLse lseFlag
    dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed
  let shSpec := shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal dataVal ptr off len physAvail slotsAvail allocStackNeed
  have hshV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId) (abiC 6 0 shSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal dataVal ptr off len physAvail slotsAvail allocStackNeed
        hpl hctx hshim halloc hcas)
  refine liftFn_abi_liveVen _ wireBytesPromotableOddCloneMachCFG wireBytesPromotableOddCloneHints
    wireBytesPromotableOddCloneIR spec (abiSret 3 spec) (32 + allocStackNeed) hcode
    (oddClone_liveVen hpl) wireBytesPromotableOddClone_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableCloneInlineSpec, wireBytesPromotableOddCloneHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableCloneInlineSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddCloneIR, VDec.IR.allocasUninit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iIntros [#hctx [[hpre [hlse [hdata [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx8 hptr
  have _ := isAligned_X64_of_mod8 hdal
  iDestruct (hshV2) with [#hctx] as #hshC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_tail_call (abiC 6 0 shSpec)
    · dsimp only [shSpec, shallowCloneVecSpec, abiC, CallSig.c, wireBytesPromotableOddCloneHints]; omega
    dsimp only [abiC, shSpec, shallowCloneVecSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hlse hdata hsret hheap]
    · iSplit
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdal, hdbnd, rfl, horig_bnd, hcap64, hsret32, hphys, hslots⟩
      · dsimp only [ptsToU64]; iFrame
    iIntros %_ret hpost
    iFrame
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

theorem promotable_even_clone_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal ptr sretPtr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal)) :
    AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
      (promotableCloneInlineSpec true pl heap block lseAddr dqLse lseFlag
        dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_promotable_even_clone]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableCloneInlineSpec true pl heap block lseAddr dqLse lseFlag
    dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed
  let shSpec := shallowCloneVecSpec pl heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal (dataVal &&& 0xfffffffffffffffe#64) ptr off len
    physAvail slotsAvail allocStackNeed
  have hshV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtomId) (abiC 6 0 shSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag
        sretPtr dataPtr dataVal (dataVal &&& 0xfffffffffffffffe#64) ptr off len
        physAvail slotsAvail allocStackNeed hpl hctx hshim halloc hcas)
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenCloneMachCFG wireBytesPromotableEvenCloneHints
    wireBytesPromotableEvenCloneIR spec (abiSret 3 spec) (32 + allocStackNeed) hcode
    (evenClone_liveVen hpl) wireBytesPromotableEvenClone_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableCloneInlineSpec, wireBytesPromotableEvenCloneHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableCloneInlineSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenCloneIR, VDec.IR.allocasUninit]
  simp only [↓reduceIte]
  iIntros [#hctx [[hpre [hlse [hdata [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩
  subst hx0 hx1 hx2 hx8 hptr
  have _ := isAligned_X64_of_mod8 hdal
  iDestruct (hshV2) with [#hctx] as #hshC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_tail_call (abiC 6 0 shSpec)
    · dsimp only [shSpec, shallowCloneVecSpec, abiC, CallSig.c, wireBytesPromotableEvenCloneHints]; omega
    dsimp only [abiC, shSpec, shallowCloneVecSpec, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hlse hdata hsret hheap]
    · iSplit
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdal, hdbnd, rfl, horig_bnd, hcap64, hsret32, hphys, hslots⟩
      · dsimp only [ptsToU64]; iFrame
    iIntros %_ret hpost
    iFrame
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

/-! ## 3. `promotable_{odd,even}_to_vec` (`KIND_VEC` & Unique `KIND_ARC`) -/

private theorem oddToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableOddToVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableOddToVecMachCFG.liveCallOffsets = [0x3c, 0x58] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl
  · exact hpl.ven_odd_to_vec_shared
  · exact hpl.ven_odd_to_vec_memmove

private theorem evenToVec_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ wireBytesPromotableEvenToVecMachCFG.liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom.id off = none := by
  intro off hoff
  rw [show wireBytesPromotableEvenToVecMachCFG.liveCallOffsets = [0x38, 0x58] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl
  · exact hpl.ven_even_to_vec_shared
  · exact hpl.ven_even_to_vec_memmove

theorem promotable_odd_to_vec_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec dataVal bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
      (promotableToVecInlineSpec false dataVal ptr sretPtr bufBs off len) := by
  rw [hpl.sym_promotable_odd_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToVecInlineSpec false dataVal ptr sretPtr bufBs off len
  have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
      (abiC 3 1 (memmoveInBufSpec dataVal bufBs 0 off)) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemmove
  refine liftFn_abi_liveVen _ wireBytesPromotableOddToVecMachCFG wireBytesPromotableOddToVecHints
    wireBytesPromotableOddToVecIR spec (abiSret 3 spec) 0 hcode (oddToVec_liveVen hpl)
    wireBytesPromotableOddToVec_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToVecInlineSpec, wireBytesPromotableOddToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToVecInlineSpec, VecU8HeaderOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableOddToVecIR, VDec.IR.allocasUninit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iIntros [#hctx [[hpre [hbuf hsret]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  iDestruct (hmvV2) with [#hctx] as #hmvC
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off a0 off] at hbr_ovf; simp at hbr_ovf; omega
    rw [add_sub_cancel_off a0 off, bv_add_ofNat_eq off len]
    wp_steps
    wp_call (abiC 3 1 (memmoveInBufSpec a0 bufBs 0 off))
    dsimp only [abiC, memmoveInBufSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbuf]
    · iSplit
      · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
      · iExact hbuf
    iIntros %_mv hbuf'
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
    wp_steps
    wp_ret
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

theorem promotable_even_to_vec_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec (dataVal &&& 0xfffffffffffffffe#64) bufBs 0 off)) :
    AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
      (promotableToVecInlineSpec true dataVal ptr sretPtr bufBs off len) := by
  rw [hpl.sym_promotable_even_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToVecInlineSpec true dataVal ptr sretPtr bufBs off len
  have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
      (abiC 3 1 (memmoveInBufSpec (dataVal &&& 0xfffffffffffffffe#64) bufBs 0 off)) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemmove
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenToVecMachCFG wireBytesPromotableEvenToVecHints
    wireBytesPromotableEvenToVecIR spec (abiSret 3 spec) 0 hcode (evenToVec_liveVen hpl)
    wireBytesPromotableEvenToVec_decompiled (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToVecInlineSpec, wireBytesPromotableEvenToVecHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToVecInlineSpec, VecU8HeaderOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableEvenToVecIR, VDec.IR.allocasUninit]
  simp only [↓reduceIte]
  iIntros [#hctx [[hpre [hbuf hsret]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  iDestruct (hmvV2) with [#hctx] as #hmvC
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off] at hbr_ovf; simp at hbr_ovf; omega
    rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off, bv_add_ofNat_eq off len]
    wp_steps
    wp_call (abiC 3 1 (memmoveInBufSpec (a0 &&& 0xfffffffffffffffe#64) bufBs 0 off))
    dsimp only [abiC, memmoveInBufSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbuf]
    · iSplit
      · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
      · iExact hbuf
    iIntros %_mv hbuf'
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
    wp_steps
    wp_ret
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

@[expose] def sharedToVecImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsTo bufPtr .full bufBs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsTo bufPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToVecUniqueDead : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

private theorem sharedToVecUnique_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecUniqueDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecUniqueDead).liveCallOffsets =
      [0x34, 0x50, 0x60] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl
  · exact hpl.ven_shared_to_vec_cas
  · exact hpl.ven_shared_to_vec_dealloc1
  · exact hpl.ven_shared_to_vec_memmove

theorem shared_to_vec_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hcas : AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
      (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64))
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveInBufSpec bufPtr bufBs 0 off)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id) ctx
      (sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
  let casSpec := cas8CallSpec lseAddr dqLse lseFlag 1#64
  let dSpec := freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed
  have hcasV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq_rel") casSpec :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) hcas
  have hdV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 dSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc
  have hmvV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
      (abiC 3 1 (memmoveInBufSpec bufPtr bufBs 0 off)) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemmove
  refine liftFn_abi_liveVen _
    (wireBytesSharedToVecImplMachCFG.markDeadBlocks sharedToVecUniqueDead)
    wireBytesSharedToVecImplHints
    (wireBytesSharedToVecImplIR.markDeadBlocks sharedToVecUniqueDead)
    spec (abiC 4 0 spec) freeStackNeed hcode (sharedToVecUnique_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToVecUniqueDead wireBytesSharedToVecImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToVecImplUniqueSpec, wireBytesSharedToVecImplHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  dsimp only [spec, sharedToVecImplUniqueSpec, BytesSharedHeaderOwn, VecU8HeaderOwn, abiC,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals,
    VDec.V2.abiValOfVal, List.map, wireBytesSharedToVecImplIR, VDec.IR.IRFn.markDeadBlocks,
    VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [[hbuf [hcap hrc]] [hblk [hmem [hsret hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx3 hptr
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iDestruct (hcasV2) with [#hctx] as #hcasC
  iDestruct (hdV2) with [#hctx] as #hdC
  iDestruct (hmvV2) with [#hctx] as #hmvC
  wp_steps
  wp_call casSpec
  dsimp only [casSpec, cas8CallSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hrc]
  · iSplit; · exact hal16
    iFrame
  iIntros %rv [hrv_p [hlse' hrc']]
  iDestruct hrv_p as %hrv_p; rw [hrv_p]
  simp only [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl, beq_self_eq_true, ↓reduceIte]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  dsimp only [ptsToU64]
  wp_steps
  iCombine hcap hrc' as hcap_rc
  iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a1 bufPtr (BitVec.ofNat 64 bufBs.length) 0#64)
    with [hhdr] as hush
  wp_call (abiC 3 0 dSpec)
  · exact Nat.le_refl _
  dsimp only [abiC, dSpec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblk hheap]
  · iSplit; · exact ⟨rfl, hsh_nz⟩
    iFrame
  iIntros hheap'
  wp_steps
  wp_call (abiC 3 1 (memmoveInBufSpec bufPtr bufBs 0 off))
  dsimp only [abiC, memmoveInBufSpec, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hmem]
  · iSplit
    · rw [hlen_toNat]; exact ⟨by simp, rfl, by omega, hle, by omega, hbuf_bnd⟩
    · iExact hmem
  iIntros %_mv hmem'
  rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
  wp_steps
  wp_ret

theorem promotable_odd_to_vec_arc_unique_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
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
    AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
      (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
    sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed
  let implSpec := sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
  have himplV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId) (abiC 4 0 implSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
        hpl hctx hcas hdealloc hmemmove)
  refine liftFn_abi_liveVen _ wireBytesPromotableOddToVecMachCFG wireBytesPromotableOddToVecHints
    wireBytesPromotableOddToVecIR spec (abiSret 3 spec) (32 + freeStackNeed) hcode
    (oddToVec_liveVen hpl) wireBytesPromotableOddToVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToVecArcUniqueSpec, wireBytesPromotableOddToVecHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToVecArcUniqueSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddToVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hhdr [hblk [hmem [hsret hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx8 hptr
  iDestruct (himplV2) with [#hctx] as #himplC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_tail_call (abiC 4 0 implSpec)
  · dsimp only [implSpec, sharedToVecImplUniqueSpec, abiC, CallSig.c, wireBytesPromotableOddToVecHints]; omega
  dsimp only [abiC, implSpec, sharedToVecImplUniqueSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hhdr hblk hmem hsret hheap]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hle, hcap63, hbuf_bnd, hsret24⟩
    · iFrame
  iIntros %_ret hpost
  iFrame

theorem promotable_even_to_vec_arc_unique_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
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
    AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
      (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
        sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_to_vec]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
    sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed
  let implSpec := sharedToVecImplUniqueSpec heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
  have himplV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtomId) (abiC 4 0 implSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
        sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
        hpl hctx hcas hdealloc hmemmove)
  refine liftFn_abi_liveVen _ wireBytesPromotableEvenToVecMachCFG wireBytesPromotableEvenToVecHints
    wireBytesPromotableEvenToVecIR spec (abiSret 3 spec) (32 + freeStackNeed) hcode
    (evenToVec_liveVen hpl) wireBytesPromotableEvenToVec_decompiled
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToVecArcUniqueSpec, wireBytesPromotableEvenToVecHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToVecArcUniqueSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenToVecIR, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hlse [hhdr [hblk [hmem [hsret hheap]]]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩
  subst hx0 hx1 hx2 hx8 hptr
  iDestruct (himplV2) with [#hctx] as #himplC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_tail_call (abiC 4 0 implSpec)
  · dsimp only [implSpec, sharedToVecImplUniqueSpec, abiC, CallSig.c, wireBytesPromotableEvenToVecHints]; omega
  dsimp only [abiC, implSpec, sharedToVecImplUniqueSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hlse hhdr hblk hmem hsret hheap]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hle, hcap63, hbuf_bnd, hsret24⟩
    · iFrame
  iIntros %_ret hpost
  iFrame

/-! ## 4. `promotable_{odd,even}_to_mut` (`KIND_VEC` & Unique `KIND_ARC`) -/

private def promotableToMutDead : List Nat := [7, 8]

private theorem oddToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesPromotableOddToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesPromotableOddToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets =
      [0x40] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl
  exact hpl.ven_odd_to_mut_shared

private theorem evenToMut_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesPromotableEvenToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesPromotableEvenToMutMachCFG.markDeadBlocks promotableToMutDead).liveCallOffsets =
      [0x3c] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl
  exact hpl.ven_even_to_mut_shared

theorem promotable_odd_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
      (promotableToMutInlineSpec false dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_odd_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToMutInlineSpec false dataVal ptr sretPtr off len
  refine liftFn_abi_liveVen _
    (wireBytesPromotableOddToMutMachCFG.markDeadBlocks promotableToMutDead)
    wireBytesPromotableOddToMutHints
    (wireBytesPromotableOddToMutIR.markDeadBlocks promotableToMutDead)
    spec (abiSret 3 spec) 0 hcode (oddToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead wireBytesPromotableOddToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToMutInlineSpec, wireBytesPromotableOddToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToMutInlineSpec, BytesMutValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableOddToMutIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iIntros [#hctx [[hpre hsret] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off a0 off] at hbr_ovf; simp at hbr_ovf; omega
    rw [add_sub_cancel_off a0 off, bv_add_ofNat_eq off len]
    wp_steps
    by_cases hoff0 : off = 0
    · subst hoff0
      simp only [Nat.zero_add] at *
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      wp_branch hbr_eq
      · wp_steps
        wp_jump
        wp_steps
        wp_ret
        rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
            show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
            show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
        simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_eq]
        iFrame!
      · exfalso; simp at hbr_eq
    · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := a0) (Nat.pos_of_ne_zero hoff0) (by omega)
      have hlsr59 := lsr59_zero_of_lt hoff59
      wp_branch hbr_eq
      · exfalso; simp at hbr_eq; exact hne_ptr (by rw [hbr_eq, BitVec.add_zero])
      wp_steps
      wp_branch hbr_lsr
      · exfalso; rw [hlsr59] at hbr_lsr; simp at hbr_lsr
      wp_steps
      wp_jump
      wp_steps
      wp_jump
      wp_steps
      wp_ret
      rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
          show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
          show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      simp only [AtomSep.conditionHolds_CC_subPState,
        csel_sub_of_le (a := off + len) (b := off) (by omega) hcap64,
        Nat.add_sub_cancel_left, inline_data_off_eq]
      iFrame!
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

theorem promotable_even_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
      (promotableToMutInlineSpec true dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_even_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToMutInlineSpec true dataVal ptr sretPtr off len
  refine liftFn_abi_liveVen _
    (wireBytesPromotableEvenToMutMachCFG.markDeadBlocks promotableToMutDead)
    wireBytesPromotableEvenToMutHints
    (wireBytesPromotableEvenToMutIR.markDeadBlocks promotableToMutDead)
    spec (abiSret 3 spec) 0 hcode (evenToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead wireBytesPromotableEvenToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToMutInlineSpec, wireBytesPromotableEvenToMutHints, abiSret, CallSig.sret])
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToMutInlineSpec, BytesMutValOwn, abiSret, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, wireBytesPromotableEvenToMutIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  simp only [↓reduceIte]
  iIntros [#hctx [[hpre hsret] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx8 hptr
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  wp_steps
  wp_branch hbr_b0
  · wp_steps
    wp_branch hbr_ovf
    · exfalso; rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off] at hbr_ovf; simp at hbr_ovf; omega
    rw [add_sub_cancel_off (a0 &&& 0xfffffffffffffffe#64) off, bv_add_ofNat_eq off len]
    wp_steps
    by_cases hoff0 : off = 0
    · subst hoff0
      simp only [Nat.zero_add] at *
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      wp_branch hbr_eq
      · wp_steps
        wp_jump
        wp_steps
        wp_ret
        rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
            show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
            show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
        simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_eq]
        iFrame!
      · exfalso; simp at hbr_eq
    · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := a0 &&& 0xfffffffffffffffe#64)
        (Nat.pos_of_ne_zero hoff0) (by omega)
      have hlsr59 := lsr59_zero_of_lt hoff59
      wp_branch hbr_eq
      · exfalso; simp at hbr_eq; exact hne_ptr (by rw [hbr_eq, BitVec.add_zero])
      wp_steps
      wp_branch hbr_lsr
      · exfalso; rw [hlsr59] at hbr_lsr; simp at hbr_lsr
      wp_steps
      wp_jump
      wp_steps
      wp_jump
      wp_steps
      wp_ret
      rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
          show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
          show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      simp only [AtomSep.conditionHolds_CC_subPState,
        csel_sub_of_le (a := off + len) (b := off) (by omega) hcap64,
        Nat.add_sub_cancel_left, inline_data_off_eq]
      iFrame!
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0

@[expose] def sharedToMutImplUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = sharedPtr ∧ rb.x2 = ptr ∧ rb.x3 = BitVec.ofNat 64 len ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail

private def sharedToMutUniqueDead : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem sharedToMutUnique_liveVen {pl : LinkPlacement} (hpl : WireBytesPlacement pl) :
    ∀ off ∈ (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutUniqueDead).liveCallOffsets,
      pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id off = none := by
  intro off hoff
  rw [show (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutUniqueDead).liveCallOffsets =
      [0x48] by decide] at hoff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl
  exact hpl.ven_shared_to_mut_dealloc1

theorem shared_to_mut_impl_unique_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr sharedPtr bufPtr ptr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id) ctx
      (sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
        off len cap physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
    off len cap physAvail slotsAvail freeStackNeed
  let dSpec := freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed
  have hdV2 : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") (abiC 3 0 dSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc
  refine liftFn_abi_liveVen _
    (wireBytesSharedToMutImplMachCFG.markDeadBlocks sharedToMutUniqueDead)
    wireBytesSharedToMutImplHints
    (wireBytesSharedToMutImplIR.markDeadBlocks sharedToMutUniqueDead)
    spec (abiC 4 0 spec) freeStackNeed hcode (sharedToMutUnique_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks sharedToMutUniqueDead wireBytesSharedToMutImpl_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, sharedToMutImplUniqueSpec, wireBytesSharedToMutImplHints, abiC, CallSig.c])
  intro ab args _ hmatch
  obtain ⟨a0, a1, a2, a3, rfl⟩ := argsMatch_c4 hmatch
  dsimp only [spec, sharedToMutImplUniqueSpec, BytesSharedHeaderOwn, BytesMutValOwn, abiC,
    CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals,
    VDec.V2.abiValOfVal, List.map, wireBytesSharedToMutImplIR, VDec.IR.IRFn.markDeadBlocks,
    VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [[hbuf [hcap hrc]] [hblk [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx3 hptr
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have _ := isAligned_X64_of_mod8 hal16
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  iDestruct (hdV2) with [#hctx] as #hdC
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hbr_ne
  · exfalso; simp at hbr_ne
  wp_steps
  iCombine hcap hrc as hcap_rc
  iCombine hbuf hcap_rc as hhdr
  iMod (ptsToU64_triple_to_uninit24 a1 bufPtr (BitVec.ofNat 64 cap) 1#64) with [hhdr] as hush
  wp_call (abiC 3 0 dSpec)
  · exact Nat.le_refl _
  dsimp only [abiC, dSpec, freeBlockBudgetSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hush hblk hheap]
  · iSplit; · exact ⟨rfl, hsh_nz⟩
    iFrame
  iIntros hheap'
  wp_steps
  wp_branch hbr_ovf
  · exfalso; rw [add_sub_cancel_off bufPtr off] at hbr_ovf; simp at hbr_ovf; omega
  rw [add_sub_cancel_off bufPtr off, bv_add_ofNat_eq off len]
  wp_steps
  by_cases hoff0 : off = 0
  · subst hoff0
    simp only [Nat.zero_add, Nat.sub_zero] at *
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    wp_branch hbr_eq
    · wp_steps
      wp_ret
      rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
          show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
          show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      simp only [AtomSep.conditionHolds_CC_subPState, inline_data_zero_eq]
      iFrame!
    · exfalso; simp at hbr_eq
  · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := bufPtr) (Nat.pos_of_ne_zero hoff0) (by omega)
    have hlsr59 := lsr59_zero_of_lt hoff59
    have hnot_lt_cap := bv_not_lt_of_le (a := cap) (b := off) (by omega) hcap64
    wp_branch hbr_eq
    · exfalso; simp at hbr_eq; exact hne_ptr (by rw [hbr_eq, BitVec.add_zero])
    wp_steps
    wp_branch hbr_lsr
    · exfalso; rw [hlsr59] at hbr_lsr; simp at hbr_lsr
    wp_steps
    wp_jump
    wp_steps
    wp_branch hbr_cap_lo
    · exfalso; simp only [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq] at hbr_cap_lo
      exact hnot_lt_cap hbr_cap_lo
    wp_steps
    wp_jump
    wp_steps
    wp_ret
    rw [show BitVec.zeroExtend 64 0x40#32 = 64#64 from rfl,
        show BitVec.zeroExtend 64 7#32 = 7#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    simp only [AtomSep.conditionHolds_CC_subPState,
      csel_sub_of_le (a := off + len) (b := off) (by omega) (by omega),
      Nat.add_sub_cancel_left, bv_sub_ofNat_eq (a := cap) (b := off) (by omega) hcap64,
      inline_data_off_eq]
    iFrame!

theorem promotable_odd_to_mut_arc_unique_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
      (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_odd_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
    off len cap physAvail slotsAvail freeStackNeed
  let implSpec := sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
    off len cap physAvail slotsAvail freeStackNeed
  have himplV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId) (abiC 4 0 implSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shared_to_mut_impl_unique_atom_ok heap block
        sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
        hpl hctx hdealloc)
  refine liftFn_abi_liveVen _
    (wireBytesPromotableOddToMutMachCFG.markDeadBlocks promotableToMutDead)
    wireBytesPromotableOddToMutHints
    (wireBytesPromotableOddToMutIR.markDeadBlocks promotableToMutDead)
    spec (abiSret 3 spec) (16 + freeStackNeed) hcode (oddToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead wireBytesPromotableOddToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToMutArcUniqueSpec, wireBytesPromotableOddToMutHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToMutArcUniqueSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableOddToMutIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hhdr [hblk [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx8 hptr
  iDestruct (himplV2) with [#hctx] as #himplC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_tail_call (abiC 4 0 implSpec)
  · dsimp only [implSpec, sharedToMutImplUniqueSpec, abiC, CallSig.c, wireBytesPromotableOddToMutHints]; omega
  dsimp only [abiC, implSpec, sharedToMutImplUniqueSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hhdr hblk hsret hheap]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
    · iFrame
  iIntros %_ret hpost
  iFrame

theorem promotable_even_to_mut_arc_unique_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hdealloc : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
      (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
        off len cap physAvail slotsAvail freeStackNeed) := by
  rw [hpl.sym_promotable_even_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  let spec := promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
    off len cap physAvail slotsAvail freeStackNeed
  let implSpec := sharedToMutImplUniqueSpec heap block sretPtr sharedPtr bufPtr ptr
    off len cap physAvail slotsAvail freeStackNeed
  have himplV2 : ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtomId) (abiC 4 0 implSpec) :=
    fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (shared_to_mut_impl_unique_atom_ok heap block
        sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
        hpl hctx hdealloc)
  refine liftFn_abi_liveVen _
    (wireBytesPromotableEvenToMutMachCFG.markDeadBlocks promotableToMutDead)
    wireBytesPromotableEvenToMutHints
    (wireBytesPromotableEvenToMutIR.markDeadBlocks promotableToMutDead)
    spec (abiSret 3 spec) (16 + freeStackNeed) hcode (evenToMut_liveVen hpl)
    (VDec.Lift.checkFnDecompiled_markDeadBlocks promotableToMutDead wireBytesPromotableEvenToMut_decompiled)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    (hstack := by dsimp only [spec, promotableToMutArcUniqueSpec, wireBytesPromotableEvenToMutHints, abiSret, CallSig.sret]; omega)
  intro ab args _ hmatch
  obtain ⟨s0, a0, a1, a2, rfl⟩ := argsMatch_sret3 hmatch
  dsimp only [spec, promotableToMutArcUniqueSpec, abiSret, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    wireBytesPromotableEvenToMutIR, VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit]
  iIntros [#hctx [[hpre [hhdr [hblk [hsret hheap]]]] _]]
  iDestruct hpre as %hpre
  rcases hpre with ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
  subst hx0 hx1 hx2 hx8 hptr
  iDestruct (himplV2) with [#hctx] as #himplC
  wp_steps
  wp_branch hbr_b0
  · exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at hbit0; simp [hbit0] at hbr_b0
  wp_steps
  wp_tail_call (abiC 4 0 implSpec)
  · dsimp only [implSpec, sharedToMutImplUniqueSpec, abiC, CallSig.c, wireBytesPromotableEvenToMutHints]; omega
  dsimp only [abiC, implSpec, sharedToMutImplUniqueSpec, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hhdr hblk hsret hheap]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, hsh_nz, hshal, hshbnd, rfl, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩
    · iFrame
  iIntros %_ret hpost
  iFrame

end LibsignalBinary.Proofs.Wire.BytesPromotableCow
