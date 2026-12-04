/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Wire.BytesStaticPromotable
import ProofLib

/-!
# `bytes` Promotable `clone`, `to_vec`, and `to_mut` Proofs (`Wire.BytesPromotableCow`)

Proves the 12 promotable clone / conversion contracts of `WireBytesContracts` (`LibsignalBinary`):
- `promotable_{odd,even}_clone` (`KIND_ARC` increment and `KIND_VEC` `shallow_clone_vec` CAS promotion),
- `promotable_{odd,even}_to_vec` (`KIND_VEC` inline `memmove` and unique `KIND_ARC` `shared_to_vec_impl`),
- `promotable_{odd,even}_to_mut` (`KIND_VEC` inline conversion and unique `KIND_ARC` `shared_to_mut_impl`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesPromotableCow

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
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
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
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
  reaches_pull_pure_4 getLsbD_63_false_of_lt
  ptsToU64_pair_eq ptsToU64_pair_at16_eq
  bytesSharedHeader_to_uninit24 reaches_bupd_perm
  add_sub_cancel_off bv_add_ofNat_eq bv_add_no_carry_of_lt64 shared_plus16_mod8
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
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
    List.take_of_length_le (by simp)
  rw [h]; exact Carbon.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

theorem readSlice_pair64_w8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
    List.take_of_length_le (by simp)
  rw [h, Carbon.word64OfBytesLE_append_leBytes64_eight]; exact Carbon.word64OfBytesLE_leBytes64 b

theorem writeSlice_zero_readSlice_eq (bufBs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bufBs.length) :
    Carbon.Pure.writeSlice bufBs 0 (Carbon.Pure.readSlice bufBs off len) =
      (bufBs.drop off).take len ++ bufBs.drop len := by
  unfold Carbon.Pure.writeSlice Carbon.Pure.readSlice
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
  have hven_ldadd := hpl.ven_odd_clone_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableCloneArcSpec, BytesValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩ => ?_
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
  have hven_ldadd := hpl.ven_even_clone_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableCloneArcSpec, BytesValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hshal, hshbnd, href63, hsret32⟩ => ?_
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
  have hven_shim := hpl.ven_shallow_shim
  have hven_alloc := hpl.ven_shallow_alloc
  have hven_cas := hpl.ven_shallow_cas
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [shallowCloneVecSpec, BytesSharedHeaderOwn, BytesValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hdal, hdbnd, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩ => ?_
  subst hptr
  subst hx0 hx1 hx2 hx3
  sym_stack_alloc 80
  sym_steps
  rw [hx4, hx5]
  sym_call hshim
  sym_steps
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
    exact ⟨by omega, by decide, by omega, by omega, hphys, hslots⟩
  sym_call halloc
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat = 24 from rfl]
  sym_open_inv as ⟨hsh_nz, hsh_al, hsh_va, hsh_64⟩
  let sharedPtr := rb_ret.x0
  sym_branch hbr_null
  · exfalso; simp only [beq_iff_eq] at hbr_null; exact hsh_nz hbr_null
  · sym_steps
    rw [add_sub_cancel_off rb.x3 off]
    have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
    sym_branch hbr_ovf
    · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
    · rw [bv_add_ofNat_eq off len]
      sym_steps
      sym_call hcas
      sym_open_inv as ⟨hx0_cas, _hcas⟩
      rw [hx0_cas]
      sym_steps
      rw [ptsToU64_pair_eq sharedPtr, ptsToU64_pair_eq rb.x0, ptsToU64_pair_at16_eq rb.x0]
      sym_stack_free
      sym_ret
      sym_pack_post [sharedPtr] <;> (dsimp only [sharedPtr]; omega)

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
  have hven_shallow := hpl.ven_odd_clone_shallow
  have hshallow := shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal dataVal ptr off len physAvail slotsAvail allocStackNeed
    hpl hctx hshim halloc hcas
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableCloneInlineSpec, Bool.false_eq_true, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call hshallow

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
  have hven_shallow := hpl.ven_even_clone_shallow
  have hshallow := shallow_clone_vec_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr dataPtr dataVal (dataVal &&& 0xfffffffffffffffe#64) ptr
    off len physAvail slotsAvail allocStackNeed hpl hctx hshim halloc hcas
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableCloneInlineSpec, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hdal, hdbnd, hbit0, hptr, horig_bnd, hcap64, hsret32, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call hshallow

/-! ## 3. `promotable_{odd,even}_to_vec` (`KIND_VEC` & Unique `KIND_ARC`) -/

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
  have hven_mv := hpl.ven_odd_to_vec_memmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableToVecInlineSpec, VecU8HeaderOwn, Bool.false_eq_true, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩ => ?_
  subst hptr
  subst hx0 hx8
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off rb.x0 off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  sym_branch hbr_ovf
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf
    omega
  · rw [bv_add_ofNat_eq off len]
    sym_steps
    have hpure_mv :
        rb.x0 = rb.x0 + BitVec.ofNat 64 0 ∧
        rb.x0 + BitVec.ofNat 64 off = rb.x0 + BitVec.ofNat 64 off ∧
        0 + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
        off + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
        (BitVec.ofNat 64 len).toNat < 2 ^ 63 ∧
        rb.x0.toNat + bufBs.length ≤ 2 ^ 64 := by
      rw [hlen_toNat]
      exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
    sym_call hmemmove
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
    sym_steps
    rw [ptsToU64_pair_eq rb.x8]
    sym_stack_free
    sym_ret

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
  have hven_mv := hpl.ven_even_to_vec_memmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableToVecInlineSpec, VecU8HeaderOwn, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hbuflen, hcap63, horig_bnd, hsret24⟩ => ?_
  subst hptr
  subst hx0 hx8
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off (rb.x0 &&& 0xfffffffffffffffe#64) off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  sym_branch hbr_ovf
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf
    omega
  · rw [bv_add_ofNat_eq off len]
    sym_steps
    have hpure_mv :
        (rb.x0 &&& 0xfffffffffffffffe#64) =
          (rb.x0 &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 0 ∧
        (rb.x0 &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 off =
          (rb.x0 &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 off ∧
        0 + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
        off + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
        (BitVec.ofNat 64 len).toNat < 2 ^ 63 ∧
        (rb.x0 &&& 0xfffffffffffffffe#64).toNat + bufBs.length ≤ 2 ^ 64 := by
      rw [hlen_toNat]
      exact ⟨by simp, rfl, by omega, by omega, by omega, horig_bnd⟩
    sym_call hmemmove
    rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len (by omega)]
    sym_steps
    rw [ptsToU64_pair_eq rb.x8]
    sym_stack_free
    sym_ret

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
  have hven_cas := hpl.ven_shared_to_vec_cas
  have hven_d1 := hpl.ven_shared_to_vec_dealloc1
  have hven_mv := hpl.ven_shared_to_vec_memmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToVecImplUniqueSpec, BytesSharedHeaderOwn, VecU8HeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩ => ?_
  subst hptr
  subst hx0 hx1
  have hal16 := shared_plus16_mod8 hshal hshbnd
  have hlen_toNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 80
  sym_steps
  rw [hx2, hx3]
  sym_call hcas
  sym_open_inv as ⟨hx0_cas, _hcas⟩
  rw [hx0_cas]
  have hpair_in :
      (ptsToU64 rb.x1 .full bufPtr ∗
        (ptsToU64 (rb.x1 + 8#64) .full (BitVec.ofNat 64 bufBs.length) ∗
          ptsToU64 (rb.x1 + 16#64) .full 0#64)) =
      (ptsTo rb.x1 .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bufBs.length)) ∗
        ptsToU64 (rb.x1 + 16#64) .full 0#64) := by
    rw [ptsToU64_pair_eq]; exact (Carbon.sepConj_assoc _ _ _).symm
  sep_rw [Entails.of_eq hpair_in]
  sym_steps
  rw [ptsToU64_pair_eq rb.x1]
  have hhdr := bytesSharedHeader_to_uninit24 rb.x1 bufPtr (BitVec.ofNat 64 bufBs.length) 0#64
  unfold BytesSharedHeaderOwn at hhdr
  refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hhdr ?_
  sym_call hdealloc
  sym_steps
  have hpure_mv :
      bufPtr = bufPtr + BitVec.ofNat 64 0 ∧
      bufPtr + BitVec.ofNat 64 off = bufPtr + BitVec.ofNat 64 off ∧
      0 + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      off + (BitVec.ofNat 64 len).toNat ≤ bufBs.length ∧
      (BitVec.ofNat 64 len).toNat < 2 ^ 63 ∧
      bufPtr.toNat + bufBs.length ≤ 2 ^ 64 := by
    rw [hlen_toNat]
    exact ⟨by simp, rfl, by omega, hle, by omega, hbuf_bnd⟩
  sym_call hmemmove
  rw [hlen_toNat, writeSlice_zero_readSlice_eq bufBs off len hle]
  sym_steps
  rw [ptsToU64_pair_eq rb.x0]
  sym_stack_free
  sym_ret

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
  have hven_sh := hpl.ven_odd_to_vec_shared
  have himpl := shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    hpl hctx hcas hdealloc hmemmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableToVecArcUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call himpl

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
  have hven_sh := hpl.ven_even_to_vec_shared
  have himpl := shared_to_vec_impl_unique_atom_ok heap block lseAddr dqLse lseFlag
    sretPtr sharedPtr bufPtr ptr bufBs off len physAvail slotsAvail freeStackNeed
    hpl hctx hcas hdealloc hmemmove
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableToVecArcUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hle, hcap63, hbuf_bnd, hsret24⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call himpl

/-! ## 4. `promotable_{odd,even}_to_mut` (`KIND_VEC` & Unique `KIND_ARC`) -/

theorem promotable_odd_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
      (promotableToMutInlineSpec false dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_odd_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableToMutInlineSpec, BytesMutValOwn, Bool.false_eq_true, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩ => ?_
  subst hptr
  subst hx0 hx8
  sym_stack_alloc 64
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off rb.x0 off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · rw [bv_add_ofNat_eq off len]
    by_cases hoff0 : off = 0
    · subst hoff0
      simp only [Nat.zero_add] at *
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      sym_steps
      rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8, ← inline_data_zero_eq _]
      sym_stack_free; sym_ret
    · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := rb.x0)
        (Nat.pos_of_ne_zero hoff0) (by omega)
      have hlsr59 := lsr59_zero_of_lt hoff59
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp only [beq_iff_eq] at hbr_eq; exact hne_ptr hbr_eq
      · sym_steps
        sym_branch hbr_lsr
        · exfalso
          change (BitVec.ofNat 64 off >>> 59 != 0#64) = true at hbr_lsr
          rw [hlsr59] at hbr_lsr; exact absurd hbr_lsr (by decide)
        · sym_steps
          rw [csel_sub_of_le (a := off + len) (b := off) (by omega) hcap64,
              Nat.add_sub_cancel_left, ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8,
              ← inline_data_off_eq (BitVec.ofNat 64 off) (BitVec.ofNat 64 (off + len))]
          sym_stack_free; sym_ret

theorem promotable_even_to_mut_inline_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataVal ptr sretPtr : BitVec 64) (off len : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
      (promotableToMutInlineSpec true dataVal ptr sretPtr off len) := by
  rw [hpl.sym_promotable_even_to_mut]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  simp only [promotableToMutInlineSpec, BytesMutValOwn, ↓reduceIte]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hbit0, hptr, hoff59, horig_bnd, hcap64, hsret32⟩ => ?_
  subst hptr; subst hx0 hx8
  sym_stack_alloc 64
  sym_steps
  rw [hx1, hx2, add_sub_cancel_off (rb.x0 &&& 0xfffffffffffffffe#64) off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) hcap64
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · rw [bv_add_ofNat_eq off len]
    by_cases hoff0 : off = 0
    · subst hoff0
      simp only [Nat.zero_add] at *
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      sym_steps
      rw [ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8, ← inline_data_zero_eq _]
      sym_stack_free; sym_ret
    · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := rb.x0 &&& 0xfffffffffffffffe#64)
        (Nat.pos_of_ne_zero hoff0) (by omega)
      have hlsr59 := lsr59_zero_of_lt hoff59
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp only [beq_iff_eq] at hbr_eq; exact hne_ptr hbr_eq
      · sym_steps
        sym_branch hbr_lsr
        · exfalso
          change (BitVec.ofNat 64 off >>> 59 != 0#64) = true at hbr_lsr
          rw [hlsr59] at hbr_lsr; exact absurd hbr_lsr (by decide)
        · sym_steps
          rw [csel_sub_of_le (a := off + len) (b := off) (by omega) hcap64,
              Nat.add_sub_cancel_left, ptsToU64_pair_eq rb.x8, ptsToU64_pair_at16_eq rb.x8,
              ← inline_data_off_eq (BitVec.ofNat 64 off) (BitVec.ofNat 64 (off + len))]
          sym_stack_free; sym_ret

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
  have hven_d1 := hpl.ven_shared_to_mut_dealloc1
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sharedToMutImplUniqueSpec, BytesSharedHeaderOwn, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hsh_nz, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩ => ?_
  subst hptr
  subst hx0 hx1
  have hal16 := shared_plus16_mod8 hshal hshbnd
  sym_stack_alloc 80
  have hpair_in :
      (ptsToU64 rb.x1 .full bufPtr ∗
        (ptsToU64 (rb.x1 + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (rb.x1 + 16#64) .full 1#64)) =
      (ptsTo rb.x1 .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsToU64 (rb.x1 + 16#64) .full 1#64) := by
    rw [ptsToU64_pair_eq]; exact (Carbon.sepConj_assoc _ _ _).symm
  sep_rw [Entails.of_eq hpair_in]
  sym_steps
  rw [hx2, hx3, ptsToU64_pair_eq rb.x1]
  have hhdr := bytesSharedHeader_to_uninit24 rb.x1 bufPtr (BitVec.ofNat 64 cap) 1#64
  unfold BytesSharedHeaderOwn at hhdr
  refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hhdr ?_
  sym_call hdealloc
  sym_steps
  rw [add_sub_cancel_off bufPtr off]
  have hnc := bv_add_no_carry_of_lt64 (a := off) (b := len) (by omega)
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · rw [bv_add_ofNat_eq off len]
    by_cases hoff0 : off = 0
    · subst hoff0
      simp only [Nat.zero_add, Nat.sub_zero] at *
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      sym_steps
      rw [ptsToU64_pair_eq rb.x0, ptsToU64_pair_at16_eq rb.x0, ← inline_data_zero_eq _]
      sym_stack_free; sym_ret
    · have hne_ptr := add_ofNat_ne_self_of_pos_lt (base := bufPtr)
        (Nat.pos_of_ne_zero hoff0) (by omega)
      have hlsr59 := lsr59_zero_of_lt hoff59
      have hnot_lt_cap := bv_not_lt_of_le (a := cap) (b := off) (by omega) hcap64
      sym_steps
      sym_branch hbr_eq
      · exfalso; simp only [beq_iff_eq] at hbr_eq; exact hne_ptr hbr_eq
      · sym_steps
        sym_branch hbr_lsr
        · exfalso
          change (BitVec.ofNat 64 off >>> 59 != 0#64) = true at hbr_lsr
          rw [hlsr59] at hbr_lsr; exact absurd hbr_lsr (by decide)
        · sym_steps
          sym_branch hbr_cap_lo
          · exfalso; simp only [decide_eq_true_eq] at hbr_cap_lo; exact hnot_lt_cap hbr_cap_lo
          · sym_steps
            rw [csel_sub_of_le (a := off + len) (b := off) (by omega) (by omega),
                Nat.add_sub_cancel_left, bv_sub_ofNat_eq (a := cap) (b := off) (by omega) hcap64,
                ptsToU64_pair_eq rb.x0, ptsToU64_pair_at16_eq rb.x0,
                ← inline_data_off_eq (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)]
            sym_stack_free; sym_ret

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
  have hven_sh := hpl.ven_odd_to_mut_shared
  have himpl := shared_to_mut_impl_unique_atom_ok heap block
    sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
    hpl hctx hdealloc
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableToMutArcUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 64
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call himpl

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
  have hven_sh := hpl.ven_even_to_mut_shared
  have himpl := shared_to_mut_impl_unique_atom_ok heap block
    sretPtr sharedPtr bufPtr ptr off len cap physAvail slotsAvail freeStackNeed
    hpl hctx hdealloc
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [promotableToMutArcUniqueSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx8, hsh_nz, hbit0, hshal, hshbnd, hptr, hoff59, hle, hbuf_bnd, hcap64, hsret32⟩ => ?_
  subst hx0 hx1 hx8
  sym_stack_alloc 64
  sym_steps
  rw [hx2]
  sym_stack_free
  sym_call himpl

end LibsignalBinary.Proofs.Wire.BytesPromotableCow
