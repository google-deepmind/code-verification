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
import LibsignalBinary.Proofs.Wire.BytesSharedMut
import ProofLib

/-!
# `BytesMut::reserve_inner` & `RawVecInner` Growth Proofs (`Wire.BytesReserve`)

Proves the final 4 `BytesMut::reserve_inner` contracts of `WireBytesContracts` (`LibsignalBinary`):
- `RawVecInner::finish_grow` (`bytes` 1-byte specialization, realloc growth path),
- `RawVecInner::do_reserve_and_handle` (`bytes` 1-byte specialization, realloc growth path),
- `BytesMut::reserve_inner` inline `KIND_VEC` prefix reclamation (`memcpy`),
- `BytesMut::reserve_inner` inline `KIND_VEC` reallocation growth (`off = 0`),
- `BytesMut::reserve_inner` unique `KIND_ARC` fast reclamation (`refCnt = 1`),
- `BytesMut::reserve_inner` shared `KIND_ARC` copy-on-write (`refCnt ≠ 1`, `origRepr = 0`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesReserve

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded
  ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open VerifiedLibraries.RustStd.Pure (
  MIN_NON_ZERO_CAP_U8 rawVecGrowCap
  rawVecGrowCap_ge_req rawVecGrowCap_ge_double rawVecGrowCap_pos rawVecGrowCap_gt_old
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec)
open LibsignalBinary.Generated.Wire (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
  rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  bytesMutReserveInnerSym ldadd8RelSym
  WireBytesPlacement WireBytesLoadedCtx
  BytesSharedHeaderOwn BytesMutValOwn BytesMutSharedHeaderOwn
  bytesMutReserveInnerInlineReclaimSpec
  bytesMutReserveInnerInlineGrowSpec
  bytesMutReserveInnerArcUniqueReclaimSpec
  bytesMutReserveInnerArcSharedCowSpec
)
open LibsignalBinary.Proofs.Wire.BytesStaticPromotable (
  reaches_pull_pure_4 max_malloc_req_lt_pow63 getLsbD_63_false_of_lt
  ptsToU64_pair_eq ptsToU64_pair_at16_eq
  bytesSharedHeader_to_uninit24 reaches_bupd_perm
  add_sub_cancel_off bv_add_ofNat_eq bv_add_no_carry_of_lt64 add_neg_one_eq_sub_one
)
open LibsignalBinary.Proofs.Wire.BytesPromotableCow (
  readSlice_pair64_w0 readSlice_pair64_w8 bv_sub_ofNat_eq
)
open LibsignalBinary.Proofs.Wire.BytesSharedMut (shared_plus32_mod8)

/-! ## 1. Pure Arithmetic & Stack Slot Helpers -/

private theorem bv_lt_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) ↔ a < b := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem shl1_ofNat_eq (c : Nat) :
    (BitVec.ofNat 64 c) <<< 1 = BitVec.ofNat 64 (2 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem mov_w_bit0_true {v : BitVec 64} (hv : (BitVec.truncate 32 v).getLsbD 0 = true) :
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 v))).getLsbD 0 = true := by
  simpa using hv

private theorem ubfm_if_eq {α : Type} (t e : α) :
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then t else e) = t := rfl

private theorem ubfm_and_if_eq {α : Type} (t e : α) :
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true then t else e) =
      t := rfl

private theorem bv_max_csel_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 b < BitVec.ofNat 64 a) = true
      then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (Nat.max a b) := by
  have hiff : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) ↔ b < a := by
    rw [BitVec.lt_def, bv_lt_ofNat_iff hb ha]
  by_cases h : b < a
  · rw [decide_eq_true (hiff.mpr h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)
  · rw [decide_eq_false (mt hiff.mp h)]; exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem rawVecGrowCap_csel_eq {oldCap reqCap : Nat}
    (hmax : rawVecGrowCap oldCap reqCap ≤ MAX_MALLOC_REQ) :
    let m1 := if decide ((BitVec.ofNat 64 oldCap <<< 1) < BitVec.ofNat 64 reqCap) = true
      then BitVec.ofNat 64 reqCap else (BitVec.ofNat 64 oldCap) <<< 1
    (if decide (8#64 < m1) = true then m1 else 8#64) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap reqCap) := by
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req oldCap reqCap
  have hdbl_le := rawVecGrowCap_ge_double oldCap reqCap
  have hmax1 : Nat.max reqCap (2 * oldCap) ≤ MAX_MALLOC_REQ :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmin8 : MIN_NON_ZERO_CAP_U8 = 8 := rfl
  dsimp only
  rw [shl1_ofNat_eq oldCap, bv_max_csel_eq (by omega) (by omega)]
  change (if decide (BitVec.ofNat 64 8 < BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap))) = true
    then BitVec.ofNat 64 (Nat.max reqCap (2 * oldCap)) else BitVec.ofNat 64 8) = _
  rw [bv_max_csel_eq (by omega) (by omega)]
  unfold rawVecGrowCap
  rw [hmin8]

private theorem sp_sub_plus8_bnd {sp : BitVec 64} {frameSz : Nat}
    (hframe : frameSz = 64 ∨ frameSz = 96) (hsp : frameSz ≤ sp.toNat) :
    ((sp - BitVec.ofNat 64 frameSz) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hf_toNat : (BitVec.ofNat 64 frameSz).toNat = frameSz := by
    rcases hframe with rfl | rfl <;> rfl
  have hsub : (sp - BitVec.ofNat 64 frameSz).toNat = sp.toNat - frameSz := by
    rw [BitVec.toNat_sub_of_le]
    · rw [hf_toNat]
    · rw [BitVec.le_def, hf_toNat]; exact hsp
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [BitVec.toNat_add, hsub, h8, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stack_slots24_to_uninit32 (frameBase w0 w1 w2 : BitVec 64) :
    (ptsToUninit frameBase 8 ∗
      ptsToU64 (frameBase + 8#64) .full w0 ∗
      ptsToU64 ((frameBase + 8#64) + 8#64) .full w1 ∗
      ptsToU64 ((frameBase + 8#64) + 16#64) .full w2) ⊢
      |==> ptsToUninit frameBase 32 := by
  have h24 := bytesSharedHeader_to_uninit24 (frameBase + 8#64) w0 w1 w2
  unfold BytesSharedHeaderOwn at h24
  refine Entails.trans (Carbon.sepConj_mono Entails.rfl h24) ?_
  refine Entails.trans (Carbon.bupd_frame_l _ _) (Carbon.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := frameBase) (m := 8) (n := 24) (by omega)]
  exact Entails.rfl

/-! ## 2. `finish_grow` & `do_reserve_and_handle` (`bytes` Realloc Specialization) -/

private def bytesFinishGrowReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧
      rb.x2 = origPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧
      1 ≤ oldCap ∧ bs.length ≤ oldCap ∧ oldCap ≤ newCap ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo origPtr .full bs ∗
    ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block origPtr oldCap ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost newCap)

private theorem finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs oldCap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id)
      ctx
      (bytesFinishGrowReallocSpec heap block outPtr origPtr bs
        oldCap newCap physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_realloc := hpl.ven_finish_grow_realloc
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesFinishGrowReallocSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hx3, hout24, horig_nz, hold1, hlen_le, hold_le, hnewMax, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hm_lt := max_malloc_req_lt_pow63
  have hnew_b63 := getLsbD_63_false_of_lt (n := newCap) (by omega)
  have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 32
  sym_steps 4
  rw [hx1, hx3]
  sym_steps
  sym_branch hbr_old0
  · exfalso
    simp only [beq_iff_eq] at hbr_old0
    have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hbr_old0]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz
    omega
  · sym_steps
    have hpure_realloc :
        rb.x2 = rb.x2 ∧ rb.x2 ≠ 0#64 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
        bs.length ≤ oldCap ∧ oldCap ≤ (BitVec.ofNat 64 newCap).toNat ∧
        1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ MAX_MALLOC_REQ ∧
        reallocPhysCost (BitVec.ofNat 64 newCap).toNat ≤ physAvail ∧
        reallocSlotsCost (BitVec.ofNat 64 newCap).toNat ≤ slotsAvail := by
      rw [hnew_toNat]
      exact ⟨rfl, horig_nz, by decide, by change 1 ≤ newCap; omega, hlen_le, hold_le,
        by omega, hnewMax, hphys, hslots⟩
    sym_call hrealloc
    rw [hnew_toNat]
    sym_open_inv as ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
    let newPtr := rb_ret.x0
    sym_branch hbr_nz
    · sym_steps
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 from rfl]
      sym_stack_free; sym_ret
      sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
    · exfalso; exact hnew_nz (by simpa using hbr_nz)

private def bytesDoReserveReallocSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let len := bs.length
    let newCap := rawVecGrowCap cap (len + additional)
    ⌜rb.x0 = rvPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2 = BitVec.ofNat 64 additional ∧
      rvPtr.toNat + 16 ≤ 2 ^ 64 ∧ origPtr ≠ 0#64 ∧
      1 ≤ cap ∧ len ≤ cap ∧ newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 rvPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (rvPtr + 8#64) .full origPtr ∗
    ptsTo origPtr .full bs ∗
    ptsToUninit (origPtr + BitVec.ofNat 64 len) (cap - len) ∗
    block origPtr cap ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let len := bs.length
    let newCap := rawVecGrowCap cap (len + additional)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 rvPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (rvPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 len) (newCap - len) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund cap)
        (slotsAvail - reallocSlotsCost newCap)

private theorem do_reserve_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rvPtr origPtr : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block origPtr bs cap physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.id)
      ctx
      (bytesDoReserveReallocSpec heap block rvPtr origPtr bs
        cap additional physAvail slotsAvail reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_fg := hpl.ven_do_reserve_fg
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesDoReserveReallocSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hrv16, horig_nz, hcap1, hlen_le, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
  have hgt_old := rawVecGrowCap_gt_old cap (bs.length + additional)
  have hnc := bv_add_no_carry_of_lt64 (a := additional) (b := bs.length) (by omega)
  have hpair_rv :
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 (rb.x0 + 8#64) .full origPtr ∗
          (ptsTo origPtr .full bs ∗
            (ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              (block origPtr cap ∗ heap physAvail slotsAvail))))) =
      (ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 origPtr) ∗
        (ptsTo origPtr .full bs ∗
          (ptsToUninit (origPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            (block origPtr cap ∗ heap physAvail slotsAvail)))) := by
    rw [ptsToU64_pair_eq]
    exact (Carbon.sepConj_assoc _ _ _).symm
  sym_stack_alloc 64
  have hout24 : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    sp_sub_plus8_bnd (Or.inl rfl) hsp_bound
  have hfg := finish_grow_realloc_atom_ok heap block ((rb.sp - 64#64) + 8#64) origPtr bs
    cap (rawVecGrowCap cap (bs.length + additional)) physAvail slotsAvail reallocStackNeed
    hpl hctx hrealloc
  sep_rw [Entails.of_eq hpair_rv]
  sym_steps 4
  rw [hx1, hx2]
  sym_steps 1
  sym_branch hbr_ovf
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf
    omega
  · have hadd_comm : additional + bs.length = bs.length + additional := Nat.add_comm _ _
    rw [bv_add_ofNat_eq additional bs.length, hadd_comm]
    sym_steps
    try rw [readSlice_pair64_w0, readSlice_pair64_w8]
    rw [ubfm_and_if_eq]
    have h8_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
    rw [h8_zext, rawVecGrowCap_csel_eq hnewMax]
    have hsp_split :
        ptsToUninit (rb.sp - 64#64) 32 =
          (ptsToUninit (rb.sp - 64#64) 8 ∗ ptsToUninit ((rb.sp - 64#64) + 8#64) 24) :=
      ptsToUninit_add (addr := rb.sp - 64#64) (m := 8) (n := 24) (by omega)
    rw [hsp_split]
    sym_call hfg
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_64⟩
    have hsp16 : (rb.sp - 64#64 + 8#64) + 8#64 = rb.sp - 64#64 + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    sym_steps
    rw [← hsp16]
    have hslots_free := stack_slots24_to_uninit32 (rb.sp - 64#64)
      0#64 newPtr (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional)))
    refine reaches_bupd_perm (by sep_frame; exact Entails.rfl) hslots_free ?_
    rw [ptsToU64_pair_eq rb.x0]
    sym_stack_free
    sym_ret
    sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))

/-! ## 3. `BytesMut::reserve_inner` (All 4 Operational Paths) -/

theorem reserve_inner_inline_reclaim_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr origPtr ptr data : BitVec 64) (bs : List (BitVec 8))
    (off cap additional : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full bs)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineReclaimSpec selfPtr origPtr ptr data bs off cap additional) := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_cpy := hpl.ven_reserve_inner_memcpy_inline
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesMutReserveInnerInlineReclaimSpec, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hself32, hbit0, hshr5, hptr, hlen_off, hlen_cap, hadd_le, horig_bnd, hcap_off64⟩ => ?_
  subst hptr
  subst hx0
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub_cl := bv_sub_ofNat_eq (a := cap) (b := bs.length) hlen_cap (by omega)
  have hnoborrow_cl : ¬ ((BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 bs.length).toNat) := by
    rw [bv_lt_ofNat_iff (by omega) (by omega)]; omega
  have hnc_room := bv_add_no_carry_of_lt64 (a := cap - bs.length) (b := off) (by omega)
  have hnolo_off : ¬ ((BitVec.ofNat 64 off).toNat < (BitVec.ofNat 64 bs.length).toNat) := by
    rw [bv_lt_ofNat_iff (by omega) (by omega)]; omega
  have hnolo_add :
      ¬ ((BitVec.ofNat 64 ((cap - bs.length) + off)).toNat < (BitVec.ofNat 64 additional).toNat) := by
    rw [bv_lt_ofNat_iff (by omega) (by omega)]; omega
  have hnc_cap := bv_add_no_carry_of_lt64 (a := cap) (b := off) hcap_off64
  sym_stack_alloc 96
  sym_steps
  rw [hx1]
  sym_branch hbr_lo1
  · exfalso
    simp only [decide_eq_true_eq] at hbr_lo1
    exact hnoborrow_cl hbr_lo1
  · rw [hsub_cl]
    sym_steps 1
    rw [ubfm_if_eq, hshr5]
    sym_steps 1
    sym_branch hbr_hs1
    · exfalso
      simp only [decide_eq_true_eq] at hbr_hs1
      omega
    · rw [bv_add_ofNat_eq (cap - bs.length) off]
      sym_steps 1
      sym_branch hbr_lo2
      · exfalso
        simp only [decide_eq_true_eq] at hbr_lo2
        exact hnolo_off hbr_lo2
      · sym_steps 1
        sym_branch hbr_lo3
        · exfalso
          simp only [decide_eq_true_eq] at hbr_lo3
          exact hnolo_add hbr_lo3
        · sym_steps
          have hpure_cpy :
              bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
              origPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
              (origPtr + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
            rw [hlen_toNat]
            refine ⟨rfl, by omega, ?_⟩
            by_cases h0 : bs.length = 0
            · have := (origPtr + BitVec.ofNat 64 off).isLt; omega
            · have hoff_lt : off < 2 ^ 64 := by omega
              have hsum_lt : origPtr.toNat + off < 2 ^ 64 := by omega
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
                  Nat.mod_eq_of_lt hsum_lt]
              omega
          conv =>
            arg 3
            rw [← hlen_toNat]
          sym_call hmemcpy
          rw [hlen_toNat]
          sym_steps
          sym_branch hbr_cc
          · rw [bv_add_ofNat_eq cap off]
            sym_steps
            sym_stack_free
            sym_ret
          · exfalso
            simp only [decide_eq_false_iff_not] at hbr_cc
            exact hbr_cc hnc_cap

theorem reserve_inner_inline_grow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr origPtr data : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block origPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs
        cap additional physAvail slotsAvail reallocStackNeed) := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_dr := hpl.ven_reserve_inner_do_reserve_inline
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesMutReserveInnerInlineGrowSpec, BytesMutValOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshr5, horig_nz, hcap1, hlen_cap, hneed,
      hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hm_lt := max_malloc_req_lt_pow63
  have hreq_le := rawVecGrowCap_ge_req cap (bs.length + additional)
  have hdbl_le := rawVecGrowCap_ge_double cap (bs.length + additional)
  have hsub_cl := bv_sub_ofNat_eq (a := cap) (b := bs.length) hlen_cap (by omega)
  have hnoborrow_cl : ¬ ((BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 bs.length).toNat) := by
    rw [bv_lt_ofNat_iff (by omega) (by omega)]; omega
  have hlo_add : (BitVec.ofNat 64 (cap - bs.length)).toNat < (BitVec.ofNat 64 additional).toNat := by
    rw [bv_lt_ofNat_iff (by omega) (by omega)]; omega
  have hw8_b0 := mov_w_bit0_true halloc_flag
  sym_stack_alloc 96
  have hrv_bnd : ((rb.sp - 96#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by
    have := sp_sub_plus8_bnd (Or.inr rfl) hsp_bound; omega
  have hdr := do_reserve_realloc_atom_ok heap block ((rb.sp - 96#64) + 8#64) origPtr bs
    cap additional physAvail slotsAvail reallocStackNeed hpl hctx (hrealloc cap)
  have hsp_split : ptsToUninit (rb.sp - 96#64) 32 =
      (ptsToUninit (rb.sp - 96#64) 8 ∗
        (ptsToUninit ((rb.sp - 96#64) + 8#64) 16 ∗ ptsToUninit ((rb.sp - 96#64) + 24#64) 8)) := by
    rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 24) (by omega),
      ptsToUninit_add (addr := (rb.sp - 96#64) + 8#64) (m := 16) (n := 8) (by omega),
      show ((rb.sp - 96#64) + 8#64) + 16#64 = (rb.sp - 96#64) + 24#64 by rw [BitVec.add_assoc]; rfl]
  have e16 : ((rb.sp - 96#64) + 8#64) + 8#64 = (rb.sp - 96#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  sym_steps; rw [hx1]
  sym_branch hbr_lo1
  · exfalso; exact hnoborrow_cl (by simpa using hbr_lo1)
  · rw [hsub_cl]; sym_steps 1; rw [ubfm_if_eq, hshr5]; sym_steps 1
    sym_branch hbr_hs0
    · exfalso; simp only [decide_eq_true_eq] at hbr_hs0
      have := (BitVec.ofNat 64 (cap - bs.length)).isLt
      change 2 ^ 64 ≤ (BitVec.ofNat 64 (cap - bs.length)).toNat + 0 at hbr_hs0; omega
    · try simp only [BitVec.add_zero]
      sym_steps 1
      sym_branch hbr_lo2
      clear hbr_lo2
      generalize Carbon.subPState 0#64 (BitVec.ofNat 64 bs.length) = fl
      revert fl; refine ?htail
      rotate_left
      sym_steps 1
      sym_branch hbr_lo3
      · clear hbr_lo2 hbr_lo3
        generalize Carbon.subPState (BitVec.ofNat 64 (cap - bs.length)) (BitVec.ofNat 64 additional) = fl
        revert fl; exact ?htail
      · exfalso; simp only [BitVec.lt_def, decide_eq_false_iff_not] at hbr_lo3; exact hbr_lo3 hlo_add
      case htail =>
        intro fl
        rw [hsp_split]; sym_steps
        sym_branch hbr_ovf1
        · exfalso; simp only [decide_eq_true_eq] at hbr_ovf1
          have := (BitVec.ofNat 64 bs.length).isLt
          change 2 ^ 64 ≤ 0 + (BitVec.ofNat 64 bs.length).toNat at hbr_ovf1; omega
        · sym_steps
          sym_branch hbr_ovf2
          · exfalso; simp only [decide_eq_true_eq] at hbr_ovf2
            have := (BitVec.ofNat 64 cap).isLt
            change 2 ^ 64 ≤ (BitVec.ofNat 64 cap).toNat + 0 at hbr_ovf2; omega
          · sym_steps
            sym_branch hbr_hi
            · sym_steps
              try simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_zero]
              rw [ptsToU64_pair_eq ((rb.sp - 96#64) + 8#64), e16]
              sym_call hdr
              sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_64⟩
              try rw [← e16]
              sep_rw [Entails.of_eq (show
                (ptsToU64 ((rb.sp - 96#64) + 8#64) .full (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional))) ∗
                  (ptsToU64 (((rb.sp - 96#64) + 8#64) + 8#64) .full newPtr ∗
                    ptsToU64 ((rb.sp - 96#64) + 24#64) .full (BitVec.ofNat 64 bs.length))) =
                (ptsTo ((rb.sp - 96#64) + 8#64) .full
                    (leBytes64 (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional))) ++ leBytes64 newPtr) ∗
                  ptsToU64 ((rb.sp - 96#64) + 24#64) .full (BitVec.ofNat 64 bs.length)) by
                rw [ptsToU64_pair_eq]; exact (Carbon.sepConj_assoc _ _ _).symm)]
              sym_steps
              sym_branch hbr_hs_ret
              · sym_steps
                try rw [readSlice_pair64_w0, readSlice_pair64_w8]
                try rw [BitVec.add_zero]
                try rw [BitVec.sub_zero]
                rw [ptsToU64_pair_eq ((rb.sp - 96#64) + 8#64),
                  ← show ((rb.sp - 96#64) + 8#64) + 16#64 = (rb.sp - 96#64) + 24#64 by rw [BitVec.add_assoc]; rfl]
                refine reaches_bupd_perm (by sep_frame; exact Entails.rfl)
                  (stack_slots24_to_uninit32 (rb.sp - 96#64)
                    (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional))) newPtr (BitVec.ofNat 64 bs.length)) ?_
                sym_stack_free
                rw [(Nat.sub_add_comm hphys).symm]
                sym_ret
                sym_pack_post [newPtr] <;> (try omega)
              · exfalso; simp only [BitVec.le_def, decide_eq_false_iff_not] at hbr_hs_ret
                change ¬ 0 ≤ (BitVec.ofNat 64 (rawVecGrowCap cap (bs.length + additional))).toNat at hbr_hs_ret; omega
            · exfalso; simp only [BitVec.lt_def, decide_eq_false_iff_not] at hbr_hi; exact hbr_hi hlo_add

theorem reserve_inner_arc_unique_reclaim_holds {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr sharedPtr vecPtr ptr vecLen origRepr : BitVec 64)
    (off len cap additional vecCap : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcUniqueReclaimSpec selfPtr sharedPtr vecPtr ptr vecLen origRepr
        off len cap additional vecCap) := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesMutReserveInnerArcUniqueReclaimSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hself32, hbit0, hshal, hshbnd, hptr, hfit, hvec_bnd, hcap64⟩ => ?_
  subst hptr
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hnc1 := bv_add_no_carry_of_lt64 (a := len) (b := additional) (by omega)
  have hnc2 := bv_add_no_carry_of_lt64 (a := off) (b := len + additional) (by omega)
  have hge_cap :
      (BitVec.ofNat 64 (off + (len + additional))).toNat ≤ (BitVec.ofNat 64 vecCap).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64]
    omega
  sym_stack_alloc 96
  sym_steps
  rw [hx1]
  sym_branch hbr_ovf1
  · exfalso
    simp only [decide_eq_true_eq] at hbr_ovf1
    omega
  · rw [bv_add_ofNat_eq len additional]
    sym_steps
    rw [add_sub_cancel_off vecPtr off]
    sym_branch hbr_ovf2
    · exfalso
      simp only [decide_eq_true_eq] at hbr_ovf2
      omega
    · rw [bv_add_ofNat_eq off (len + additional)]
      sym_steps
      sym_branch hbr_hs
      · sym_steps
        sym_stack_free
        sym_ret
      · exfalso
        simp only [BitVec.le_def, decide_eq_false_iff_not] at hbr_hs
        exact hbr_hs hge_cap

theorem reserve_inner_arc_shared_cow_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail allocStackNeed : Nat)
    (hpl : WireBytesPlacement pl) (hctx : ctx ⊢ WireBytesLoadedCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs))
    (hldadd : AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
      (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt)) :
    AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
      (bytesMutReserveInnerArcSharedCowSpec heap block lseAddr dqLse lseFlag
        selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt dqSrc bs
        cap additional physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_reserve_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl :=
    Entails.trans hctx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven_shim := hpl.ven_reserve_inner_shim
  have hven_alloc := hpl.ven_reserve_inner_alloc
  have hven_cpy := hpl.ven_reserve_inner_memcpy_cow
  have hven_ldadd := hpl.ven_reserve_inner_ldadd
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [bytesMutReserveInnerArcSharedCowSpec, BytesMutValOwn, BytesMutSharedHeaderOwn]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, halloc_flag, hself32, hbit0, hshal, hshbnd, hrc_ne,
      hlen1, hnewMax, hsrc, hcap64, hphys, hslots⟩ => ?_
  subst hx0
  have hal32 := shared_plus32_mod8 hshal hshbnd
  have hm_lt := max_malloc_req_lt_pow63
  have hnc1 := bv_add_no_carry_of_lt64 (a := bs.length) (b := additional) (by omega)
  have hnew_b63 := getLsbD_63_false_of_lt (n := bs.length + additional) (by omega)
  have hnew_toNat : (BitVec.ofNat 64 (bs.length + additional)).toNat = bs.length + additional := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_hi : ¬ ((BitVec.ofNat 64 (bs.length + additional)).toNat < (BitVec.ofNat 64 bs.length).toNat) := by
    rw [hnew_toNat, hlen_toNat]; omega
  have hw8_b0 := mov_w_bit0_true halloc_flag
  sym_stack_alloc 96
  have hsp_split : ptsToUninit (rb.sp - 96#64) 32 =
      (ptsToUninit (rb.sp - 96#64) 8 ∗
        (ptsToUninit ((rb.sp - 96#64) + 8#64) 16 ∗ ptsToUninit ((rb.sp - 96#64) + 24#64) 8)) := by
    rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 24) (by omega),
      ptsToUninit_add (addr := (rb.sp - 96#64) + 8#64) (m := 16) (n := 8) (by omega),
      show ((rb.sp - 96#64) + 8#64) + 16#64 = (rb.sp - 96#64) + 24#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; rw [hx1]
  sym_branch hbr_ovf1
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf1; omega
  · rw [bv_add_ofNat_eq bs.length additional]
    sym_steps
    sym_branch hbr_ne1
    · sym_steps
      sym_branch hbr_znew
      · exfalso; simp only [beq_iff_eq] at hbr_znew
        have hz : (BitVec.ofNat 64 (bs.length + additional)).toNat = 0 := by rw [hbr_znew]; rfl
        omega
      · sym_call hshim; sym_steps
        have hpure_alloc :
            1 ≤ (BitVec.ofNat 64 (bs.length + additional)).toNat ∧
            (BitVec.ofNat 64 (bs.length + additional)).toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 (bs.length + additional)).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 (bs.length + additional)).toNat ≤ physAvail ∧
            mallocSlotsCost (BitVec.ofNat 64 (bs.length + additional)).toNat ≤ slotsAvail := by
          rw [hnew_toNat]
          exact ⟨by omega, hnewMax, by decide, by change 1 ≤ bs.length + additional; omega, hphys, hslots⟩
        sym_call halloc; rw [hnew_toNat]
        sym_open_inv as ⟨hnew_nz, hnew_al, hnew_va, hnew_64⟩
        let newPtr := rb_ret.x0
        sym_branch hbr_null
        · exfalso; exact hnew_nz (by simpa using hbr_null)
        · rw [hsp_split]
          sep_rw [Entails.of_eq (show
            (ptsToU64 rb.x0 .full ptr ∗ (ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              (ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb.x0 + 24#64) .full sharedPtr))) =
            (ptsTo rb.x0 .full (leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
              (ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb.x0 + 24#64) .full sharedPtr)) by
            rw [ptsToU64_pair_eq]; exact (Carbon.sepConj_assoc _ _ _).symm)]
          sym_steps
          try rw [readSlice_pair64_w0, readSlice_pair64_w8]
          sym_branch hbr_hi
          · exfalso; exact hn_hi (by simpa [BitVec.lt_def] using hbr_hi)
          · sym_steps
            sym_branch hbr_zlen
            · exfalso; simp only [beq_iff_eq] at hbr_zlen
              have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [hbr_zlen]; rfl
              omega
            · sym_steps
              rw [ptsToUninit_add (addr := newPtr) (m := bs.length) (n := additional) (by omega)]
              have hpure_cpy :
                  bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
                  newPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 ∧
                  ptr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
                dsimp only [newPtr]; rw [hlen_toNat]; exact ⟨rfl, by omega, hsrc⟩
              conv => arg 3; rw [← hlen_toNat]
              sym_call hmemcpy; rw [hlen_toNat]; sym_steps
              sym_call hldadd
              sym_open_inv as ⟨hx0_ret, _hld⟩
              rw [hx0_ret]; sym_steps
              try rw [readSlice_pair64_w0, readSlice_pair64_w8]
              try rw [add_neg_one_eq_sub_one refCnt]
              try rw [ptsToU64_pair_eq rb.x0]
              try rw [ptsToU64_pair_at16_eq rb.x0]
              try rw [ptsToU64_pair_eq ((rb.sp - 96#64) + 8#64)]
              rw [← show ((rb.sp - 96#64) + 8#64) + 16#64 = (rb.sp - 96#64) + 24#64 by rw [BitVec.add_assoc]; rfl]
              refine reaches_bupd_perm (by sep_frame; exact Entails.rfl)
                (stack_slots24_to_uninit32 (rb.sp - 96#64)
                  (BitVec.ofNat 64 (bs.length + additional)) newPtr (0#64 + BitVec.ofNat 64 bs.length)) ?_
              sym_stack_free; sym_ret
              sym_pack_post [newPtr] <;> (try (dsimp only [newPtr]; omega))
    · exfalso; exact hrc_ne (by simpa using hbr_ne1)

end LibsignalBinary.Proofs.Wire.BytesReserve
