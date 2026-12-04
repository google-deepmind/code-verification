/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.Defs

/-!
# SPQR v1.6.0 `Vec<u8>` Reserve Helper (`LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase`)

Proves `spqr_vec_u8_reserve_atom_ok` (`spqrVecU8ReserveSpec`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn CalleeSavedPreserved
  sepExists_intro sepExists_elim sepExists_mono sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  doReserveFreshSpec doReserveGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_pos
)
open LibsignalBinary.Proofs.Spqr.Defs (
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrFinishGrowAtom spqrDoReserveAtom
  spqr_do_reserve_fresh_atom_ok spqr_do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  ProtoEncodePlacement ProtoVarintCodeCtx
  reserveStepPhys mallocPhysCost_le_reserveStepPhys reallocPhysCost_le_reserveStepPhys
  mallocSlotsCost_le_32 reallocSlotsCost_le_36
)

/-! ## 1. Unified `Vec<u8>` Growth Helper (`spqr_vec_u8_reserve_atom_ok`) -/

private theorem rawVecGrowCapGen_le_of_bounds {elemSize oldCap reqCap maxReq : Nat}
    (hreq : reqCap ≤ maxReq) (hdbl : 2 * oldCap ≤ maxReq)
    (hmin : rawVecMinNonZeroCap elemSize ≤ maxReq) :
    rawVecGrowCapGen elemSize oldCap reqCap ≤ maxReq := by
  unfold rawVecGrowCapGen
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hreq, hdbl⟩, hmin⟩

@[expose] def spqrVecU8ReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap used addLen maxReq : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail extStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + extStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 used ∧ rb.x2 = BitVec.ofNat 64 addLen ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      bs.length ≤ oldCap ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧
      used + addLen ≤ maxReq ∧ 2 * oldCap ≤ maxReq ∧ 8 ≤ maxReq ∧
      maxReq ≤ MAX_MALLOC_REQ ∧
      reserveStepPhys maxReq ≤ physAvail ∧ 36 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full bs ∗
       ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
       block oldPtr oldCap) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜used + addLen ≤ newCap ∧ 1 ≤ newCap ∧ newCap < 2 ^ 63 ∧
        newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64 ∧
        physAvail - reserveStepPhys maxReq ≤ pa' ∧ slotsAvail - 36 ≤ sa'⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap pa' sa'

@[simp] theorem spqrVecU8ReserveSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap used addLen maxReq : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (spqrVecU8ReserveSpec heap block selfPtr oldPtr oldCap used addLen maxReq bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrVecU8ReserveSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap used addLen maxReq : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (spqrVecU8ReserveSpec heap block selfPtr oldPtr oldCap used addLen maxReq bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqr_vec_u8_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap used addLen maxReq : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail extStackNeed : Nat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail extStackNeed))
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail extStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (spqrVecU8ReserveSpec m.Heap m.Block selfPtr oldPtr oldCap used addLen maxReq bs
        physAvail slotsAvail extStackNeed) := by
  have hcode_dr : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl :=
    Entails.trans hctx (by unfold ProtoVarintCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx (by unfold ProtoVarintCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [spqrVecU8ReserveSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hself16, hx1, hx2, hx3, hx4, hbsOld, hold63, holdNe, hreq, hdbl, h8, hmax, hphys, hslots⟩ => ?_
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  have hused64 : used < 2 ^ 64 := by omega
  have hadd64 : addLen < 2 ^ 64 := by omega
  have hx1_nat : rb.x1.toNat = used := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hused64]
  have hx2_nat : rb.x2.toNat = addLen := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd64]
  let newCap := rawVecGrowCapGen 1 oldCap (used + addLen)
  have hnew_le : newCap ≤ maxReq :=
    rawVecGrowCapGen_le_of_bounds hreq hdbl (Nat.le_trans (by decide : rawVecMinNonZeroCap 1 ≤ 8) h8)
  have hnew_max : newCap ≤ MAX_MALLOC_REQ := Nat.le_trans hnew_le hmax
  have hnew_ge : used + addLen ≤ newCap := rawVecGrowCapGen_ge_req 1 oldCap (used + addLen)
  have hnew_pos : 1 ≤ newCap := rawVecGrowCapGen_pos 1 oldCap (used + addLen)
  have hnew63 : newCap < 2 ^ 63 := by omega
  by_cases hold0 : oldCap = 0
  · subst hold0
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs_nil; simp only [↓reduceIte]
    have hm_phys : mallocPhysCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail := by
      rw [Nat.one_mul, hx1_nat, hx2_nat]
      exact Nat.le_trans (mallocPhysCost_le_reserveStepPhys hnew_le) hphys
    have hm_slots : mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail :=
      Nat.le_trans (mallocSlotsCost_le_32 _) (by omega)
    have hfresh := spqr_do_reserve_fresh_atom_ok m selfPtr oldPtr 1 1 physAvail slotsAvail extStackNeed
      hcode_dr hcode_fg hpl.ven_do_reserve_fg hpl.ven_fg_shim hpl.ven_fg_alloc hshim halloc
    have hex := hfresh rb (112 + extStackNeed) hsp (Nat.le_refl _)
    dsimp only [doReserveFreshSpec] at hex
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (112 + extStackNeed) ∗
          (∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ USER_VA_LIMIT ∧
              newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 64⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat))) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ∗
            m.Block newPtr (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ∗
            m.Heap (physAvail - mallocPhysCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)))
              (slotsAvail - mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)))))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => ?_))
      (Reaches.mono_pre ?_ hex)
    · apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      apply sepExists_elim; intro newPtr
      rw [Nat.one_mul, hx1_nat, hx2_nat]
      apply pure_sepConj_elim_left; intro ⟨hpNe, _, _, hpBd⟩
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost newCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost newCap))
      have hp' : physAvail - reserveStepPhys maxReq ≤ physAvail - mallocPhysCost newCap := by
        have := mallocPhysCost_le_reserveStepPhys hnew_le; omega
      have hs' : slotsAvail - 36 ≤ slotsAvail - mallocSlotsCost newCap := by
        have := mallocSlotsCost_le_32 newCap; omega
      have hnil_pts : (emp : SepProp) = ptsTo newPtr .full [] := (Carbon.ptsTo_nil newPtr .full).symm
      refine pure_sepConj_intro_left ⟨hnew_ge, hnew_pos, hnew63, hpNe, hpBd, hp', hs'⟩ ?_
      simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero]
      rw [← hnil_pts]; sep_perm
    · apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      have hmx : 1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ := by
        rw [Nat.one_mul, hx1_nat, hx2_nat]; exact hnew_max
      exact pure_sepConj_intro_left
        ⟨hx0, hself16, hx3, hx4, Nat.le_refl 1, by decide, Nat.le_refl 1, hmx, hm_phys, hm_slots⟩
        (by sep_perm)
  · simp only [hold0, ↓reduceIte]
    have hold1 : 1 ≤ oldCap := by omega
    have hr_phys : reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail := by
      rw [Nat.one_mul, hx1_nat, hx2_nat]
      exact Nat.le_trans (reallocPhysCost_le_reserveStepPhys hnew_le) hphys
    have hr_slots : reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail :=
      Nat.le_trans (reallocSlotsCost_le_36 _) hslots
    have hgrow := spqr_do_reserve_grow_atom_ok m selfPtr oldPtr 1 1 oldCap bs
      physAvail slotsAvail extStackNeed hcode_dr hcode_fg
      hpl.ven_do_reserve_fg hpl.ven_fg_realloc hrealloc
    have hex := hgrow rb (112 + extStackNeed) hsp (Nat.le_refl _)
    dsimp only [doReserveGrowSpec] at hex
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (112 + extStackNeed) ∗
          (∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ USER_VA_LIMIT ∧
              newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 64⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat))) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length)
              (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) - bs.length) ∗
            m.Block newPtr (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ∗
            m.Heap (physAvail - reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) +
                freePhysRefund (1 * oldCap))
              (slotsAvail - reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)))))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => ?_))
      (Reaches.mono_pre ?_ hex)
    · apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      apply sepExists_elim; intro newPtr
      rw [Nat.one_mul, Nat.one_mul, hx1_nat, hx2_nat]
      apply pure_sepConj_elim_left; intro ⟨hpNe, _, _, hpBd⟩
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - reallocPhysCost newCap + freePhysRefund oldCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - reallocSlotsCost newCap))
      have hp' : physAvail - reserveStepPhys maxReq ≤
          physAvail - reallocPhysCost newCap + freePhysRefund oldCap := by
        have := reallocPhysCost_le_reserveStepPhys hnew_le; omega
      have hs' : slotsAvail - 36 ≤ slotsAvail - reallocSlotsCost newCap := by
        have := reallocSlotsCost_le_36 newCap; omega
      exact pure_sepConj_intro_left ⟨hnew_ge, hnew_pos, hnew63, hpNe, hpBd, hp', hs'⟩ (by sep_perm)
    · apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      rw [Nat.one_mul]
      have hmx : 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ := by
        rw [Nat.one_mul, hx1_nat, hx2_nat]; exact hnew_max
      exact pure_sepConj_intro_left
        ⟨hx0, hself16, hx3, hx4, Nat.le_refl 1, by decide, Nat.le_refl 1,
          hold1, holdNe, hbsOld, hmx, hr_phys, hr_slots⟩
        (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase
