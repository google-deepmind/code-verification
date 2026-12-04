/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Common.PoolPotentialCore

/-!
# `DeserPoolHeap` Reallocation & `RawVecInner::do_reserve_and_handle` (`Protocol.PoolAlloc4d2`)

Part of [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4d2

open Arm64 (USER_VA_LIMIT leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome pageAlignUp)
open Carbon (AbiCallOk AbiSpec MachineRegs Reaches GName SepProp SepPersistent Entails
  ptsTo ptsToUninit StackBelow regsOwn pure_intro sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt mkMallocngIfaceGib2
  MallocngBlock MallocngHeapPAt MallocngHeapPAt_mono maxMallocReqAt
  reallocGrowSpec reallocGrowReqStepSpecAt
  realloc_grow_req_pqr_closed_sym_ok_at mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt)
open VerifiedLibraries.Mallocng.Pure (MallocngState
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustReallocSym rdlReallocSym
  rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom rust_alloc_shim_tail_jump26_sym_ok rawVecGrowCapGen)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (heapPAt_shift_up)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (slotReqWeight slotReqCnt
  vecGrowTierPot vecGrowCntPot vecMmapSlackPot vecGrowPot_zero vecGrowPot_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 (DeserPoolPred deserPoolPred_shiftMono
  deserPoolPred_mono deserPoolPred_pe_se_floor deserPoolPred_slotted_grow
  deserPoolPred_mmap_step deserPoolPred_free_step deserPoolPred_inplace_step
  deserPoolPred_mremap_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (DeserPoolHeap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (allocRemW allocRemCnt
  allocLiveMp allocRemMp allocLiveMc allocRemMc
  abiCallOk_conseq abiCallOk_conseq_with_pre abiCallOk_sepExists_pre)

/-! ## 1. Pure Reallocation Transitions & Per-Field Growth Potential (`fieldSlackPot`) -/

@[expose] def fieldSlackPot (cap : Nat) : Nat :=
  2 * vecMmapSlackPot cap + (if cap < MMAP_THRESHOLD then 8192 else 0)

theorem fieldSlackPot_zero : fieldSlackPot 0 = 49152 := by
  unfold fieldSlackPot; rw [vecGrowPot_zero.2.2]; decide

@[expose] def reallocRemSlack (remSlack newReq : Nat) : Nat :=
  if newReq < MMAP_THRESHOLD then remSlack else remSlack - 8192

@[expose] def reallocLiveMp (liveMp oldReq newReq : Nat) : Nat :=
  liveMp + (freePhysRefund newReq - freePhysRefund oldReq)

@[expose] def reallocRemMp (remMp oldReq newReq : Nat) : Nat :=
  remMp - (freePhysRefund newReq - freePhysRefund oldReq)

@[expose] def reallocDmc (oldReq newReq : Nat) : Nat :=
  (if MMAP_THRESHOLD ≤ newReq then 1 else 0) - (if MMAP_THRESHOLD ≤ oldReq then 1 else 0)

@[expose] def reallocLiveMc (liveMc oldReq newReq : Nat) : Nat :=
  liveMc + reallocDmc oldReq newReq

@[expose] def reallocRemMc (remMc oldReq newReq : Nat) : Nat :=
  remMc - reallocDmc oldReq newReq

@[expose] def vecStepRemSlack (remSlack oldCap newCap : Nat) : Nat :=
  if oldCap = 0 then remSlack else reallocRemSlack remSlack newCap

@[expose] def vecStepLiveMp (liveMp oldCap newCap : Nat) : Nat :=
  if oldCap = 0 then allocLiveMp liveMp newCap else reallocLiveMp liveMp oldCap newCap

@[expose] def vecStepRemMp (remMp oldCap newCap : Nat) : Nat :=
  if oldCap = 0 then allocRemMp remMp newCap else reallocRemMp remMp oldCap newCap

@[expose] def vecStepLiveMc (liveMc oldCap newCap : Nat) : Nat :=
  if oldCap = 0 then allocLiveMc liveMc newCap else reallocLiveMc liveMc oldCap newCap

@[expose] def vecStepRemMc (remMc oldCap newCap : Nat) : Nat :=
  if oldCap = 0 then allocRemMc remMc newCap else reallocRemMc remMc oldCap newCap

theorem freePhysRefund_mono {a b : Nat} (hab : a ≤ b) : freePhysRefund a ≤ freePhysRefund b := by
  unfold freePhysRefund
  by_cases ha : a < MMAP_THRESHOLD
  · simp [ha]
  · simp only [ha, show ¬ b < MMAP_THRESHOLD by omega, ↓reduceIte]; unfold pageAlignUp
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

theorem vecFieldGrow_pot_ok {oldCap len newCap remW remCnt remSlack : Nat}
    (hlt : oldCap < len) (hlen_cap : len ≤ 2097152) (hnc : newCap = rawVecGrowCapGen 1 oldCap len)
    (hw_in : vecGrowTierPot oldCap ≤ remW) (hc_in : vecGrowCntPot oldCap ≤ remCnt)
    (hs_in : fieldSlackPot oldCap ≤ remSlack) :
    newCap ≤ 4194304 ∧
    (MMAP_THRESHOLD ≤ newCap → newCap ≤ 2 * len) ∧
    (len < MMAP_THRESHOLD → slotReqWeight len ≤ remW ∧ slotReqCnt len ≤ remCnt) ∧
    (newCap < MMAP_THRESHOLD → slotReqWeight newCap ≤ allocRemW remW len ∧ slotReqCnt newCap ≤ allocRemCnt remCnt len) ∧
    (oldCap ≠ 0 → MMAP_THRESHOLD ≤ newCap → 8192 ≤ remSlack) ∧
    vecGrowTierPot newCap ≤ allocRemW (allocRemW remW len) newCap ∧
    vecGrowCntPot newCap ≤ allocRemCnt (allocRemCnt remCnt len) newCap ∧
    fieldSlackPot newCap ≤ vecStepRemSlack remSlack oldCap newCap := by
  have hnc_ge : Nat.max 8 (Nat.max (2 * oldCap) len) ≤ newCap := by
    rw [hnc]; unfold rawVecGrowCapGen VerifiedLibraries.RustStd.rawVecMinNonZeroCap; simp; omega
  have hnc_ub : newCap ≤ 8 ∨ newCap ≤ 2 * len := by
    by_cases h4 : 4 ≤ len
    · right; rw [hnc]; exact VerifiedLibraries.RustStd.rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
        (by dsimp [VerifiedLibraries.RustStd.rawVecMinNonZeroCap]; omega)
    · left; rw [hnc]; exact VerifiedLibraries.RustStd.rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
        (by dsimp [VerifiedLibraries.RustStd.rawVecMinNonZeroCap]; omega)
  have hnc_ge_len : len ≤ newCap :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hnc_ge)
  obtain ⟨hpot_w, hpot_c, hpot_s_ge, hpot_s_lt⟩ := vecGrowPot_step hlt hlen_cap hnc_ge
  refine ⟨by omega, fun hge => by dsimp [MMAP_THRESHOLD] at hge; omega, fun _ => ⟨by omega, by omega⟩,
    fun _ => by unfold allocRemW allocRemCnt; split <;> omega,
    fun _ _ => by unfold fieldSlackPot at hs_in; by_cases ho : oldCap < MMAP_THRESHOLD
                  · simp only [ho, ↓reduceIte] at hs_in; omega
                  · have := hpot_s_ge (by omega); omega,
    by unfold allocRemW; split <;> split <;> omega,
    by unfold allocRemCnt; split <;> split <;> omega, ?_⟩
  unfold vecStepRemSlack reallocRemSlack; unfold fieldSlackPot at hs_in ⊢
  by_cases hc0 : oldCap = 0
  · subst hc0; have h0 : 0 < MMAP_THRESHOLD := by decide
    have := hpot_s_lt h0; simp only [h0, ↓reduceIte] at hs_in ⊢; split <;> omega
  · simp only [hc0, ↓reduceIte]
    by_cases hnc_lt : newCap < MMAP_THRESHOLD
    · have ho : oldCap < MMAP_THRESHOLD := by omega
      have := hpot_s_lt ho; simp only [hnc_lt, ho, ↓reduceIte] at hs_in ⊢; omega
    · simp only [hnc_lt, ↓reduceIte]
      by_cases ho : oldCap < MMAP_THRESHOLD
      · have := hpot_s_lt ho; simp only [ho, ↓reduceIte] at hs_in; omega
      · have := hpot_s_ge (by omega); simp only [ho, ↓reduceIte] at hs_in; omega

/-! ## 2. Spatial `DeserPoolHeap` Reallocation (`realloc_deser_ok` & `rust_realloc_deser_ok`) -/

@[expose] def DeserReallocBudgetOk (oldReq newReq paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : Prop :=
  1 ≤ oldReq ∧ oldReq ≤ newReq ∧ newReq ≤ 4194304 ∧
  1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
  (newReq < MMAP_THRESHOLD → slotReqWeight newReq ≤ remW ∧ slotReqCnt newReq ≤ remCnt) ∧
  (MMAP_THRESHOLD ≤ newReq → freePhysRefund newReq ≤ remMp ∧ 1 ≤ remMc ∧ 8192 ≤ remSlack) ∧
  (MMAP_THRESHOLD ≤ oldReq → freePhysRefund oldReq ≤ liveMp ∧ 1 ≤ liveMc)

@[expose] def reallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      DeserReallocBudgetOk oldReq newReq paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := fun _ rb' =>
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    MallocngBlock γ newPtr newReq ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      (allocRemW remW newReq) (allocRemCnt remCnt newReq) (reallocRemSlack remSlack newReq)
      (reallocLiveMp liveMp oldReq newReq) (reallocRemMp remMp oldReq newReq)
      (reallocLiveMc liveMc oldReq newReq) (reallocRemMc remMc oldReq newReq) 0 0

@[simp] theorem reallocDeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (reallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem reallocDeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (reallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem deserPoolPred_rebalance {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc : Nat}
    {st : MallocngState} {pa1 pe1 sa1 se1 pa2 pe2 sa2 se2 : Nat}
    (hp : pa1 + pe1 = pa2 + pe2) (hs : sa1 + se1 = sa2 + se2)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc st pa1 pe1 sa1 se1) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc st pa2 pe2 sa2 se2 := by
  obtain ⟨hgib, h1, h2, h3, h4, ma0, tm0, g0, op0, om0, m63p, m63c, us, cw, cc,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, ec, ep, es⟩ := hP
  exact ⟨by unfold Gib2IfacePred at hgib ⊢; omega, h1, h2, h3, h4, ma0, tm0, g0, op0, om0, m63p, m63c, us, cw, cc,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, ec, by omega, by omega⟩

private theorem deserPoolPred_inc_mmapCnt {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc : Nat}
    {st : MallocngState} {pa pe sa se d : Nat} (hd : d ≤ remMc)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc st pa pe sa se) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp (liveMc + d) (remMc - d) st pa pe sa se := by
  obtain ⟨hgib, h1, h2, h3, h4, ma0, tm0, g0, op0, om0, m63p, m63c, us, cw, cc,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, ec, ep, es⟩ := hP
  exact ⟨hgib, h1, h2, h3, h4, ma0, tm0, g0, op0, om0, m63p, m63c, us, cw, cc,
    e1, e2, e3, e4, e5, e6, e7, e8, by omega, by omega, e11, e12, ec, ep, by omega⟩

theorem realloc_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  let P := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
  let Q := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
    (allocRemW remW newReq) (allocRemCnt remCnt newReq) remSlack
    (allocLiveMp liveMp newReq) (allocRemMp remMp newReq) (allocLiveMc liveMc newReq) (allocRemMc remMc newReq)
  let R := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
    (allocRemW remW newReq) (allocRemCnt remCnt newReq) (reallocRemSlack remSlack newReq)
    (reallocLiveMp liveMp oldReq newReq) (reallocRemMp remMp oldReq newReq)
    (reallocLiveMc liveMc oldReq newReq) (reallocRemMc remMc oldReq newReq)
  let pa0 := reallocPhysCost newReq; let sa0 := reallocSlotsCost newReq
  let preB (hb : PLift (DeserReallocBudgetOk oldReq newReq paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc)) (r : MachineRegs) : SepProp :=
    ⌜r.x0 = ptr ∧ r.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt .gib2 P γ pl 0 0
  refine abiCallOk_conseq (abiCallOk_sepExists_pre (preF := preB)
      (post := (reallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc).post) fun ⟨hb⟩ => ?_)
    (Nat.le_refl _) (fun r => ?_) (fun _ _ => Entails.rfl)
  · obtain ⟨hold1, hle, h4m, hpfl, hsfl, hsl_ok, hmm_ok, hold_mm⟩ := hb
    have href_mono := freePhysRefund_mono hle
    have hnew1 : 1 ≤ newReq := by omega
    have hmax_m : newReq ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; omega
    have hcap_gib2 : newReq ≤ maxMallocReqAt .gib2 := Nat.le_trans h4m (by decide)
    have hcore := realloc_grow_req_pqr_closed_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (R := R) (γ := γ) hplM deps
      (deserPoolPred_shiftMono _ _ _ _ _ _ _ _ _ _ _ _ _) hm ptr bs oldReq newReq pa0 sa0
      (fun st st'' pe se physRem slotsRem hr1 hr_lt _ _ hinv _ hP hstep => by
        obtain ⟨hw, hc⟩ := hsl_ok hr_lt
        have hQ0 : Q st'' 0 physRem 0 slotsRem := by
          dsimp only [Q]; simp only [allocRemW, allocRemCnt, allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, hr_lt, ↓reduceIte]
          exact deserPoolPred_slotted_grow hr1 hr_lt hw hc hinv hP hstep
        obtain ⟨_, hsr⟩ := deserPoolPred_pe_se_floor hQ0
        have hp_z : pa0 - mallocPhysCost newReq = 0 := Nat.sub_self _
        have hs_4 : sa0 - mallocSlotsCost newReq = 4 := by dsimp [sa0, reallocSlotsCost]; omega
        exact deserPoolPred_rebalance (by rw [hp_z]; omega) (by rw [hs_4]; omega) hQ0)
      (fun st st' newG pe se physRem slotsRem hge _ _ _ _ _ hP hstep => by
        have hnlt : ¬ newReq < MMAP_THRESHOLD := by omega
        obtain ⟨hmp, hmc, _⟩ := hmm_ok hge
        have hQ0 : Q st' 0 physRem 0 slotsRem := by
          dsimp only [Q]; simp only [allocRemW, allocRemCnt, allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, hnlt, ↓reduceIte]
          exact deserPoolPred_mmap_step hge hmp hmc hP hstep
        obtain ⟨_, hsr⟩ := deserPoolPred_pe_se_floor hQ0
        have hp_z : pa0 - mallocPhysCost newReq = 0 := Nat.sub_self _
        have hs_4 : sa0 - mallocSlotsCost newReq = 4 := by dsimp [sa0, reallocSlotsCost]; omega
        exact deserPoolPred_rebalance (by rw [hp_z]; omega) (by rw [hs_4]; omega) hQ0)
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx hinv _ hQ hsl _ hpost => by
        have hf := deserPoolPred_free_step hgPos hidx hinv hQ hsl hpost; dsimp only [Q] at hf; dsimp only [R]
        by_cases hge_n : MMAP_THRESHOLD ≤ newReq
        · have hnlt_n : ¬ newReq < MMAP_THRESHOLD := by omega
          obtain ⟨hmp_n, hmc_n, _⟩ := hmm_ok hge_n
          by_cases hge_o : MMAP_THRESHOLD ≤ oldReq
          · obtain ⟨_, _⟩ := hold_mm hge_o
            simp only [allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, reallocRemSlack, reallocLiveMp,
              reallocRemMp, reallocLiveMc, reallocRemMc, reallocDmc, hnlt_n, hge_n, hge_o, ↓reduceIte,
              Nat.min_eq_right (show freePhysRefund oldReq ≤ liveMp + freePhysRefund newReq by omega),
              Nat.min_eq_right (show 1 ≤ liveMc + 1 by omega)] at hf ⊢
            rw [show liveMp + freePhysRefund newReq - freePhysRefund oldReq = liveMp + (freePhysRefund newReq - freePhysRefund oldReq) by omega,
                show remMp - freePhysRefund newReq + freePhysRefund oldReq = remMp - (freePhysRefund newReq - freePhysRefund oldReq) by omega,
                show liveMc + 1 - 1 = liveMc + (1 - 1) by omega, show remMc - 1 + 1 = remMc - (1 - 1) by omega] at hf
            exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) hf
          · have href_o : freePhysRefund oldReq = 0 := by unfold freePhysRefund; simp [show oldReq < MMAP_THRESHOLD by omega]
            simp only [allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, reallocRemSlack, reallocLiveMp,
              reallocRemMp, reallocLiveMc, reallocRemMc, reallocDmc, hnlt_n, hge_n, hge_o, href_o, Nat.sub_zero, ↓reduceIte] at hf ⊢
            exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) hf
        · have hn_lt : newReq < MMAP_THRESHOLD := by omega
          have href_n : freePhysRefund newReq = 0 := by unfold freePhysRefund; simp [hn_lt]
          have href_o : freePhysRefund oldReq = 0 := by unfold freePhysRefund; simp [show oldReq < MMAP_THRESHOLD by omega]
          simp only [allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, reallocRemSlack, reallocLiveMp,
            reallocRemMp, reallocLiveMc, reallocRemMc, reallocDmc, hn_lt, hge_n, show ¬ MMAP_THRESHOLD ≤ oldReq by omega,
            href_n, href_o, Nat.sub_self, Nat.add_zero, Nat.sub_zero, ↓reduceIte] at hf ⊢; exact hf)
      (fun st pe se allocId info gPos idx off hgPos hidx _ _ hP _ _ _ _ hsl _ _ _ h131 hpc hsc => by
        have hn_lt : newReq < MMAP_THRESHOLD := by dsimp [MMAP_THRESHOLD]; omega
        have href_n : freePhysRefund newReq = 0 := by unfold freePhysRefund; simp [hn_lt]
        have href_o : freePhysRefund oldReq = 0 := by unfold freePhysRefund; simp [show oldReq < MMAP_THRESHOLD by omega]
        have hip := deserPoolPred_inplace_step hgPos hidx hsl hle h131 hpc hsc hP; dsimp only [R]
        simp only [allocRemW, allocRemCnt, reallocRemSlack, reallocLiveMp, reallocRemMp, reallocLiveMc, reallocRemMc,
          reallocDmc, hn_lt, show ¬ MMAP_THRESHOLD ≤ newReq by omega, show ¬ MMAP_THRESHOLD ≤ oldReq by omega,
          href_n, href_o, Nat.sub_self, Nat.add_zero, Nat.sub_zero, ↓reduceIte] at hip ⊢
        exact deserPoolPred_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hip)
      (fun st pe se allocId info gPos off hgPos hidx0 newBase newPages hinv _ hP _ _ _ _ hsl0
          hsc63 hmp_le hnp_eq _ hge_n _ _ hpc _ _ _ _ => by
        obtain ⟨_, hmc_n, hsl_n⟩ := hmm_ok hge_n
        have hmrem := deserPoolPred_mremap_step (newBase := newBase)
          hgPos hidx0 hinv hsl0 hsc63 hmp_le hnp_eq hle hge_n hpc (by omega) hsl_n hP
        dsimp only at hmrem; dsimp only [R]
        simp only [allocRemW, allocRemCnt, reallocRemSlack, reallocLiveMp, reallocRemMp,
          reallocLiveMc, reallocRemMc, reallocDmc, show ¬ newReq < MMAP_THRESHOLD by omega, hge_n, ↓reduceIte]
        by_cases hge_o : MMAP_THRESHOLD ≤ oldReq
        · simp only [hge_o, ↓reduceIte, Nat.sub_self, Nat.add_zero, Nat.sub_zero]; exact hmrem
        · simp only [hge_o, ↓reduceIte, Nat.sub_zero]; exact deserPoolPred_inc_mmapCnt hmc_n hmrem)
      (hmeta_guard := by intros; simp [VerifiedLibraries.Mallocng.metaShiftGuardAt_gib2])
    exact abiCallOk_conseq_with_pre hcore (φ := fun r => r.x1.toNat = newReq) (Nat.le_refl _)
      (fun _ => Entails.trans (sepConj_elim_left _ _) (Carbon.pure_elim fun h => pure_intro h.2.1))
      (fun _ _ => by
        dsimp only [preB, reallocGrowReqStepSpecAt]
        have hshift : MallocngHeapPAt .gib2 P γ pl 0 0 ⊢ MallocngHeapPAt .gib2 P γ pl pa0 sa0 := by
          refine heapPAt_shift_up (fun st pe se hP => ?_)
            (fun st pe se _ _ hP => deserPoolPred_rebalance (by omega) (by omega) hP)
          obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
          have hsa_ok : sa0 ≤ 36 := by dsimp [sa0, reallocSlotsCost]; unfold mallocSlotsCost; split <;> omega
          by_cases hlt : newReq < MMAP_THRESHOLD
          · have : pa0 ≤ 1081344 := by dsimp [pa0, reallocPhysCost]; unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
            exact ⟨by omega, by omega⟩
          · obtain ⟨_, _, _⟩ := hmm_ok (by omega)
            have : pa0 = freePhysRefund newReq + 16384 := by dsimp [pa0, reallocPhysCost]; unfold mallocPhysCost freePhysRefund; simp [hlt]
            exact ⟨by omega, by omega⟩
        refine pure_sepConj_elim_left fun ⟨h0, h1, hnz, hbs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, hnz, hbs, hle, hnew1, hmax_m,
            mmapAllocPageBytes_le_maxVmaBytes_of_maxMallocReqAt hcap_gib2, Nat.le_refl _, Nat.le_refl _⟩
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hshift))))
      (fun _ _ hr1 => by
        dsimp only [reallocGrowReqStepSpecAt, reallocGrowSpec, reallocDeserSpec, DeserPoolHeap]; rw [hr1]
        exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (MallocngHeapPAt_mono (deserPoolPred_shiftMono _ _ _ _ _ _ _ _ _ _ _ _ _) (Nat.zero_le _) (Nat.zero_le _))))))
  · dsimp only [reallocDeserSpec, DeserPoolHeap]
    refine pure_sepConj_elim_left fun ⟨h0, h1, hnz, hbs, hb⟩ =>
      Entails.trans (pure_sepConj_intro_left ⟨h0, h1, hnz, hbs⟩ Entails.rfl)
        (sepExists_intro (fun x => preB x r) (PLift.up hb))

@[expose] def rdlReallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 4960
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
      rb.x3.toNat = newReq ∧ bs.length ≤ oldReq ∧
      DeserReallocBudgetOk oldReq newReq paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ ptr oldReq ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := (reallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc).post

@[simp] theorem rdlReallocDeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (rdlReallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlReallocDeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (rdlReallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rust_realloc_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq newReq : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocDeserSpec γ pl ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrealloc := realloc_deser_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hm ptr bs oldReq newReq gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlReallocSym)
    hplR.sym_rust_realloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_realloc ?_
  rw [hplR.sym_rdl_realloc]; have hven := hplR.ven_rdl_realloc
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [rdlReallocDeserSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
        rb.x3.toNat = newReq ∧ bs.length ≤ oldReq ∧
        DeserReallocBudgetOk oldReq newReq paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4960 ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hne, hal16, halNew, hx3, hbsOld, hb⟩ => ?_)
  subst hx0; have ⟨hold1, hle, h4m, _, _, _, _, _⟩ := hb
  sym_stack_alloc 64; sym_steps; sym_branch hbr1
  · exfalso; simp [BitVec.lt_def] at hbr1; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free
      rw [show word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 = rb.x19 by
            simp [Carbon.Pure.readSlice, List.take_of_length_le],
          show word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 = rb.x20 by
            simp [Carbon.Pure.readSlice, List.take_of_length_le]]
      have hpure_r : rb.x3.toNat = newReq ∧ rb.x0 ≠ 0#64 ∧ bs.length ≤ oldReq ∧
          DeserReallocBudgetOk oldReq newReq paFloor saFloor
            remW remCnt remSlack liveMp remMp liveMc remMc := ⟨hx3, hne, hbsOld, hb⟩
      sym_call hrealloc

end LibsignalBinary.Proofs.Protocol.PoolAlloc4d2
