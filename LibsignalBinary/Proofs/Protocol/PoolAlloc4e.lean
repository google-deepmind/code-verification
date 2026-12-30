/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a

/-!
# Pooled `prost::encoding::bytes::merge` Potentials & Capacity Predicates (`Protocol.PoolAlloc4e`)

Capacity-tracked `RustVecU8CapOwn` / `OptVecU8CapOwn` predicates and pure per-field `DeserPoolHeap`
conservation (`bmStep_inv_ok`) for `prostBytesMergeVecAtom` (`P038`) in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4e

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  sepExists sepExists_intro pure_sepConj_intro_left sepConj_elim_right
)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD freePhysRefund)
open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (vecGrowTierPot vecGrowCntPot)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (
  allocRemW allocRemCnt allocLiveMp allocRemMp allocLiveMc allocRemMc
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 (
  fieldSlackPot reallocRemSlack reallocLiveMp reallocRemMp reallocDmc reallocLiveMc reallocRemMc
  vecStepRemSlack vecStepLiveMp vecStepRemMp vecStepLiveMc vecStepRemMc
  freePhysRefund_mono vecFieldGrow_pot_ok
)

/-! ## 1. Capacity-Tracked `RustVecU8CapOwn` & `OptVecU8CapOwn` -/

@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap
        else emp))

theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs :=
  rfl

theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap

theorem pack_rustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap)) ⊢
      RustVecU8CapOwn block vecPtr .full cap bs := by
  dsimp only [RustVecU8CapOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hvec24, hle, hcap63, hne, hbd⟩ ?_
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]; exact Entails.rfl
  · simp only [hc0, ↓reduceIte]; exact Entails.rfl

theorem empty_vec_cap_pack_from_cleared (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (oldCap : Nat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hold63 : oldCap < 2 ^ 63)
    (holdNe : oldPtr ≠ 0#64) (holdBd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗
      (if oldCap = 0 then emp
       else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ⊢
      RustVecU8CapOwn block vecPtr .full oldCap [] := by
  refine Entails.trans ?_
    (pack_rustVecU8CapOwn block vecPtr oldPtr oldCap [] hvec24 (Nat.zero_le _) hold63 holdNe holdBd)
  dsimp only [ptsToU64, List.length]
  by_cases hc0 : oldCap = 0
  · subst hc0; simp only [↓reduceIte]; sep_perm
  · simp only [hc0, ↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj, Nat.sub_zero]
    have hz : oldPtr + BitVec.ofNat 64 0 = oldPtr := by simp
    rw [hz]; sep_perm

theorem pack_copied_vec_cap (block : BitVec 64 → Nat → SepProp)
    (vecPtr dstPtr len : BitVec 64) (dstCap : Nat) (rest : List (BitVec 8))
    (hpos : 1 ≤ dstCap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen_le : len.toNat ≤ rest.length) (hdst_ge : len.toNat ≤ dstCap)
    (hdst63 : dstCap < 2 ^ 63) (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 dstCap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 dstPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 len) ∗
      ptsTo dstPtr .full (rest.take len.toNat) ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 (0 + len.toNat)) (dstCap - (0 + len.toNat)) ∗
      block dstPtr dstCap) ⊢
      RustVecU8CapOwn block vecPtr .full dstCap (rest.take len.toNat) := by
  have hc0 : dstCap ≠ 0 := by omega
  have htk : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  have h0 : 0 + len.toNat = (rest.take len.toNat).length := by omega
  have hl : leBytes64 len = leBytes64 (BitVec.ofNat 64 (rest.take len.toNat).length) := by
    rw [htk]; simp
  rw [h0, hl]
  refine Entails.trans ?_
    (pack_rustVecU8CapOwn block vecPtr dstPtr dstCap (rest.take len.toNat)
      hvec24 (by omega) hdst63 hdstNe hdstBd)
  dsimp only [ptsToU64]
  simp only [hc0, ↓reduceIte]
  sep_perm

@[expose] def OptVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none => ⌜cap = 0⌝ ∗ OptVecU8Own block hdrPtr dq none
  | some bs => RustVecU8CapOwn block hdrPtr dq cap bs

theorem optVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {opt : Option (List (BitVec 8))} :
    OptVecU8CapOwn block hdrPtr dq cap opt ⊢ OptVecU8Own block hdrPtr dq opt := by
  cases opt with
  | none => dsimp only [OptVecU8CapOwn]; exact sepConj_elim_right _ _
  | some bs => dsimp only [OptVecU8CapOwn, OptVecU8Own]; exact rustVecU8CapOwn_to_own

theorem optVecU8Own_none_to_cap {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} :
    OptVecU8Own block hdrPtr dq none ⊢ OptVecU8CapOwn block hdrPtr dq 0 none := by
  dsimp only [OptVecU8CapOwn]
  exact pure_sepConj_intro_left rfl Entails.rfl

/-! ## 2. Sub-Stack, Per-Step `DeserPoolHeap` Updates, & Conservation (`bmStep_inv_ok`) -/

@[expose] def prostBytesMergeDeserSubStack : Nat := 5136

@[expose] def bmNewCap (oldCap len : Nat) : Nat :=
  if oldCap < len then rawVecGrowCapGen 1 oldCap len else oldCap

@[expose] def bmRemW (remW oldCap len : Nat) : Nat :=
  if oldCap < len then allocRemW (allocRemW remW len) (rawVecGrowCapGen 1 oldCap len) else remW

@[expose] def bmRemCnt (remCnt oldCap len : Nat) : Nat :=
  if oldCap < len then allocRemCnt (allocRemCnt remCnt len) (rawVecGrowCapGen 1 oldCap len) else remCnt

@[expose] def bmRemSlack (remSlack oldCap len : Nat) : Nat :=
  if oldCap < len then vecStepRemSlack remSlack oldCap (rawVecGrowCapGen 1 oldCap len) else remSlack

@[expose] def bmLiveMp (liveMp oldCap len : Nat) : Nat :=
  if oldCap < len then vecStepLiveMp liveMp oldCap (rawVecGrowCapGen 1 oldCap len) else liveMp

@[expose] def bmRemMp (remMp oldCap len : Nat) : Nat :=
  if oldCap < len then vecStepRemMp remMp oldCap (rawVecGrowCapGen 1 oldCap len) else remMp

@[expose] def bmLiveMc (liveMc oldCap len : Nat) : Nat :=
  if oldCap < len then vecStepLiveMc liveMc oldCap (rawVecGrowCapGen 1 oldCap len) else liveMc

@[expose] def bmRemMc (remMc oldCap len : Nat) : Nat :=
  if oldCap < len then vecStepRemMc remMc oldCap (rawVecGrowCapGen 1 oldCap len) else remMc

@[expose] def BytesMergeDeserBudgetOk
    (oldCap len paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : Prop :=
  len ≤ 2097152 ∧
  1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
  (1 ≤ len → len ≤ oldCap → MMAP_THRESHOLD ≤ len →
    freePhysRefund len ≤ remMp ∧ 1 ≤ remMc) ∧
  (oldCap < len →
    vecGrowTierPot oldCap ≤ remW ∧
    vecGrowCntPot oldCap ≤ remCnt ∧
    fieldSlackPot oldCap ≤ remSlack ∧
    freePhysRefund len + freePhysRefund (rawVecGrowCapGen 1 oldCap len) ≤ remMp ∧
    2 ≤ remMc ∧
    (MMAP_THRESHOLD ≤ oldCap → freePhysRefund oldCap ≤ liveMp ∧ 1 ≤ liveMc))

theorem freePhysRefund_le_linear (n : Nat) :
    freePhysRefund n ≤ if MMAP_THRESHOLD ≤ n then n + 4115 else 0 := by
  unfold freePhysRefund
  by_cases hlt : n < MMAP_THRESHOLD
  · have hnot : ¬ MMAP_THRESHOLD ≤ n := by omega
    simp [hlt, hnot]
  · have hge : MMAP_THRESHOLD ≤ n := by omega
    simp only [hlt, hge, ↓reduceIte]
    change ((n + 20 + (4096 - 1)) / 4096) * 4096 ≤ n + 4115
    omega

theorem bmStep_inv_ok
    {oldCap oldB len paFloor saFloor
      totalW totalCnt totalSlack liveMp remMp liveMc remMc
      otherW otherCnt otherSlack otherMp otherMc : Nat}
    (hlen_cap : len ≤ 2097152)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor)
    (hold_max : oldCap ≤ 4194304)
    (hold_ub : MMAP_THRESHOLD ≤ oldCap → oldCap ≤ 2 * oldB)
    (hw_sum : otherW + vecGrowTierPot oldCap ≤ totalW)
    (hc_sum : otherCnt + vecGrowCntPot oldCap ≤ totalCnt)
    (hs_sum : otherSlack + fieldSlackPot oldCap ≤ totalSlack)
    (hmp_eq : liveMp = otherMp + freePhysRefund oldCap)
    (hmc_eq : liveMc = otherMc + (if MMAP_THRESHOLD ≤ oldCap then 1 else 0))
    (hmp_avail : 3 * len + 8230 ≤ remMp)
    (hmc_avail : 2 ≤ remMc) :
    let newCap := bmNewCap oldCap len
    BytesMergeDeserBudgetOk oldCap len paFloor saFloor
      totalW totalCnt totalSlack liveMp remMp liveMc remMc ∧
    newCap ≤ 4194304 ∧
    (MMAP_THRESHOLD ≤ newCap → newCap ≤ 2 * (oldB + len)) ∧
    otherW + vecGrowTierPot newCap ≤ bmRemW totalW oldCap len ∧
    otherCnt + vecGrowCntPot newCap ≤ bmRemCnt totalCnt oldCap len ∧
    otherSlack + fieldSlackPot newCap ≤ bmRemSlack totalSlack oldCap len ∧
    bmLiveMp liveMp oldCap len = otherMp + freePhysRefund newCap ∧
    bmLiveMc liveMc oldCap len = otherMc + (if MMAP_THRESHOLD ≤ newCap then 1 else 0) ∧
    bmLiveMp liveMp oldCap len + bmRemMp remMp oldCap len = liveMp + remMp ∧
    bmLiveMc liveMc oldCap len + bmRemMc remMc oldCap len = liveMc + remMc := by
  dsimp only [bmNewCap, bmRemW, bmRemCnt, bmRemSlack, bmLiveMp, bmRemMp, bmLiveMc, bmRemMc]
  have href_len := freePhysRefund_le_linear len
  have href_0 : freePhysRefund 0 = 0 := by decide
  by_cases hlt : oldCap < len
  · simp only [hlt, ↓reduceIte]
    have hge_req := rawVecGrowCapGen_ge_req 1 oldCap len
    unfold BytesMergeDeserBudgetOk
    generalize hnc_def : rawVecGrowCapGen 1 oldCap len = nc at hge_req ⊢
    have hpot := vecFieldGrow_pot_ok hlt hlen_cap hnc_def.symm
      (remW := totalW - otherW) (remCnt := totalCnt - otherCnt)
      (remSlack := totalSlack - otherSlack)
      (by omega) (by omega) (by omega)
    rcases hpot with ⟨hnc_max, hnc_ub, hw1, hw2, hsl_ge, hw_out, hc_out, hs_out⟩
    have href_nc := freePhysRefund_le_linear nc
    have hsum_mp : freePhysRefund len + freePhysRefund nc ≤ remMp := by
      by_cases hm1 : MMAP_THRESHOLD ≤ len <;> by_cases hm2 : MMAP_THRESHOLD ≤ nc
      · have := hnc_ub hm2; simp only [hm1, hm2, ↓reduceIte] at href_len href_nc; omega
      · simp only [hm1, hm2, ↓reduceIte] at href_len href_nc; omega
      · have := hnc_ub hm2; simp only [hm1, hm2, ↓reduceIte] at href_len href_nc; omega
      · simp only [hm1, hm2, ↓reduceIte] at href_len href_nc; omega
    have href_mono : freePhysRefund oldCap ≤ freePhysRefund nc :=
      freePhysRefund_mono (by omega)
    have hbud :
        len ≤ 2097152 ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
        (1 ≤ len → len ≤ oldCap → MMAP_THRESHOLD ≤ len → freePhysRefund len ≤ remMp ∧ 1 ≤ remMc) ∧
        (oldCap < len →
          vecGrowTierPot oldCap ≤ totalW ∧ vecGrowCntPot oldCap ≤ totalCnt ∧
          fieldSlackPot oldCap ≤ totalSlack ∧ freePhysRefund len + freePhysRefund nc ≤ remMp ∧
          2 ≤ remMc ∧ (MMAP_THRESHOLD ≤ oldCap → freePhysRefund oldCap ≤ liveMp ∧ 1 ≤ liveMc)) := by
      refine ⟨hlen_cap, hpa, hsa, fun _ hle => absurd hlt (by omega), fun _ => ?_⟩
      refine ⟨by omega, by omega, by omega, hsum_mp, hmc_avail, fun hge_o => ?_⟩
      simp only [hge_o, ↓reduceIte] at hmc_eq
      exact ⟨by omega, by omega⟩
    refine ⟨hbud, hnc_max, fun hm_nc => by have := hnc_ub hm_nc; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold allocRemW at hw_out hw2 ⊢
      by_cases h1 : len < MMAP_THRESHOLD <;> by_cases h2 : nc < MMAP_THRESHOLD
      · have ht1 := hw1 h1; have ht2 := hw2 h2
        simp only [h1, h2, ↓reduceIte] at hw_out ht2 ⊢; omega
      · have ht1 := hw1 h1; simp only [h1, h2, ↓reduceIte] at hw_out ⊢; omega
      · have ht2 := hw2 h2; simp only [h1, h2, ↓reduceIte] at hw_out ht2 ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hw_out ⊢; omega
    · unfold allocRemCnt at hc_out hw2 ⊢
      by_cases h1 : len < MMAP_THRESHOLD <;> by_cases h2 : nc < MMAP_THRESHOLD
      · have ht1 := hw1 h1; have ht2 := hw2 h2
        simp only [h1, h2, ↓reduceIte] at hc_out ht2 ⊢; omega
      · have ht1 := hw1 h1; simp only [h1, h2, ↓reduceIte] at hc_out ⊢; omega
      · have ht2 := hw2 h2; simp only [h1, h2, ↓reduceIte] at hc_out ht2 ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hc_out ⊢; omega
    · unfold vecStepRemSlack reallocRemSlack at hs_out ⊢
      by_cases hc0 : oldCap = 0 <;> by_cases h2 : nc < MMAP_THRESHOLD
      · simp only [hc0, ↓reduceIte] at hs_out ⊢; omega
      · simp only [hc0, ↓reduceIte] at hs_out ⊢; omega
      · simp only [hc0, h2, ↓reduceIte] at hs_out ⊢; omega
      · have hsl := hsl_ge hc0 (by omega); simp only [hc0, h2, ↓reduceIte] at hs_out ⊢; omega
    · unfold vecStepLiveMp allocLiveMp reallocLiveMp
      by_cases hc0 : oldCap = 0
      · subst hc0; rw [href_0] at hmp_eq
        by_cases h2 : nc < MMAP_THRESHOLD
        · have : freePhysRefund nc = 0 := by unfold freePhysRefund; simp [h2]
          simp only [↓reduceIte, h2]; omega
        · simp only [↓reduceIte, h2]; omega
      · simp only [hc0, ↓reduceIte]; omega
    · unfold vecStepLiveMc allocLiveMc reallocLiveMc reallocDmc
      by_cases hc0 : oldCap = 0
      · subst hc0
        have h0_not : ¬ MMAP_THRESHOLD ≤ 0 := by decide
        simp only [h0_not, ↓reduceIte] at hmc_eq
        by_cases h2 : nc < MMAP_THRESHOLD
        · have hnc_not : ¬ MMAP_THRESHOLD ≤ nc := by omega
          simp only [↓reduceIte, h2, hnc_not]; omega
        · have hnc_ge : MMAP_THRESHOLD ≤ nc := by omega
          simp only [↓reduceIte, h2, hnc_ge]; omega
      · by_cases hm_o : MMAP_THRESHOLD ≤ oldCap <;> by_cases hm_nc : MMAP_THRESHOLD ≤ nc
        · simp only [hc0, hm_o, hm_nc, ↓reduceIte] at hmc_eq ⊢; omega
        · exfalso; omega
        · simp only [hc0, hm_o, hm_nc, ↓reduceIte] at hmc_eq ⊢; omega
        · simp only [hc0, hm_o, hm_nc, ↓reduceIte] at hmc_eq ⊢; omega
    · unfold vecStepLiveMp vecStepRemMp allocLiveMp allocRemMp reallocLiveMp reallocRemMp
      by_cases hc0 : oldCap = 0
      · simp only [hc0, ↓reduceIte]; split <;> omega
      · simp only [hc0, ↓reduceIte]; omega
    · unfold vecStepLiveMc vecStepRemMc allocLiveMc allocRemMc reallocLiveMc reallocRemMc reallocDmc
      by_cases hc0 : oldCap = 0
      · simp only [hc0, ↓reduceIte]; split <;> omega
      · by_cases hm_o : MMAP_THRESHOLD ≤ oldCap <;> by_cases hm_nc : MMAP_THRESHOLD ≤ nc <;>
          simp only [hc0, hm_o, hm_nc, ↓reduceIte] <;> omega
  · have hbud : BytesMergeDeserBudgetOk oldCap len paFloor saFloor
        totalW totalCnt totalSlack liveMp remMp liveMc remMc := by
      refine ⟨hlen_cap, hpa, hsa, fun _ _ hm_len => ?_, fun hlt' => absurd hlt' hlt⟩
      simp only [hm_len, ↓reduceIte] at href_len
      exact ⟨by omega, by omega⟩
    simp only [hlt, ↓reduceIte]
    exact ⟨hbud, hold_max, fun hm_o => by have := hold_ub hm_o; omega,
      hw_sum, hc_sum, hs_sum, hmp_eq, hmc_eq, trivial, trivial⟩

theorem m72_phys_eq : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ 1085440 := by
  unfold VerifiedLibraries.Mallocng.Pure.mallocPhysCost; decide

end LibsignalBinary.Proofs.Protocol.PoolAlloc4e
