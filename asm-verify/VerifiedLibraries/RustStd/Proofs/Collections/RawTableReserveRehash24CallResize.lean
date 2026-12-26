/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallBase
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallInPlace

/-!
# V5 Resize Branch for 24-Byte `RawTable::reserve_rehash` (`bl hash_one`)

Proves blocks `B29`–`B48` of `rawTableReserveRehash24Call_l2` (allocation, `memset`, SIMD full-slot
group scan, `bl hash_one` callback, triangular-probe insertion into the new table, 24-byte bucket
move with source reclamation, header update, and optional old-backing `dealloc`) on ProofLib V5.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections.Rehash24CallV5

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp

/-! ## 1. Pure Helpers for Resize & Probing -/

private theorem sepExists_elim_l {α : Type} {Φ : α → SepProp} {Q R : SepProp}
    (h : ∀ x, Φ x ∗ Q ⊢ R) : (∃ₛ x, Φ x) ∗ Q ⊢ R :=
  sepImp_elim (sepExists_elim fun x => sepImp_intro (h x))

private theorem h2Tag_eq_ushiftRight57 (h : BitVec 64) :
    BitVec.truncate 8 (h >>> 57) = h2Tag h := by
  rw [← h2Tag_eq_lshr57_trunc8]; rfl

private theorem pow2_four_or_ge8 {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; subst h2; rfl
  · right
    have hk3 : 3 ≤ k := by omega
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
    simpa using this

private theorem dvd8_mul24 (n : Nat) : 8 ∣ 24 * n := ⟨3 * n, by omega⟩

private theorem probeGroupPos_step_eq (h : BitVec 64) (buckets step : Nat) :
    probeGroupPos h buckets (step + 1) = (probeGroupPos h buckets step + (step + 1) * 8) % buckets := by
  unfold probeGroupPos
  rw [Nat.mod_add_mod]
  congr 1
  have h1 : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + (step + 1) * 8 := by
    have hmul : 4 * (step + 1) * (step + 2) = 4 * (step + 1) * step + 4 * (step + 1) * 2 :=
      Nat.mul_add _ _ _
    have hcomm : 4 * (step + 1) * step = 4 * step * (step + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (step + 1) step, ← Nat.mul_assoc]
    omega
  rw [show step + 1 + 1 = step + 2 by omega, h1, Nat.add_assoc]

private theorem probeGroupPos_zero_eq (h : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    h &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0) := by
  unfold probeGroupPos
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat h (by omega), BitVec.toNat_ofNat]
  have h2k : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k)]

private theorem word64OfBytesLE_take8_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  unfold leWord64
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  simp only [Nat.zero_add, List.getD, List.getElem?_take, List.getElem?_drop]
  simp only [show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide,
    show (2 : Nat) < 8 by decide, show (3 : Nat) < 8 by decide,
    show (4 : Nat) < 8 by decide, show (5 : Nat) < 8 by decide,
    show (6 : Nat) < 8 by decide, show (7 : Nat) < 8 by decide,
    ↓reduceIte, Nat.add_zero]

private theorem mirrorCtrlBytes_getElem_primary {buckets idx : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) (hidx : idx < buckets) :
    (mirrorCtrlBytes buckets primary)[idx]'(by rw [mirrorCtrlBytes_length hp hb]; omega) =
      primary[idx]'(by omega) := by
  subst hp
  have h : (mirrorCtrlBytes primary.length primary)[idx + 0]'(by
      rw [mirrorCtrlBytes_length rfl hb]; omega) = groupLaneByte primary idx 0 :=
    mirrorCtrlBytes_getElem_groupLaneByte hb (by omega) (by omega)
  simp only [Nat.add_zero] at h
  rw [h]
  rcases hb with h4 | h8
  · rw [groupLaneByte_of_four_bucket h4 (by omega)]
    simp [Nat.mod_eq_of_lt (show idx < 4 by omega)]
  · rw [groupLaneByte_of_ge_eight h8]
    simp [Nat.mod_eq_of_lt (show idx < primary.length by omega)]

private theorem tableAllocBytes_24_eq (buckets : Nat) :
    tableAllocBytes 24 8 buckets = 24 * buckets + buckets + 8 := by
  unfold tableAllocBytes GROUP_WIDTH
  rw [tableCtrlOffset_of_dvd (by change 8 ∣ 24 * buckets; exact dvd8_mul24 buckets)]

/-- If `oldEntries.take scanned` already contains all full entries of `oldEntries`, then every
    slot `i ∈ [scanned, oldEntries.length)` is non-full. -/
private theorem remaining_slots_not_full {K V : Type} {oldEntries : List (BucketEntry K V)}
    {scanned : Nat} (hle : scanned ≤ oldEntries.length)
    (heq : (oldEntries.take scanned).countP BucketEntry.isFull =
      oldEntries.countP BucketEntry.isFull) :
    ∀ i : Nat, scanned ≤ i → i < oldEntries.length →
      (oldEntries[i]?.map BucketEntry.isFull).getD false = false := by
  have hdrop0 : (oldEntries.drop scanned).countP BucketEntry.isFull = 0 := by
    have hsp := congrArg (List.countP BucketEntry.isFull) (List.take_append_drop scanned oldEntries)
    rw [List.countP_append] at hsp
    omega
  intro i hi1 hi2
  rw [List.getElem?_eq_getElem hi2, Option.map_some, Option.getD_some]
  have hmem : oldEntries[i]'hi2 ∈ oldEntries.drop scanned := by
    have hlenD : i - scanned < (oldEntries.drop scanned).length := by rw [List.length_drop]; omega
    have hget : (oldEntries.drop scanned)[i - scanned]'hlenD = oldEntries[i]'hi2 := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hget]
    exact List.getElem_mem hlenD
  cases hf : (oldEntries[i]'hi2).isFull with
  | false => rfl
  | true => exact False.elim (List.countP_eq_zero.mp hdrop0 _ hmem hf)

/-- When `rem = oldEntries.countP isFull - (oldEntries.take scanned).countP isFull > 0`, there
    exists a full slot at index `≥ scanned`. -/
private theorem exists_full_ge_of_rem_pos {K V : Type} {oldEntries : List (BucketEntry K V)}
    {scanned : Nat} (hle : scanned ≤ oldEntries.length)
    (hlt : (oldEntries.take scanned).countP BucketEntry.isFull <
      oldEntries.countP BucketEntry.isFull) :
    ∃ i : Nat, ∃ hlt' : i < oldEntries.length, scanned ≤ i ∧ (oldEntries[i]'hlt').isFull = true := by
  have hdropPos : 0 < (oldEntries.drop scanned).countP BucketEntry.isFull := by
    have hsp := congrArg (List.countP BucketEntry.isFull) (List.take_append_drop scanned oldEntries)
    rw [List.countP_append] at hsp
    omega
  have hne : (oldEntries.drop scanned).countP BucketEntry.isFull ≠ 0 := by omega
  have hex : ∃ x ∈ oldEntries.drop scanned, x.isFull = true := by
    apply Classical.byContradiction; intro hno
    exact hne (List.countP_eq_zero.mpr fun x hx => by
      cases hf : x.isFull with
      | false => simp
      | true => exact False.elim (hno ⟨x, hx, hf⟩))
  obtain ⟨x, hxmem, hxfull⟩ := hex
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxmem
  rw [List.length_drop] at hj
  refine ⟨scanned + j, by omega, by omega, ?_⟩
  simpa [List.getElem_drop] using hxfull

/-- Under `ResizeScanInv`, every hash `h` has a first triangular probe step hitting a special
    (empty) slot in `newSt`. -/
private theorem resize_first_special_group {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned newK : Nat} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hlen : newSt.entries.length = 2 ^ newK) (h : BitVec 64) :
    ∃ (tStep tLane : Nat), tStep < 2 ^ newK ∧ tLane < 8 ∧
      groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) tStep) ≠ 0#8 ∧
      (∀ s : Nat, s < tStep →
        groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) s) = 0#8) ∧
      (∀ s l : Nat, s < tStep → l < 8 →
        newSt.laneByte hash (probeGroupPos h (2 ^ newK) s) l ≠ TAG_EMPTY) := by
  obtain ⟨tStep, _, htLt, ⟨tLane, htLaneLt, htBit⟩, htPrev⟩ :=
    SwissTableState.Inv_first_special_group hinv.1 hinv.2.1 h
  rw [hlen] at htLt htBit htPrev
  have htFound : groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) tStep) ≠ 0#8 := by
    intro h0
    have hb := congrArg (fun b : BitVec 8 => b.getLsbD tLane) h0
    simp only [groupSpecialMask, packMask8_getLsbD _ htLaneLt, BitVec.getLsbD_zero] at hb
    change (newSt.laneByte hash (probeGroupPos h (2 ^ newK) tStep) tLane).getLsbD 7 = false at hb
    rw [htBit] at hb; cases hb
  have htMiss : ∀ s : Nat, s < tStep →
      groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) s) = 0#8 := by
    intro s hs
    apply BitVec.eq_of_getLsbD_eq; intro l hl
    simp only [groupSpecialMask, packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
    exact htPrev s l hs hl
  refine ⟨tStep, tLane, htLt, htLaneLt, htFound, htMiss, fun s l hs hl heq => ?_⟩
  have h0 := htPrev s l hs hl
  rw [heq] at h0; exact absurd h0 (by decide)

/-- When `newSt.entries` has `k = 2` and `newSt.growthLeft > 0`, `lowestSetBit8 (groupSpecialMask ... 0)`
    is `< 4` and points to an `.empty` (special) slot. -/
private theorem resize_four_fallback {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned : Nat} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hlen : newSt.entries.length = 4) (hglPos : 0 < newSt.growthLeft) :
    let idx := lowestSetBit8 (groupSpecialMask hash newSt.entries 0)
    ∃ hlt : idx < 4, (newSt.entries[idx]'(by omega)).isSpecial = true := by
  have hdel0 := hinv.2.2.2.2.2.2.1
  have hgl := hinv.2.2.2.2.2.2.2.1
  have hitemsCnt := SwissTableState.Inv_items_eq_countP_full hinv.1
  have hfullLt : newSt.entries.countP BucketEntry.isFull < 4 := by
    change newSt.growthLeft = bucketToGrowthLeft newSt.entries.length - newSt.items at hgl
    rw [hlen] at hgl
    have : bucketToGrowthLeft 4 = 3 := by decide
    omega
  have hex4 : ∃ j : Nat, ∃ hj : j < 4, isSpecialTag ((newSt.entries[j]'(by omega)).ctrlByte hash) = true := by
    apply Classical.byContradiction; intro hno
    have hallFull : ∀ e ∈ newSt.entries, e.isFull = true := by
      intro e hmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      cases he : newSt.entries[j]'hj with
      | full _ _ => rfl
      | empty => exact False.elim (hno ⟨j, by omega, by simp [he, BucketEntry.ctrlByte, TAG_EMPTY, isSpecialTag]⟩)
      | deleted => exact False.elim (List.countP_eq_zero.mp hdel0 .deleted (he ▸ hmem) rfl)
    have := List.countP_eq_length.mpr hallFull
    omega
  obtain ⟨j0, hj0, hsp0⟩ := hex4
  have hbit0 : (groupSpecialMask hash newSt.entries 0).getLsbD j0 = true := by
    unfold groupSpecialMask
    rw [packMask8_getLsbD _ (by omega)]
    have hlane : groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte hash)) 0 j0 =
        (newSt.entries[j0]'(by omega)).ctrlByte hash := by
      rw [groupLaneByte_of_four_bucket (by simp [hlen]) (by omega), List.getElem_map]
      simp [Nat.mod_eq_of_lt hj0]
    simpa [hlane, isSpecialTag] using hsp0
  have hne0 : groupSpecialMask hash newSt.entries 0 ≠ 0#8 := by
    intro h0; rw [h0] at hbit0; simp at hbit0
  obtain ⟨hlt8, hbit, hmin⟩ := lowestSetBit8_spec hne0
  have hle : lowestSetBit8 (groupSpecialMask hash newSt.entries 0) ≤ j0 := by
    apply Classical.byContradiction; intro hgt
    have hf := hmin j0 (by omega)
    rw [hbit0] at hf; cases hf
  have hlt4 : lowestSetBit8 (groupSpecialMask hash newSt.entries 0) < 4 := by omega
  have hbit' : (packMask8 (fun l => (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte hash)) 0 l).getLsbD 7)).getLsbD
      (lowestSetBit8 (groupSpecialMask hash newSt.entries 0)) = true := hbit
  rw [packMask8_getLsbD _ hlt8] at hbit'
  have hlane : groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte hash)) 0
      (lowestSetBit8 (groupSpecialMask hash newSt.entries 0)) =
      (newSt.entries[lowestSetBit8 (groupSpecialMask hash newSt.entries 0)]'(by omega)).ctrlByte hash := by
    rw [groupLaneByte_of_four_bucket (by simp [hlen]) (by omega), List.getElem_map]
    simp [Nat.mod_eq_of_lt hlt4]
  rw [hlane] at hbit'
  refine ⟨hlt4, ?_⟩
  cases he : newSt.entries[lowestSetBit8 (groupSpecialMask hash newSt.entries 0)]'(by omega) with
  | empty => rfl
  | deleted => rfl
  | full k v =>
      rw [he] at hbit'
      exact absurd hbit' (by unfold BucketEntry.ctrlByte h2Tag; simp [BitVec.truncate])

/-! ## 2. Header Update, Old-Backing Dealloc, & Exit (`B46 → B47/B48 → B26 → B50`) -/

/-- `B46 → (oldMask == 0 ? B26 : B47 → B48 [bl dealloc] → B26) → B50`:
    writes `(newCtrl, newMask, newFullCap - items)` into the `RawTable` header, frees the old
    backing allocation when `oldSt.entries ≠ []`, reclaims the 32-byte alloca, and returns `-1`. -/
theorem rt24_b46_finish {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    {tablePtr newCtrl oldCtrl : BitVec 64}
    {oldHdr : RawTableHdr}
    {oldSt newSt : SwissTableState K V} {newK : Nat} {b1 : B}
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hnewLen : newSt.entries.length = 2 ^ newK)
    (hnewInv : newSt.Inv hash)
    (hnewItems : newSt.items = oldSt.items)
    (hnewGl : newSt.growthLeft = bucketToGrowthLeft (2 ^ newK) - oldSt.items)
    (hnewVa : allocOps.ValidAlloc (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK))
      (tableAllocBytes 24 8 (2 ^ newK)))
    (hnewCtrlEq : newCtrl = (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) + BitVec.ofNat 64 (24 * 2 ^ newK))
    (htbl_ne0 : tablePtr ≠ 0#64) (htbl_align : tablePtr.toNat % 8 = 0)
    (htbl_bound : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (holdItems : oldHdr.items.toNat = oldSt.items)
    (_holdInv : oldSt.Inv hash)
    (holdEmptyMask : oldSt.entries.isEmpty = true → oldHdr.bucketMask = 0#64)
    (holdNonEmpty : oldSt.entries ≠ [] →
      ∃ oldK : Nat, 2 ≤ oldK ∧ oldK ≤ 30 ∧ oldSt.entries.length = 2 ^ oldK ∧
        oldHdr.bucketMask = BitVec.ofNat 64 (2 ^ oldK - 1) ∧
        allocOps.ValidAlloc (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK))
          (tableAllocBytes 24 8 (2 ^ oldK)) ∧
        allocOps.CanDealloc b1 (tableAllocBytes 24 8 (2 ^ oldK)))
    {R : SepProp}
    (hPost : (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr newSt ∗
      allocOps.Pool (if oldSt.entries.isEmpty then b1
        else allocOps.afterDealloc b1 (tableAllocBytes 24 8 oldSt.buckets)) ∗
      HasherEnv ∗ R) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))) ∗
     ptsToU64 (ab 0 + 8#64) .full tablePtr ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items) ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
     rawTableHdrOwn tablePtr .full oldHdr ∗
     allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
     SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
     ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗
     (if oldSt.entries.isEmpty then emp
      else allocOps.Block (oldCtrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
            (tableAllocBytes 24 8 oldSt.entries.length) ∗
           |==> ptsToUninit (oldCtrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
            (tableAllocBytes 24 8 oldSt.entries.length)) ∗
     allocOps.Pool b1 ∗ HasherEnv ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 46
        [.int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 oldHdr.bucketMask,
         .int .w64 newCtrl,
         .int .w64 oldCtrl] := by
  have hnewNe : newSt.entries ≠ [] := by
    intro h; rw [h] at hnewLen; simp at hnewLen; have := Nat.two_pow_pos newK; omega
  have hnewItemsLe : oldSt.items ≤ bucketToGrowthLeft (2 ^ newK) := by
    rcases hnewInv with ⟨hnil, _, _⟩ | ⟨k', _, _, hlen', _, hsum, _, _⟩
    · exact False.elim (hnewNe hnil)
    · have hkEq : 2 ^ k' = 2 ^ newK := by omega
      rw [hkEq, hnewItems] at hsum; omega
  have hnewGlBv : BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)) - BitVec.ofNat 64 oldSt.items =
      BitVec.ofNat 64 newSt.growthLeft := by
    have hsum : newSt.growthLeft + oldSt.items = bucketToGrowthLeft (2 ^ newK) := by omega
    rw [← hsum, BitVec.ofNat_add]; bv_omega
  have hnewPowLe : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hnewK30
  have hnewGlLt : newSt.growthLeft < 2 ^ 64 := by
    have := bucketToGrowthLeft_lt_pow2 hnewK2; omega
  let newHdr : RawTableHdr :=
    { ctrl := newCtrl
      bucketMask := BitVec.ofNat 64 (2 ^ newK - 1)
      growthLeft := BitVec.ofNat 64 newSt.growthLeft
      items := oldHdr.items }
  have hpackNew :
      (ptsToU64 tablePtr .full newCtrl ∗
       ptsToU64 (tablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ newK - 1)) ∗
       ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 newSt.growthLeft) ∗
       ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
       allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash)))) ⊢
      RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr newSt := by
    unfold RawTableAt RawTableBackingAt rawTableHdrOwn
    have hisEmp : newSt.entries.isEmpty = false := by
      cases he : newSt.entries <;> simp [he] at hnewNe ⊢
    rw [hisEmp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ newHdr)
    have hglNat : newHdr.growthLeft.toNat = newSt.growthLeft := by
      dsimp only [newHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewGlLt]
    refine pure_sepConj_intro_left ⟨htbl_ne0, htbl_align, htbl_bound, hglNat,
      by dsimp [newHdr]; omega, hnewInv⟩ ?_
    rw [hnewLen]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 tablePtr .full newHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full newHdr.bucketMask ∗
       ptsToU64 (tablePtr + 16#64) .full newHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full newHdr.items) ∗
      (allocOps.Block (newHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
       SwissBucketsBelowAt 24 entryRep newHdr.ctrl newSt.entries ∗
       ptsTo newHdr.ctrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))))) ?_
    refine sepConj_mono_right _ ?_
    exact pure_sepConj_intro_left ⟨rfl, hnewVa, hnewCtrlEq⟩ Entails.rfl
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
  unfold rawTableHdrOwn
  prog_enter
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  rw [hnewGlBv]
  by_cases hempty : oldSt.entries.isEmpty = true
  · have hmask0 : oldHdr.bucketMask = 0#64 := holdEmptyMask hempty
    rw [hmask0, ite_eq_left (by decide : (0#64 == 0#64) = true), hempty]
    simp only [↓reduceIte, emp_sepConj]
    have hpt1 : ptsTo tablePtr .full (leBytes64 newCtrl) = ptsToU64 tablePtr .full newCtrl := rfl
    have hpt2 : ptsTo (tablePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) =
        ptsToU64 (tablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ newK - 1)) := rfl
    have hpt3 : ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newSt.growthLeft)) =
        ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 newSt.growthLeft) := rfl
    rw [hpt1, hpt2, hpt3]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))) ∗
      ptsToU64 (ab 0 + 8#64) .full tablePtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items) ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
      ((ptsToU64 tablePtr .full newCtrl ∗
        ptsToU64 (tablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ newK - 1)) ∗
        ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 newSt.growthLeft) ∗
        ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
        allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
        SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
       allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
    refine rt24_b26_exit
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))))
      (ptsToU64 (ab 0 + 8#64) .full tablePtr)
      (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items))
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpackNew) ?_
    simpa [hempty] using hPost
  · have hneOld : oldSt.entries ≠ [] := by
      intro h; simp [h] at hempty
    obtain ⟨oldK, holdK2, holdK30, holdLen, holdMask, holdVa, holdCanDealloc⟩ := holdNonEmpty hneOld
    have hold2kLe : 2 ^ oldK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) holdK30
    have holdMaskNe0 : (oldHdr.bucketMask == 0#64) ≠ true := by
      rw [holdMask]; intro h
      have hto := congrArg BitVec.toNat (beq_iff_eq.mp h)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ oldK - 1 < 2 ^ 64)] at hto
      have : 4 ≤ 2 ^ oldK := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) holdK2; simpa using this
      omega
    rw [ite_eq_right holdMaskNe0]
    have hemptyFalse : oldSt.entries.isEmpty = false := by
      cases he : oldSt.entries <;> simp [he] at hneOld ⊢
    rw [hemptyFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step `B47 → B48`: compute `24 * 2^oldK` and `oldReq = tableAllocBytes 24 8 (2^oldK) ≠ 0`.
    rw [holdMask]
    prog_steps_block
    have hmul24 : ((BitVec.ofNat 64 (2 ^ oldK - 1) + 1#64 +
        ((BitVec.ofNat 64 (2 ^ oldK - 1) + 1#64) <<< 1)) <<< 3) =
        BitVec.ofNat 64 (24 * 2 ^ oldK) := by
      have h4 : 4 ≤ 2 ^ oldK := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) holdK2; simpa using this
      have hadd1 : BitVec.ofNat 64 (2 ^ oldK - 1) + 1#64 = BitVec.ofNat 64 (2 ^ oldK) := by
        have : 2 ^ oldK - 1 + 1 = 2 ^ oldK := by omega
        rw [← this, BitVec.ofNat_add]; rfl
      rw [hadd1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ oldK < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have h1 : 2 ^ oldK * 2 ^ 1 < 2 ^ 64 := by omega
      have h2 : (2 ^ oldK + 2 ^ oldK * 2 ^ 1) % 2 ^ 64 = 3 * 2 ^ oldK := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [Nat.mod_eq_of_lt h1, h2,
        Nat.mod_eq_of_lt (by omega : 3 * 2 ^ oldK * 2 ^ 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 24 * 2 ^ oldK < 2 ^ 64)]
      omega
    have hreqEq : BitVec.ofNat 64 (2 ^ oldK - 1) + BitVec.ofNat 64 (24 * 2 ^ oldK) + 9#64 =
        BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ oldK)) := by
      have h4 : 4 ≤ 2 ^ oldK := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) holdK2; simpa using this
      rw [tableAllocBytes_24_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ oldK - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 24 * 2 ^ oldK < 2 ^ 64)]
      have hsum1 : (2 ^ oldK - 1 + 24 * 2 ^ oldK) % 2 ^ 64 = 2 ^ oldK - 1 + 24 * 2 ^ oldK :=
        Nat.mod_eq_of_lt (by omega)
      rw [hsum1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmul24, hreqEq]
    have hreqNe0 : (BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ oldK)) == 0#64) ≠ true := by
      rw [tableAllocBytes_24_eq]; intro h
      have hto := congrArg BitVec.toNat (beq_iff_eq.mp h)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 * 2 ^ oldK + 2 ^ oldK + 8 < 2 ^ 64)] at hto
      omega
    rw [ite_eq_right hreqNe0]
    prog_steps_block
    -- Call `bl dealloc(oldCtrl - 24 * 2^oldK, oldReq, 8)`!
    rw [holdLen]
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> ptsToUninit (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK))) ∗
      (allocOps.Block (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK)) ∗
       allocOps.Pool b1 ∗
       ptsTo tablePtr .full (leBytes64 newCtrl) ∗
       ptsTo (tablePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) ∗
       ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newSt.growthLeft)) ∗
       ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
       ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))) ∗
       ptsToU64 (ab 0 + 8#64) .full tablePtr ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items) ∗
       ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
       allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗
       HasherEnv ∗ R)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_)
      (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch rt24Prog ext cfg ab onExit _ _ _ _ _ _).elim_bupd
    prog_ext_call! (hExt.dealloc b1 (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK))
      (tableAllocBytes 24 8 (2 ^ oldK)) holdVa holdCanDealloc) => _
    have hpt1 : ptsTo tablePtr .full (leBytes64 newCtrl) = ptsToU64 tablePtr .full newCtrl := rfl
    have hpt2 : ptsTo (tablePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) =
        ptsToU64 (tablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ newK - 1)) := rfl
    have hpt3 : ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newSt.growthLeft)) =
        ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 newSt.growthLeft) := rfl
    rw [hpt1, hpt2, hpt3]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))) ∗
      ptsToU64 (ab 0 + 8#64) .full tablePtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items) ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
      ((ptsToU64 tablePtr .full newCtrl ∗
        ptsToU64 (tablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ newK - 1)) ∗
        ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 newSt.growthLeft) ∗
        ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
        allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
        SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
       allocOps.Pool (allocOps.afterDealloc b1 (tableAllocBytes 24 8 (2 ^ oldK))) ∗
       HasherEnv ∗ R)) ?_
    refine rt24_b26_exit
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))))
      (ptsToU64 (ab 0 + 8#64) .full tablePtr)
      (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items))
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _)
      (by unfold ptsToU64; rw [← leBytes64_len _]; exact ptsTo_uninit_of_full _ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpackNew) ?_
    have hbuckEq : oldSt.buckets = 2 ^ oldK := holdLen
    simpa [hemptyFalse, hbuckEq] using hPost

/-! ## 3. Triangular Probe (`B42/B43`) & Special-Slot Resolution (`B38/B44 → B39`) -/

/-- `B42 → B38 | B43 → B42`: triangular probing in `newCtrl` from step `s` until `targetStep`. -/
theorem rt24_b42_probe {K V : Type} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {hash : K → BitVec 64} {newK : Nat} (hk2 : 2 ≤ newK) (hk30 : newK ≤ 30)
    {newEntries : List (BucketEntry K V)} (hlen : newEntries.length = 2 ^ newK)
    {h oldMask oldIdx newCtrl oldCtrl grpPtr mask64 base rem : BitVec 64} {R : SepProp}
    {targetStep : Nat} (htargetPos : 1 ≤ targetStep) (htargetLt : targetStep < 2 ^ newK)
    (hFound : groupSpecialMask hash newEntries (probeGroupPos h (2 ^ newK) targetStep) ≠ 0#8)
    (hMiss : ∀ s : Nat, s < targetStep →
      groupSpecialMask hash newEntries (probeGroupPos h (2 ^ newK) s) = 0#8)
    (hB38 : (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 38
        [.int .w64 h, .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) targetStep)),
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
         .int .w64 oldIdx, .int .w64 newCtrl, .int .w64 oldCtrl,
         .int .w64 grpPtr, .int .w64 mask64, .int .w64 base, .int .w64 rem,
         .int .w64 (expandByteMask (groupSpecialMask hash newEntries (probeGroupPos h (2 ^ newK) targetStep)))]) :
    ∀ s : Nat, s < targetStep →
      (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 42
          [.int .w64 h, .int .w64 (BitVec.ofNat 64 ((s + 1) * 8)),
           .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) s)),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 oldIdx, .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 grpPtr, .int .w64 mask64, .int .w64 base, .int .w64 rem] := by
  have h2k_le : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hctrlLen : (mirrorCtrlBytes (2 ^ newK) (newEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ newK + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_four_or_ge8 hk2)
  let Inv : Nat → List Val → SepProp := fun remSteps args =>
    ∃ₛ s : Nat,
      ⌜s < targetStep ∧ targetStep - s = remSteps ∧
        args = [.int .w64 h, .int .w64 (BitVec.ofNat 64 ((s + 1) * 8)),
                .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
                .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) s)),
                .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
                .int .w64 oldIdx, .int .w64 newCtrl, .int .w64 oldCtrl,
                .int .w64 grpPtr, .int .w64 mask64, .int .w64 base, .int .w64 rem]⌝ ∗
      ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newEntries.map (BucketEntry.ctrlByte hash))) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 42 Inv
    (fun remSteps _ ih => by
      refine sepExists_elim fun s => pure_sepConj_elim_left fun ⟨hsLt, hrem, hargs⟩ => ?_
      subst hargs
      have hposNext : (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) s) + BitVec.ofNat 64 ((s + 1) * 8)) &&&
          BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) (s + 1)) := by
        rw [← BitVec.ofNat_add]
        apply BitVec.eq_of_toNat_eq
        rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have hsum_lt : probeGroupPos h (2 ^ newK) s + (s + 1) * 8 < 2 ^ 64 := by
          have : probeGroupPos h (2 ^ newK) s < 2 ^ newK := by
            unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
          omega
        rw [Nat.mod_eq_of_lt hsum_lt, ← probeGroupPos_step_eq,
          Nat.mod_eq_of_lt (by unfold probeGroupPos; have := Nat.mod_lt (h.toNat + 4 * (s + 1) * (s + 1 + 1)) (Nat.two_pow_pos newK); omega)]
      have hposNextLt : probeGroupPos h (2 ^ newK) (s + 1) < 2 ^ newK := by
        unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
      prog_enter
      prog_steps_block
      rw [hposNext]
      prog_steps_block
      rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
        cmltZero8b_mirrorCtrlBytes hk2 hlen hposNextLt]
      by_cases hhit : s + 1 = targetStep
      · subst hhit
        have hne : (expandByteMask (groupSpecialMask hash newEntries
            (probeGroupPos h (2 ^ newK) (s + 1))) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hz; exact hFound ((expandByteMask_eq_zero_iff _).mp hz)
        rw [ite_eq_left hne]
        exact hB38
      · have hzero : (expandByteMask (groupSpecialMask hash newEntries
            (probeGroupPos h (2 ^ newK) (s + 1))) != 0#64) ≠ true := by
          intro hne
          exact absurd ((expandByteMask_eq_zero_iff _).mpr (hMiss (s + 1) (by omega))) (bne_iff_ne.mp hne)
        rw [ite_eq_right hzero]
        prog_steps_block
        rw [show BitVec.ofNat 64 ((s + 1) * 8) + 8#64 = BitVec.ofNat 64 ((s + 1 + 1) * 8) by
          rw [show (s + 1 + 1) * 8 = (s + 1) * 8 + 8 by omega, BitVec.ofNat_add]]
        refine Entails.trans ?_ (ih (targetStep - (s + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (s + 1))
        exact pure_sepConj_intro_left ⟨by omega, rfl, rfl⟩ Entails.rfl
    )
  intro s hs
  refine Entails.trans ?_ (hLoop (targetStep - s) _)
  refine Entails.trans ?_ (sepExists_intro _ s)
  exact pure_sepConj_intro_left ⟨hs, rfl, rfl⟩ Entails.rfl

/-- `B38 → B39 | B44 → B39`: extracts the lowest special lane from `m8`, verifies via `ldrsb`+`tbz`
    (with `k = 2` group-0 fallback `B44`), and enters `B39` with an empty target slot `newIdx`. -/
theorem rt24_b38_resolve {K V : Type} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {hash : K → BitVec 64} {oldEntries : List (BucketEntry K V)} {scanned newK : Nat}
    {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hk2 : 2 ≤ newK) (hk30 : newK ≤ 30) (hlen : newSt.entries.length = 2 ^ newK)
    (hglPos : 0 < newSt.growthLeft)
    {h oldMask oldIdx newCtrl oldCtrl grpPtr mask64 base rem : BitVec 64}
    {tStep : Nat} (htStepLt : tStep < 2 ^ newK)
    (htFound : groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) tStep) ≠ 0#8)
    {R : SepProp}
    (hB39 : ∀ (newIdx : Nat) (hnewLt : newIdx < 2 ^ newK),
      (newSt.entries[newIdx]'(by omega)).isSpecial = true →
      (newK = 2 ∨ ∃ lane : Nat, lane < 8 ∧
        (probeGroupPos h (2 ^ newK) tStep + lane) % 2 ^ newK = newIdx) →
      (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 39
          [.int .w64 h, .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 newIdx),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 oldIdx, .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 grpPtr, .int .w64 mask64, .int .w64 base, .int .w64 rem]) :
    (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 38
        [.int .w64 h, .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) tStep)),
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
         .int .w64 oldIdx, .int .w64 newCtrl, .int .w64 oldCtrl,
         .int .w64 grpPtr, .int .w64 mask64, .int .w64 base, .int .w64 rem,
         .int .w64 (expandByteMask (groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) tStep)))] := by
  have h2k_le : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hctrlLen : (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))).length = 2 ^ newK + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_four_or_ge8 hk2)
  let m8 := groupSpecialMask hash newSt.entries (probeGroupPos h (2 ^ newK) tStep)
  obtain ⟨hlaneLt, hbitLowest, _⟩ := lowestSetBit8_spec htFound
  let newIdx := (probeGroupPos h (2 ^ newK) tStep + lowestSetBit8 m8) % 2 ^ newK
  have hnewLt : newIdx < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
  have hposLt : probeGroupPos h (2 ^ newK) tStep < 2 ^ newK := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
  have hnewIdxEq : (BitVec.ofNat 64 (probeGroupPos h (2 ^ newK) tStep) +
      BitVec.ofNat 64 (lowestSetBit8 m8)) &&& BitVec.ofNat 64 (2 ^ newK - 1) =
      BitVec.ofNat 64 newIdx := by
    rw [← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hsumLt : probeGroupPos h (2 ^ newK) tStep + lowestSetBit8 m8 < 2 ^ 64 := by
      dsimp only [m8]; omega
    have hnewLt64 : newIdx < 2 ^ 64 := Nat.lt_trans hnewLt (by omega)
    rw [Nat.mod_eq_of_lt hsumLt, Nat.mod_eq_of_lt hnewLt64]
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB39 ⊢
  prog_enter
  prog_steps_block
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandByteMask_shr3, hnewIdxEq]
  prog_steps_block
  have hget : (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash)))[newIdx]'(by omega) =
      (newSt.entries[newIdx]'(by omega)).ctrlByte hash := by
    rw [mirrorCtrlBytes_getElem_primary (by simp [hlen]) (pow2_four_or_ge8 hk2) hnewLt, List.getElem_map]
  rw [hget, sext8_zext64_msb31_eq_not_isSpecial]
  cases hsp : isSpecialTag ((newSt.entries[newIdx]'(by omega)).ctrlByte hash)
  · -- `B44`: non-special primary slot -> only possible when `newK = 2` (hit padding lane)!
    rw [ite_eq_left (by simp)]
    have hkEq2 : newK = 2 := by
      apply Classical.byContradiction; intro hne2
      have hge8 : 8 ≤ 2 ^ newK := by
        have hk3 : 3 ≤ newK := by omega
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
        simpa using this
      have hbit : (packMask8 (fun l => (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte hash))
          (probeGroupPos h (2 ^ newK) tStep) l).getLsbD 7)).getLsbD (lowestSetBit8 m8) = true := hbitLowest
      rw [packMask8_getLsbD _ hlaneLt,
        groupLaneByte_of_ge_eight (by simp [hlen]; exact hge8), List.getElem_map] at hbit
      have hidxEq : (probeGroupPos h (2 ^ newK) tStep + lowestSetBit8 m8) %
          (newSt.entries.map (BucketEntry.ctrlByte hash)).length = newIdx := by
        simp [hlen, newIdx]
      dsimp only [m8] at hidxEq
      have hbit' : ((newSt.entries[newIdx]'(by omega)).ctrlByte hash).getLsbD 7 = true := by
        simpa only [hidxEq] using hbit
      rw [isSpecialTag] at hsp
      rw [hbit'] at hsp; cases hsp
    subst hkEq2
    prog_steps_block
    rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
      cmltZero8b_mirrorCtrlBytes (by decide) hlen (by decide : 0 < 2 ^ 2),
      bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandByteMask_shr3]
    obtain ⟨hfbLt, hfbSpec⟩ := resize_four_fallback hinv hlen hglPos
    exact hB39 (lowestSetBit8 (groupSpecialMask hash newSt.entries 0)) hfbLt hfbSpec (Or.inl rfl)
  · rw [ite_eq_right (by simp)]
    have hspec : (newSt.entries[newIdx]'(by omega)).isSpecial = true := by
      cases he : newSt.entries[newIdx]'(by omega) <;>
        simp [he, BucketEntry.ctrlByte, BucketEntry.isSpecial, isSpecialTag, TAG_EMPTY, TAG_DELETED] at hsp ⊢
    exact hB39 newIdx hnewLt hspec (Or.inr ⟨lowestSetBit8 m8, hlaneLt, rfl⟩)

/-! ## 4. Resize Bucket Insert & 24-Byte Move (`B39 → B35 | B40 → B46`) -/

/-- `B39 → B35 | B40 → B46`: dual-writes `h2Tag (hash key)` at `newIdx` & mirror, moves 24 bytes
    from `oldIdx` to `newIdx` (reclaiming `oldIdx` into `SwissBucketsMovePrefixAt (oldIdx + 1)`),
    clears the lowest set bit in `mask64`, decrements `rem`, and either loops to `B35` or exits
    via `B40 → B46`. -/
private theorem rt24_b39_insert_move {K V : Type}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {newK oldIdxN newIdx remN : Nat}
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hnewLt : newIdx < 2 ^ newK) (hremPos : 1 ≤ remN) (hremLt : remN < 2 ^ 64)
    {newSt : SwissTableState K V} (hlen : newSt.entries.length = 2 ^ newK)
    {key : K} {val : V}
    (hnewEmpty : newSt.entries[newIdx]'(by omega) = .empty)
    {oldMask newCtrl oldCtrl grpPtr base : BitVec 64} {m8 : BitVec 8}
    {R : SepProp}
    (hCont :
      let newEntries' := newSt.entries.set newIdx (.full key val)
      let m8' := (m8 - 1#8) &&& m8
      (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 ∗
       SwissBucketsBelowAt 24 entryRep newCtrl newEntries' ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newEntries'.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (if remN = 1 then
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 46
          [.int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl]
      else
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 35
          [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 grpPtr, .int .w64 (expandHighBitMask m8'),
           .int .w64 base, .int .w64 (BitVec.ofNat 64 (remN - 1))])) :
    (entryRep (swissBucketAddr 24 oldCtrl oldIdxN) key val ∗
     SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
     ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 39
        [.int .w64 (hash key), .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 newIdx),
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
         .int .w64 (BitVec.ofNat 64 oldIdxN), .int .w64 newCtrl, .int .w64 oldCtrl,
         .int .w64 grpPtr, .int .w64 (expandHighBitMask m8),
         .int .w64 base, .int .w64 (BitVec.ofNat 64 remN)] := by
  have h2k_le : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hnewK30
  have hctrlLen : (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))).length = 2 ^ newK + 8 :=
    mirrorCtrlBytes_length (by simp [hlen]) (pow2_four_or_ge8 hnewK2)
  have hmidxLt : mirrorWriteOffset (2 ^ newK) newIdx < 2 ^ newK + 8 := mirrorWriteOffset_lt hnewK30
  -- Focus `newIdx` (`.empty` -> `ptsToUninit 24`) and unpack `hmove` on `oldIdxN`.
  have hnewIdxLen : newIdx < newSt.entries.length := by rw [hlen]; exact hnewLt
  have hfoc := swissBucketsBelowAt_focus 24 entryRep newCtrl newSt.entries hnewIdxLen
  rw [hnewEmpty, SwissBucketAt_empty] at hfoc
  have hunfoc := swissBucketsBelowAt_unfocus 24 entryRep newCtrl newSt.entries hnewIdxLen (.full key val)
  rw [SwissBucketAt_full] at hunfoc
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hCont ⊢
  refine Entails.trans (sepConj_mono (hmove _ key val) (sepConj_mono_left _ hfoc)) ?_
  rw [sepConj_assoc]
  refine sepExists_elim_l fun bs => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbsLen => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (swissBucketAddr 24 oldCtrl oldIdxN) .full bs ∗
    ptsToUninit (swissBucketAddr 24 newCtrl newIdx) 24 ∗
    ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗
    ((∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val) ∗
     SwissBucketsHoleAt 24 entryRep newCtrl newSt.entries newIdx ∗ R)) ?_
  refine Entails.trans (sepConj_mono (ptsTo24_split_16_8 _ bs hbsLen)
    (sepConj_mono_left _ (ptsToUninit24_split_16_8 _))) ?_
  prog_enter
  prog_steps_block
  rw [h2Tag_eq_ushiftRight57, mirror_write_addr24_eq,
    take_append_singleton_drop_eq_set _ (by omega)]
  have hlenSet : ((mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))).set
      newIdx (h2Tag (hash key))).length = 2 ^ newK + 8 := by rw [List.length_set, hctrlLen]
  prog_steps_block
  rw [take_append_singleton_drop_eq_set _ (by omega)]
  have hsetCtrl : ((mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))).set
      newIdx (h2Tag (hash key))).set (mirrorWriteOffset (2 ^ newK) newIdx) (h2Tag (hash key)) =
      mirrorCtrlBytes (2 ^ newK) ((newSt.entries.set newIdx (.full key val)).map (BucketEntry.ctrlByte hash)) := by
    change setCtrl (2 ^ newK) _ newIdx (h2Tag (hash key)) = _
    rw [setCtrl_mirrorCtrlBytes _ hnewK2 hnewK30 (by simp [hlen]) hnewLt, List.map_set]
    rfl
  rw [hsetCtrl, bucketAddr24_madd_sub8]
  -- Step load w64 + pure addr calc for load w128, then load w128 + pure addr calc for store w64!
  prog_steps 3
  rw [bucketAddr24_madd_sub]
  prog_steps 6
  rw [bucketAddr24_madd_sub8]
  have hsrc := ptsTo24_16_8_to_uninit (swissBucketAddr 24 oldCtrl oldIdxN)
    (AsmCore.word128OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 16)
  let mc' := mirrorCtrlBytes (2 ^ newK) ((newSt.entries.set newIdx (.full key val)).map (BucketEntry.ctrlByte hash))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (swissBucketAddr 24 oldCtrl oldIdxN) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
     ptsToU64 (swissBucketAddr 24 oldCtrl oldIdxN + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ∗
    (ptsToUninit (swissBucketAddr 24 newCtrl newIdx) 16 ∗
     ptsToUninit (swissBucketAddr 24 newCtrl newIdx + 16#64) 8 ∗
     (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val) ∗
     SwissBucketsHoleAt 24 entryRep newCtrl newSt.entries newIdx ∗
     ptsTo newCtrl .full mc' ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hsrc) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    ((ProofLib.Core.V5.instElimBupdWpOpsStore
      (progArch arm64V4Arch .erased rt24Prog ext cfg onExit) ext cfg ab onExit
      .w64 _ _ _ _ _).elim_bupd)
  prog_steps 3
  rw [bucketAddr24_madd_sub]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  -- Reassemble `entryRep newDst key val` and unfocus `SwissBucketsBelowAt`!
  have hdst : (ptsTo (swissBucketAddr 24 newCtrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
      ptsToU64 (swissBucketAddr 24 newCtrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ⊢
      entryRep (swissBucketAddr 24 newCtrl newIdx) key val := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (swissBucketAddr 24 newCtrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
       ptsToU64 (swissBucketAddr 24 newCtrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ?_
    refine Entails.trans (sepConj_mono (ptsTo24_join_16_8 _ bs hbsLen)
      (sepForall_elim _ (swissBucketAddr 24 newCtrl newIdx))) ?_
    rw [sepConj_comm]; exact sepImp_elim Entails.rfl
  have hremSub : BitVec.ofNat 64 remN - 1#64 = BitVec.ofNat 64 (remN - 1) := by
    have : remN - 1 + 1 = remN := by omega
    rw [← this, BitVec.ofNat_add]; bv_omega
  have hmaskClr : (expandHighBitMask m8 - 1#64) &&& expandHighBitMask m8 =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
    rw [BitVec.and_comm, expandHighBitMask_and_sub_one]
  rw [hremSub, hmaskClr]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 ∗
    ((ptsTo (swissBucketAddr 24 newCtrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
      ptsToU64 (swissBucketAddr 24 newCtrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ∗
     SwissBucketsHoleAt 24 entryRep newCtrl newSt.entries newIdx) ∗
    ptsTo newCtrl .full mc' ∗ R) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hdst) hunfoc))) ?_
  by_cases hrem1 : remN = 1
  · subst hrem1
    rw [ite_eq_right (by decide : (BitVec.ofNat 64 1 != 1#64) ≠ true)]
    prog_steps_block
    simpa only [↓reduceIte] using hCont
  · have hne1 : (BitVec.ofNat 64 remN != 1#64) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h1
      have hto := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remN < 2 ^ 64)] at hto
      omega
    rw [ite_eq_left hne1]
    simpa only [hrem1, ↓reduceIte] using hCont

/-! ## 5. Group-Skipping Loop (`B36`) & Outer Resize Item Loop (`B35`) -/

/-- `B36 → B36 | B37`: advances `base += 8, grpPtr += 8` across empty/tombstone 8-byte groups in
    `oldCtrl` until hitting a group with `m8 ≠ 0#8` (guaranteed because `remN > 0`). -/
theorem rt24_b36_skip_groups {K V : Type} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {oldK newK : Nat} (holdK2 : 2 ≤ oldK) (holdK30 : oldK ≤ 30)
    {oldEntries : List (BucketEntry K V)} (holdLen : oldEntries.length = 2 ^ oldK)
    {oldMask newCtrl oldCtrl : BitVec 64} {remN : Nat}
    {newSt : SwissTableState K V} {R : SepProp}
    (hB37 : ∀ (base' : Nat) (m8' : BitVec 8),
      base' < 2 ^ oldK → base' % 8 = 0 → m8' ≠ 0#8 →
      GroupMaskAligned oldEntries base' base' m8' →
      ResizeScanInv hash oldEntries base' newSt →
      (SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries base' ∗
       ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 37
          [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
           .int .w64 (expandHighBitMask m8'),
           .int .w64 (BitVec.ofNat 64 base'),
           .int .w64 (BitVec.ofNat 64 remN)]) :
    ∀ (base scanned : Nat),
      base < 2 ^ oldK → base % 8 = 0 →
      GroupMaskAligned oldEntries base scanned 0#8 →
      ResizeScanInv hash oldEntries scanned newSt →
      (oldEntries.take scanned).countP BucketEntry.isFull < oldEntries.countP BucketEntry.isFull →
      (SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned ∗
       ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 36
          [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 (oldCtrl + BitVec.ofNat 64 base),
           .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (BitVec.ofNat 64 remN)] := by
  have hold2kLe : 2 ^ oldK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) holdK30
  have holdCtrlLen : (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ oldK + 8 :=
    mirrorCtrlBytes_length (by simp [holdLen]) (pow2_four_or_ge8 holdK2)
  let Inv : Nat → List Val → SepProp := fun remB args =>
    ∃ₛ base : Nat, ∃ₛ scanned : Nat,
      ⌜base < 2 ^ oldK ∧ base % 8 = 0 ∧ 2 ^ oldK - base = remB ∧
        GroupMaskAligned oldEntries base scanned 0#8 ∧
        ResizeScanInv hash oldEntries scanned newSt ∧
        (oldEntries.take scanned).countP BucketEntry.isFull < oldEntries.countP BucketEntry.isFull ∧
        args = [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
                .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
                .int .w64 newCtrl, .int .w64 oldCtrl,
                .int .w64 (oldCtrl + BitVec.ofNat 64 base),
                .int .w64 (BitVec.ofNat 64 base),
                .int .w64 (BitVec.ofNat 64 remN)]⌝ ∗
      SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned ∗
      ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 36 Inv
    (fun remB _ ih => by
      refine sepExists_elim fun base => sepExists_elim fun scanned =>
        pure_sepConj_elim_left fun ⟨hbaseLt, hbaseMod, hremB, hal, hinv, hremPos, hargs⟩ => ?_
      subst hargs
      have hscanLe : scanned ≤ min (base + 8) oldEntries.length := by
        have := hal.2.1; have := hinv.2.2.1; omega
      have hfinSkip := GroupMaskAligned.finish_group hal
      -- Since `rem > 0`, there is a full slot `≥ scanned`, which MUST be `≥ base + 8`!
      obtain ⟨fi, hfiLt, hfiGe, hfiFull⟩ := exists_full_ge_of_rem_pos (by have := hinv.2.2.1; omega) hremPos
      have hfiGeNext : base + 8 ≤ fi := by
        apply Classical.byContradiction; intro hlt
        have hnf := hfinSkip fi hfiGe (by omega)
        rw [List.getElem?_eq_getElem hfiLt, Option.map_some, Option.getD_some, hfiFull] at hnf
        cases hnf
      have hnextLt : base + 8 < 2 ^ oldK := by omega
      have hge8 : 8 ≤ 2 ^ oldK := by omega
      have h8dvd : 8 ∣ 2 ^ oldK := by
        have hk3 : 3 ≤ oldK := by
          apply Classical.byContradiction; intro hlt
          have hk2eq : oldK = 2 := by omega
          rw [hk2eq] at hge8; omega
        obtain ⟨m, rfl⟩ : ∃ m, oldK = m + 3 := ⟨oldK - 3, by omega⟩
        rw [Nat.pow_add]; exact ⟨2 ^ m, by rw [Nat.mul_comm]⟩
      have hnextLeEnd : base + 8 + 8 ≤ 2 ^ oldK := by omega
      have hinvNext : ResizeScanInv hash oldEntries (base + 8) newSt :=
        hinv.step_skip_range (by have := hal.2.1; omega) (by omega) (fun i h1 h2 => hfinSkip i h1 (by omega))
      have hmoveSkip := swissBucketsMovePrefixAt_skip_range 24 entryRep oldCtrl oldEntries
        (scanned := scanned) (target := base + 8) (by have := hal.2.1; omega) (by omega)
        (fun i h1 h2 => hfinSkip i h1 (by omega))
      have halNext : GroupMaskAligned oldEntries (base + 8) (base + 8)
          (groupFullMask hash oldEntries (base + 8)) :=
        GroupMaskAligned.of_groupFullMask hash (Or.inr (by omega)) (by omega) (fun _ => by omega)
      refine Entails.trans (sepConj_mono_left _ hmoveSkip) ?_
      prog_enter
      prog_steps_block
      have hptrNext : oldCtrl + BitVec.ofNat 64 base + 8#64 = oldCtrl + BitVec.ofNat 64 (base + 8) := by
        rw [BitVec.ofNat_add]; bv_omega
      have hbaseNext : BitVec.ofNat 64 base + 8#64 = BitVec.ofNat 64 (base + 8) := by
        rw [BitVec.ofNat_add]
      rw [hptrNext, hbaseNext, word64OfBytesLE_take8_drop, simd_cmge8b_eq_pure,
        show (9259542123273814144#64 : BitVec 64) = BITMASK_MASK by decide,
        cmgeZero8b_mirrorCtrlBytes_and_bitmask holdK2 holdLen hnextLt]
      let m8' := groupFullMask hash oldEntries (base + 8)
      by_cases hm0 : m8' = 0#8
      · have hzero : (expandHighBitMask m8' == 0#64) = true := by
          rw [hm0]; decide
        rw [ite_eq_left hzero]
        have halNext0 : GroupMaskAligned oldEntries (base + 8) (base + 8) 0#8 := hm0 ▸ halNext
        have hremStill : (oldEntries.take (base + 8)).countP BucketEntry.isFull <
            oldEntries.countP BucketEntry.isFull := by
          have := hinvNext.2.2.2.2.2.1
          have := hinv.2.2.2.2.2.1
          omega
        refine Entails.trans ?_ (ih (2 ^ oldK - (base + 8)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (base + 8))
        refine Entails.trans ?_ (sepExists_intro _ (base + 8))
        exact pure_sepConj_intro_left ⟨hnextLt, by omega, rfl, halNext0, hinvNext, hremStill, rfl⟩ Entails.rfl
      · have hne : (expandHighBitMask m8' == 0#64) ≠ true := by
          intro h; exact hm0 ((expandHighBitMask_eq_zero_iff _).mp (beq_iff_eq.mp h))
        rw [ite_eq_right hne]
        exact hB37 (base + 8) m8' hnextLt (by omega) hm0 halNext hinvNext
    )
  intro base scanned hbaseLt hbaseMod hal hinv hremPos
  refine Entails.trans ?_ (hLoop (2 ^ oldK - base) _)
  refine Entails.trans ?_ (sepExists_intro _ base)
  refine Entails.trans ?_ (sepExists_intro _ scanned)
  exact pure_sepConj_intro_left ⟨hbaseLt, hbaseMod, rfl, hal, hinv, hremPos, rfl⟩ Entails.rfl

/-- `B35 → B36? → B37 [bl hash_one] → B41/B42 → B38/B44 → B39 → B35 | B40 → B46`:
    outer resize loop moving all remaining `remN` full items from `oldCtrl` into `newCtrl`. -/
theorem rt24_b35_item_loop {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {oldK newK : Nat} (holdK2 : 2 ≤ oldK) (holdK30 : oldK ≤ 30)
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    {oldEntries : List (BucketEntry K V)} (holdLen : oldEntries.length = 2 ^ oldK)
    {oldMask newCtrl oldCtrl : BitVec 64} {R : SepProp}
    (hB46 : ∀ (newSt' : SwissTableState K V),
      ResizeScanInv hash oldEntries oldEntries.length newSt' →
      newSt'.entries.length = 2 ^ newK →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       ptsToUninit (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (24 * 2 ^ oldK) ∗
       ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl newSt'.entries ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 46
          [.int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl]) :
    ∀ (remN base scanned : Nat) (m8 : BitVec 8) (newSt : SwissTableState K V),
      1 ≤ remN →
      remN = oldEntries.countP BucketEntry.isFull - newSt.items →
      base < 2 ^ oldK → base % 8 = 0 →
      newSt.entries.length = 2 ^ newK →
      GroupMaskAligned oldEntries base scanned m8 →
      ResizeScanInv hash oldEntries scanned newSt →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned ∗
       ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 35
          [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
           .int .w64 newCtrl, .int .w64 oldCtrl,
           .int .w64 (oldCtrl + BitVec.ofNat 64 base),
           .int .w64 (expandHighBitMask m8),
           .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (BitVec.ofNat 64 remN)] := by
  have hold2kLe : 2 ^ oldK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) holdK30
  have hnew2kLe : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hnewK30
  let Inv : Nat → List Val → SepProp := fun remN args =>
    ∃ₛ base : Nat, ∃ₛ scanned : Nat, ∃ₛ m8 : BitVec 8, ∃ₛ newSt : SwissTableState K V,
      ⌜1 ≤ remN ∧ remN = oldEntries.countP BucketEntry.isFull - newSt.items ∧
        base < 2 ^ oldK ∧ base % 8 = 0 ∧
        newSt.entries.length = 2 ^ newK ∧
        GroupMaskAligned oldEntries base scanned m8 ∧
        ResizeScanInv hash oldEntries scanned newSt ∧
        args = [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
                .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
                .int .w64 newCtrl, .int .w64 oldCtrl,
                .int .w64 (oldCtrl + BitVec.ofNat 64 base),
                .int .w64 (expandHighBitMask m8),
                .int .w64 (BitVec.ofNat 64 base),
                .int .w64 (BitVec.ofNat 64 remN)]⌝ ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
      SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned ∗
      ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
      SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
      ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 35 Inv
    (fun remN _ ih => by
      refine sepExists_elim fun base => sepExists_elim fun scanned =>
        sepExists_elim fun m8 => sepExists_elim fun newSt =>
        pure_sepConj_elim_left fun ⟨hremPos, hremEq, hbaseLt, hbaseMod, hnewLen, hal, hinv, hargs⟩ => ?_
      subst hargs
      -- Shared `B37` continuation given a non-zero `m8'` at `(base', scanned')`!
      have hB37 : ∀ (base' scanned' : Nat) (m8' : BitVec 8),
          base' < 2 ^ oldK → base' % 8 = 0 → m8' ≠ 0#8 →
          GroupMaskAligned oldEntries base' scanned' m8' →
          ResizeScanInv hash oldEntries scanned' newSt →
          (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
           SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned' ∗
           ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
           SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
           ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
            (mkRt24Ctx ext cfg onExit ab post).wpBlk 37
              [.int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
               .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
               .int .w64 newCtrl, .int .w64 oldCtrl,
               .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
               .int .w64 (expandHighBitMask m8'),
               .int .w64 (BitVec.ofNat 64 base'),
               .int .w64 (BitVec.ofNat 64 remN)] := by
        intro base' scanned' m8' hbase'Lt hbase'Mod hm8'Ne hal' hinv'
        obtain ⟨hlaneLt, hscanLeOld, ⟨holdIdxLt, hfullAt⟩, hskipRange, halNext⟩ :=
          GroupMaskAligned.step_lowest hal' hm8'Ne
        let oldIdxN := base' + lowestSetBit8 m8'
        cases hsrc : oldEntries[oldIdxN]'holdIdxLt with
        | empty => rw [hsrc] at hfullAt; simp [BucketEntry.isFull] at hfullAt
        | deleted => rw [hsrc] at hfullAt; simp [BucketEntry.isFull] at hfullAt
        | full key val =>
          have hinvAt : ResizeScanInv hash oldEntries oldIdxN newSt :=
            hinv'.step_skip_range hscanLeOld (by omega) hskipRange
          have hskipMove := swissBucketsMovePrefixAt_skip_range 24 entryRep oldCtrl oldEntries
            hscanLeOld (by omega) hskipRange
          have hextr := swissBucketsMovePrefixAt_extract_full 24 entryRep oldCtrl oldEntries
            holdIdxLt hsrc
          have hglPos : 0 < newSt.growthLeft := by
            have hfit := hinvAt.2.2.2.2.1
            have hgl := hinvAt.2.2.2.2.2.2.2.1
            have hcnt := hinvAt.2.2.2.2.2.1
            change oldEntries.countP BucketEntry.isFull ≤ bucketToGrowthLeft newSt.entries.length at hfit
            change newSt.growthLeft = bucketToGrowthLeft newSt.entries.length - newSt.items at hgl
            omega
          have hremLt : remN < 2 ^ 64 := by
            have := List.countP_le_length (p := BucketEntry.isFull) (l := oldEntries)
            omega
          -- Advance `SwissBucketsMovePrefixAt` to `oldIdxN` and extract `entryRep` + wand!
          dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans hskipMove hextr)))) ?_
          prog_enter
          prog_steps_block
          rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandHighBitMask_shr3,
            ← BitVec.ofNat_add, bucketAddr24_mneg_sub]
          -- Call `bl hash_one(hasherPtr, swissBucketAddr 24 oldCtrl oldIdxN)`!
          prog_ext_call! (hExt.hashOne key val (swissBucketAddr 24 oldCtrl oldIdxN)) => h
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hEq => ?_
          subst hEq
          -- Probe `newCtrl` for first empty/special slot!
          obtain ⟨tStep, tLane, htStepLt, htLaneLt, htFound, htMiss, htNoEmpty⟩ :=
            resize_first_special_group hinvAt hnewLen (hash key)
          have hnewCtrlLen : (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))).length = 2 ^ newK + 8 :=
            mirrorCtrlBytes_length (by simp [hnewLen]) (pow2_four_or_ge8 hnewK2)
          have hpos0Lt : probeGroupPos (hash key) (2 ^ newK) 0 < 2 ^ newK := by
            unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
          prog_steps_block
          rw [probeGroupPos_zero_eq (hash key) hnewK30]
          prog_steps_block
          rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
            cmltZero8b_mirrorCtrlBytes hnewK2 hnewLen hpos0Lt]
          -- Build `B39` continuation using `rt24_b39_insert_move`!
          have hB39 : ∀ (newIdx : Nat) (hnewLt : newIdx < 2 ^ newK),
              (newSt.entries[newIdx]'(by omega)).isSpecial = true →
              (newK = 2 ∨ ∃ lane : Nat, lane < 8 ∧
                (probeGroupPos (hash key) (2 ^ newK) tStep + lane) % 2 ^ newK = newIdx) →
              (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗
               (entryRep (swissBucketAddr 24 oldCtrl oldIdxN) key val ∗
                SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
                (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 -∗
                  SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1)) ∗
                ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
                ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗ R)) ⊢
                (mkRt24Ctx ext cfg onExit ab post).wpBlk 39
                  [.int .w64 (hash key), .int .w64 0xffffffffffffffe8#64, .int .w64 (ab 0 + 32#64),
                   .int .w64 (BitVec.ofNat 64 newIdx),
                   .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldMask,
                   .int .w64 (BitVec.ofNat 64 oldIdxN), .int .w64 newCtrl, .int .w64 oldCtrl,
                   .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
                   .int .w64 (expandHighBitMask m8'),
                   .int .w64 (BitVec.ofNat 64 base'),
                   .int .w64 (BitVec.ofNat 64 remN)] := by
            intro newIdx hnewLt hnewSpec hnewReach
            have hreachFull : newSt.buckets = 4 ∨ ∃ step lane : Nat,
                step < newSt.buckets ∧ lane < 8 ∧
                (probeGroupPos (hash key) newSt.buckets step + lane) % newSt.buckets = newIdx ∧
                (∀ s l : Nat, s < step → l < 8 →
                  newSt.laneByte hash (probeGroupPos (hash key) newSt.buckets s) l ≠ TAG_EMPTY) := by
              rcases hnewReach with hkEq2 | ⟨lane, hln, hmod⟩
              · left; change newSt.entries.length = 4; rw [hnewLen, hkEq2]
              · right; refine ⟨tStep, lane, by change tStep < newSt.entries.length; omega, hln,
                  by simpa [SwissTableState.buckets, hnewLen] using hmod,
                  fun s l hs hl => by simpa [SwissTableState.buckets, hnewLen] using htNoEmpty s l hs hl⟩
            obtain ⟨_, hnewEmpty, _, hinvNext⟩ :=
              hinvAt.step_insert holdIdxLt hsrc (by change newIdx < newSt.entries.length; omega) hnewSpec hreachFull
            let newSt' : SwissTableState K V :=
              { entries := newSt.entries.set newIdx (.full key val)
                growthLeft := newSt.growthLeft - 1
                items := newSt.items + 1 }
            refine Entails.trans (by sep_perm)
              (rt24_b39_insert_move
                (key := key) (val := val)
                (R := (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 -∗
                    SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1)) ∗
                  ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
                  ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗ R)
                hmove hnewK2 hnewK30 hnewLt hremPos hremLt hnewLen hnewEmpty ?_)
            -- Close the `SwissBucketsMovePrefixAt` wand (`scanned → oldIdxN + 1`).
            have hcloseWand :
                (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 ∗
                 (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 -∗
                   SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1))) ⊢
                SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1) := by
              rw [sepConj_comm]; exact sepImp_elim Entails.rfl
            by_cases hrem1 : remN = 1
            · simp only [hrem1, ↓reduceIte]
              have hcntEq : (oldEntries.take (oldIdxN + 1)).countP BucketEntry.isFull =
                  oldEntries.countP BucketEntry.isFull := by
                have hnextCnt : (oldEntries.take (oldIdxN + 1)).countP BucketEntry.isFull = newSt.items + 1 :=
                  hinvNext.2.2.2.2.2.1.symm
                have hrem1' : 1 = oldEntries.countP BucketEntry.isFull - newSt.items := hrem1 ▸ hremEq
                clear hreachFull hnewReach
                omega
              have hremNotFull := remaining_slots_not_full (by omega : oldIdxN + 1 ≤ oldEntries.length) hcntEq
              have hinvEnd : ResizeScanInv hash oldEntries oldEntries.length newSt' :=
                hinvNext.step_skip_range (by omega) (Nat.le_refl _) hremNotFull
              have hmoveEnd : SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1) ⊢
                  ptsToUninit (oldCtrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (24 * 2 ^ oldK) := by
                rw [← holdLen]
                exact Entails.trans
                  (swissBucketsMovePrefixAt_skip_range 24 entryRep oldCtrl oldEntries (by omega) (Nat.le_refl _) hremNotFull)
                  (swissBucketsMovePrefixAt_finish 24 entryRep oldCtrl oldEntries)
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 ∗
                 (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 -∗
                   SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1))) ∗
                (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
                 ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
                 SwissBucketsBelowAt 24 entryRep newCtrl newSt'.entries ∗
                 ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte hash))) ∗ R)) ?_
              refine Entails.trans (sepConj_mono_left _ (Entails.trans hcloseWand hmoveEnd)) ?_
              exact Entails.trans (by sep_perm) (hB46 newSt' hinvEnd (by simp [newSt', hnewLen]))
            · simp only [hrem1, ↓reduceIte]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 ∗
                 (ptsToUninit (swissBucketAddr 24 oldCtrl oldIdxN) 24 -∗
                   SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries (oldIdxN + 1))) ∗
                (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
                 ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
                 SwissBucketsBelowAt 24 entryRep newCtrl newSt'.entries ∗
                 ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte hash))) ∗ R)) ?_
              refine Entails.trans (sepConj_mono_left _ hcloseWand) ?_
              refine Entails.trans ?_ (ih (remN - 1) _ (by omega))
              refine Entails.trans ?_ (sepExists_intro _ base')
              refine Entails.trans ?_ (sepExists_intro _ (oldIdxN + 1))
              refine Entails.trans ?_ (sepExists_intro _ ((m8' - 1#8) &&& m8'))
              refine Entails.trans ?_ (sepExists_intro _ newSt')
              have hremNextEq : remN - 1 = oldEntries.countP BucketEntry.isFull - newSt'.items := by
                dsimp [newSt']; clear hreachFull hnewReach; omega
              exact pure_sepConj_intro_left ⟨by omega, hremNextEq, hbase'Lt, hbase'Mod,
                by simp [newSt', hnewLen], halNext, hinvNext, rfl⟩ (by sep_perm)
          -- Dispatch `tStep = 0` (`B38`) vs `tStep ≥ 1` (`B41 → B42 → B38`)!
          by_cases ht0 : tStep = 0
          · subst ht0
            have hne : (expandByteMask (groupSpecialMask hash newSt.entries
                (probeGroupPos (hash key) (2 ^ newK) 0)) == 0#64) ≠ true := by
              intro hz; exact htFound ((expandByteMask_eq_zero_iff _).mp (beq_iff_eq.mp hz))
            rw [ite_eq_right hne]
            exact Entails.trans (by sep_perm)
              (rt24_b38_resolve hinvAt hnewK2 hnewK30 hnewLen hglPos htStepLt htFound hB39)
          · have hzero : (expandByteMask (groupSpecialMask hash newSt.entries
                (probeGroupPos (hash key) (2 ^ newK) 0)) == 0#64) = true := by
              rw [beq_iff_eq]; exact (expandByteMask_eq_zero_iff _).mpr (htMiss 0 (by omega))
            rw [ite_eq_left hzero]
            prog_steps_block
            have hB38 := rt24_b38_resolve hinvAt hnewK2 hnewK30 hnewLen hglPos htStepLt htFound hB39
            exact Entails.trans (by sep_perm)
              (rt24_b42_probe hnewK2 hnewK30 hnewLen (by omega) htStepLt htFound htMiss hB38 0 (by omega))
      -- Step `B35`: check whether `mask64 != 0` (`B37`) or `mask64 == 0` (`B36 → B37`)!
      prog_enter
      prog_steps_block
      by_cases hm0 : m8 = 0#8
      · have hzero : (expandHighBitMask m8 != 0#64) ≠ true := by
          rw [hm0]; decide
        rw [ite_eq_right hzero]
        have hal0 : GroupMaskAligned oldEntries base scanned 0#8 := hm0 ▸ hal
        have hremLtCnt : (oldEntries.take scanned).countP BucketEntry.isFull <
            oldEntries.countP BucketEntry.isFull := by
          have := hinv.2.2.2.2.2.1; omega
        refine Entails.trans (by sep_perm : _ ⊢
          SwissBucketsMovePrefixAt 24 entryRep oldCtrl oldEntries scanned ∗
          ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ oldK) (oldEntries.map (BucketEntry.ctrlByte hash))) ∗
          (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
           SwissBucketsBelowAt 24 entryRep newCtrl newSt.entries ∗
           ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte hash))) ∗ R)) ?_
        exact rt24_b36_skip_groups holdK2 holdK30 holdLen
          (fun base' m8' h1 h2 h3 h4 h5 => Entails.trans (by sep_perm) (hB37 base' base' m8' h1 h2 h3 h4 h5))
          base scanned hbaseLt hbaseMod hal0 hinv hremLtCnt
      · have hne : (expandHighBitMask m8 != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hz; exact hm0 ((expandHighBitMask_eq_zero_iff _).mp hz)
        rw [ite_eq_left hne]
        exact hB37 base scanned m8 hbaseLt hbaseMod hm0 hal hinv
    )
  intro remN base scanned m8 newSt hremPos hremEq hbaseLt hbaseMod hnewLen hal hinv
  refine Entails.trans ?_ (hLoop remN _)
  refine Entails.trans ?_ (sepExists_intro _ base)
  refine Entails.trans ?_ (sepExists_intro _ scanned)
  refine Entails.trans ?_ (sepExists_intro _ m8)
  refine Entails.trans ?_ (sepExists_intro _ newSt)
  exact pure_sepConj_intro_left ⟨hremPos, hremEq, hbaseLt, hbaseMod, hnewLen, hal, hinv, rfl⟩ Entails.rfl

/-! ## 6. Full Resize Entry (`B29 → B30 → B31 → B32 → B33 → B34/B46`) -/

/-- `B29 → B30 → B31 → B32 [bl no_alloc_shim, bl alloc] → B33 [bl memset] → (B46 | B34 → B35 → B46)`:
    complete resize branch starting at `B29` with `newBuckets = 2 ^ newK` (`2 ≤ newK ≤ 30`). -/
theorem rt24_b29_resize {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {tablePtr : BitVec 64} {oldHdr : RawTableHdr}
    {oldSt : SwissTableState K V} {newK : Nat} {b : B}
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (holdInv : oldSt.Inv hash)
    (hfit : oldSt.items ≤ bucketToGrowthLeft (2 ^ newK))
    (hcanAlloc : allocOps.CanAlloc b (tableAllocBytes 24 8 (2 ^ newK)))
    (hcanDealloc : oldSt.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK)))
        (tableAllocBytes 24 8 oldSt.buckets))
    (htbl_ne0 : tablePtr ≠ 0#64) (htbl_align : tablePtr.toNat % 8 = 0)
    (htbl_bound : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (holdItems : oldHdr.items.toNat = oldSt.items)
    {R : SepProp}
    (hPost : ∀ (newSt : SwissTableState K V),
      newSt.Inv hash →
      newSt.entries ≠ [] →
      newSt.entries.countP BucketEntry.isDeleted = 0 →
      newSt.buckets = 2 ^ newK →
      newSt.items = oldSt.items →
      newSt.growthLeft = bucketToGrowthLeft (2 ^ newK) - oldSt.items →
      (∀ (k : K) (v : V),
        (∃ i : Nat, newSt.entries[i]? = some (.full k v)) ↔
          (∃ i : Nat, oldSt.entries[i]? = some (.full k v))) →
      (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr newSt ∗
       allocOps.Pool (if oldSt.entries.isEmpty then allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK))
         else allocOps.afterDealloc (allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK)))
           (tableAllocBytes 24 8 oldSt.buckets)) ∗
       HasherEnv ∗ R) ⊢
        post [.int .w64 0xffffffffffffffff#64]) :
    (rawTableHdrOwn tablePtr .full oldHdr ∗
     RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block oldHdr oldSt.entries ∗
     allocOps.Pool b ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 29
        [.int .w64 tablePtr, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 oldSt.items),
         .int .w64 (ab 0 + 32#64), .int .w64 oldHdr.bucketMask,
         .int .w64 (BitVec.ofNat 64 (2 ^ newK))] := by
  have hnew2kLe : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hnewK30
  have hnew4 : 4 ≤ 2 ^ newK := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hnewK2; simpa using this
  have hreqDef : tableAllocBytes 24 8 (2 ^ newK) = 24 * 2 ^ newK + 2 ^ newK + 8 :=
    tableAllocBytes_24_eq (2 ^ newK)
  have hitemsLt : oldSt.items < 2 ^ 64 := (swissTableState_bounds_of_inv holdInv).2.2
  -- Step `B29 → B30 → B31 → B32` (overflow checks all pass for `2 ≤ newK ≤ 30`, then `bl no_alloc_shim` + `bl alloc`).
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
  prog_enter
  prog_steps_block
  -- Discharge `umulh(2^newK, 24) == 0` (`B29 -> B30`).
  have humulh0 : evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 (2 ^ newK)) 24#64 = 0#64 := by
    unfold evalBinOp
    dsimp only [W.bits]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ newK < 2 ^ 64)]
    have hdiv : 2 ^ newK * 24 / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
  rw [humulh0, ite_eq_right (by decide)]
  prog_steps_block
  -- Discharge `24 * 2^newK + (2^newK + 8)` no carry (`B30 -> B31`) and `≤ 0x7ffffffffffffff8` (`B31 -> B32`).
  have h24eq : ((BitVec.ofNat 64 (2 ^ newK) + (BitVec.ofNat 64 (2 ^ newK) <<< 1)) <<< 3) =
      BitVec.ofNat 64 (24 * 2 ^ newK) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ newK < 2 ^ 64), Nat.shiftLeft_eq]
    have hsum1 : (2 ^ newK + 2 ^ newK * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = 3 * 2 ^ newK := by
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ newK * 2 ^ 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsum1, Nat.mod_eq_of_lt (by omega : 3 * 2 ^ newK * 2 ^ 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 * 2 ^ newK < 2 ^ 64)]
    omega
  have hadd8 : BitVec.ofNat 64 (2 ^ newK) + 8#64 = BitVec.ofNat 64 (2 ^ newK + 8) := by
    rw [BitVec.ofNat_add]
  have hreqBv : BitVec.ofNat 64 (24 * 2 ^ newK) + BitVec.ofNat 64 (2 ^ newK + 8) =
      BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ newK)) := by
    rw [hreqDef, ← BitVec.ofNat_add]; congr 1
  have h1Nat : (BitVec.ofNat 64 (24 * 2 ^ newK)).toNat = 24 * 2 ^ newK := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2Nat : (BitVec.ofNat 64 (2 ^ newK + 8)).toNat = 2 ^ newK + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h3Nat : (BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ newK))).toNat = 24 * 2 ^ newK + 2 ^ newK + 8 := by
    rw [hreqDef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnoCarry : ¬ (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (24 * 2 ^ newK)) (BitVec.ofNat 64 (2 ^ newK + 8)) = true) := by
    unfold evalOvfPred
    dsimp only [W.bits]
    simp only [decide_eq_true_eq, h1Nat, h2Nat]
    omega
  rw [h24eq, hadd8]
  rw [ite_eq_right hnoCarry]
  prog_steps_block
  rw [hreqBv]
  have hleMax : ¬ ((0x7ffffffffffffff8#64 : BitVec 64).ult (BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ newK))) = true) := by
    simp only [BitVec.ult, decide_eq_true_eq, h3Nat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right hleMax]
  prog_steps_block
  -- `bl no_alloc_shim` and `bl alloc(newReq, 8) -> allocBase`!
  prog_ext_call! hExt.noAllocShim => _
  prog_steps_block
  prog_ext_call! (hExt.alloc b (tableAllocBytes 24 8 (2 ^ newK)) hcanAlloc) => allocBase
  change BitVec 64 at allocBase
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hnewVa0 => ?_
  obtain ⟨hBaseNe0, hBaseAlign, hBaseBound⟩ := allocOps.validAlloc_basic allocBase _ hnewVa0
  prog_steps_block
  have hBaseNe0B : (allocBase == 0#64) ≠ true := by
    intro h; exact hBaseNe0 (beq_iff_eq.mp h)
  rw [ite_eq_right hBaseNe0B]
  -- Split `ptsToUninit allocBase newReq` into `SwissBucketsBelowAt newCtrl (replicate empty)` + `ptsToUninit newCtrl (2^newK + 8)`!
  let newCtrl : BitVec 64 := allocBase + BitVec.ofNat 64 (24 * 2 ^ newK)
  have hnewCtrlSub : newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK) = allocBase := by
    dsimp only [newCtrl]; bv_omega
  have hnewCtrlVa : allocOps.ValidAlloc (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK))
      (tableAllocBytes 24 8 (2 ^ newK)) := by rw [hnewCtrlSub]; exact hnewVa0
  have hnewCtrlNat : newCtrl.toNat = allocBase.toNat + 24 * 2 ^ newK := by
    dsimp only [newCtrl]
    rw [BitVec.toNat_add, h1Nat, Nat.mod_eq_of_lt (by omega)]
  have hsplitNew := ptsToUninit_split_tableBacking (K := K) (V := V) 24 entryRep allocBase (2 ^ newK)
    (dvd8_mul24 (2 ^ newK))
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
    (allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
     allocOps.Pool (allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK))) ∗
     rawTableHdrOwn tablePtr .full oldHdr ∗
     RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block oldHdr oldSt.entries ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hsplitNew) ?_
  -- Step `B33`: compute `newFullCap`, store at `[ab 0]`, call `bl memset(newCtrl, 0xff, 2^newK + 8)`!
  prog_steps_block
  have hnewFullCap :
      (if (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 = true then
        BitVec.ofNat 64 (2 ^ newK) - 1#64
      else
        ((BitVec.ofNat 64 (2 ^ newK) >>> 3) <<< 3) - (BitVec.ofNat 64 (2 ^ newK) >>> 3)) =
      BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)) := by
    by_cases hk2Eq : newK = 2
    · subst hk2Eq; decide
    · have hk3 : 3 ≤ newK := by omega
      have h8 : 8 ≤ 2 ^ newK := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3; simpa using this
      by_cases hk3Eq : newK = 3
      · subst hk3Eq; decide
      · have hk4 : 4 ≤ newK := by omega
        have h16 : 16 ≤ 2 ^ newK := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk4; simpa using this
        have hnotLt9 : (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 ≠ true := by
          intro h
          rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ newK < 2 ^ 64),
            show (9#64 : BitVec 64).toNat = 9 by decide] at h
          omega
        rw [ite_eq_right hnotLt9]
        have h8dvd : 8 ∣ 2 ^ newK := by
          obtain ⟨m, hm⟩ : ∃ m, newK = m + 3 := ⟨newK - 3, by omega⟩
          rw [hm, Nat.pow_add]; exact ⟨2 ^ m, by rw [Nat.mul_comm]⟩
        have hgl8 : bucketToGrowthLeft (2 ^ newK) = 2 ^ newK - 2 ^ newK / 8 := by
          rw [bucketToGrowthLeft_of_buckets hnewK2, ite_eq_right (by omega)]
          omega
        rw [hgl8]
        have hshr : (BitVec.ofNat 64 (2 ^ newK) >>> 3).toNat = 2 ^ newK / 8 := by
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.shiftRight_eq_div_pow]
        have hshl : ((BitVec.ofNat 64 (2 ^ newK) >>> 3) <<< 3) = BitVec.ofNat 64 (2 ^ newK) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, hshr, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hshl]
        have hsum : (2 ^ newK - 2 ^ newK / 8) + 2 ^ newK / 8 = 2 ^ newK := by omega
        have hshrBv : BitVec.ofNat 64 (2 ^ newK) >>> 3 = BitVec.ofNat 64 (2 ^ newK / 8) := by
          apply BitVec.eq_of_toNat_eq; rw [hshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hshrBv, ← hsum, BitVec.ofNat_add]; bv_omega
  rw [hnewFullCap]
  have huninitEq : ptsToUninit (allocBase + BitVec.ofNat 64 (24 * 2 ^ newK)) (2 ^ newK + 8) =
      ptsToUninit (allocBase + BitVec.ofNat 64 (24 * 2 ^ newK)) (BitVec.ofNat 64 (2 ^ newK + 8)).toNat := by
    rw [h2Nat]
  rw [huninitEq]
  prog_ext_call! hExt.memset => _
  · change newCtrl.toNat + (BitVec.ofNat 64 (2 ^ newK + 8)).toNat ≤ 2 ^ 64
    rw [hnewCtrlNat, h2Nat]; omega
  -- Convert `memset` output into mirrored empty control bytes!
  have hmemsetLen : (BitVec.ofNat 64 (2 ^ newK + 8)).toNat = 2 ^ newK + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htruncFF : BitVec.truncate 8 (255#64 : BitVec 64) = TAG_EMPTY := by decide
  rw [hmemsetLen, htruncFF]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_ctrl_from_memset (K := K) (V := V) hash newCtrl hnewK2)) ?_
  -- Step load `oldCtrl = [tablePtr]` and store `(tablePtr, items)` at `[ab 0 + 8], [ab 0 + 16]`!
  unfold rawTableHdrOwn
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  have hnewMaskEq : BitVec.ofNat 64 (2 ^ newK) - 1#64 = BitVec.ofNat 64 (2 ^ newK - 1) := by
    have : 2 ^ newK - 1 + 1 = 2 ^ newK := by omega
    rw [← this, BitVec.ofNat_add]; bv_omega
  rw [hnewMaskEq]
  let b1 := allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK))
  let postWrap : List Val → SepProp := fun vs =>
    |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗ post vs)
  -- Dispatch on `oldSt.items = 0` (`B46`) vs `oldSt.items > 0` (`B34 → B35 → B46`)!
  by_cases hitems0 : oldSt.items = 0
  · have hbz : (BitVec.ofNat 64 oldSt.items == 0#64) = true := by rw [hitems0]; decide
    rw [ite_eq_left hbz]
    let newSt0 : SwissTableState K V := SwissTableState.replicateEmpty (2 ^ newK)
    have hinv0 := ResizeScanInv.init_of_tableInv holdInv hnewK2 hnewK30 hfit
    have hcntOld0 : oldSt.entries.countP BucketEntry.isFull = 0 := by
      have := SwissTableState.Inv_items_eq_countP_full holdInv; omega
    have hallNotFull : ∀ i : Nat, 0 ≤ i → i < oldSt.entries.length →
        (oldSt.entries[i]?.map BucketEntry.isFull).getD false = false :=
      remaining_slots_not_full (Nat.zero_le _) (by simp [hcntOld0])
    have hinvEnd0 := hinv0.step_skip_range (Nat.zero_le _) (Nat.le_refl _) hallNotFull
    obtain ⟨hnew0Inv, hnew0Items, hnew0Del0, hnew0Gl, hnew0Kv⟩ := hinvEnd0.finish
    -- Unpack `RawTableBackingAt` for empty vs non-empty `oldSt` (when non-empty with `items = 0`, all old slots are vacant!).
    by_cases hempty : oldSt.entries.isEmpty = true
    · unfold RawTableBackingAt
      rw [hempty]; simp only [↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜oldSt.entries = [] ∧ oldHdr.bucketMask = 0#64 ∧ oldHdr.growthLeft = 0#64 ∧
            oldHdr.items = 0#64 ∧ oldHdr.ctrl ≠ 0#64 ∧ oldHdr.ctrl.toNat % 8 = 0 ∧
            oldHdr.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsTo oldHdr.ctrl .discarded (List.replicate 8 TAG_EMPTY)) ∗
        (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
         ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
         ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
         ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
         ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
         allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
         SwissBucketsBelowAt 24 entryRep newCtrl (List.replicate (2 ^ newK) .empty) ∗
         ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) ((List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)).map (BucketEntry.ctrlByte hash))) ∗
         allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnil, hmask0, _, _, _, _, _⟩ => ?_
      refine Entails.trans (?_ : _ ⊢
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK))) ∗
        ptsToU64 (ab 0 + 8#64) .full tablePtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 oldSt.items) ∗
        ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
        rawTableHdrOwn tablePtr .full oldHdr ∗
        allocOps.Block (newCtrl - BitVec.ofNat 64 (24 * 2 ^ newK)) (tableAllocBytes 24 8 (2 ^ newK)) ∗
        SwissBucketsBelowAt 24 entryRep newCtrl newSt0.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt0.entries.map (BucketEntry.ctrlByte hash))) ∗
        (if oldSt.entries.isEmpty then emp
         else allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
               (tableAllocBytes 24 8 oldSt.entries.length) ∗
              |==> ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
               (tableAllocBytes 24 8 oldSt.entries.length)) ∗
        allocOps.Pool b1 ∗ HasherEnv ∗ (ptsTo oldHdr.ctrl .discarded (List.replicate 8 TAG_EMPTY) ∗ R)) ?_
      · rw [hempty, hnewCtrlSub]; simp only [↓reduceIte, rawTableHdrOwn]; dsimp only [newSt0, SwissTableState.replicateEmpty]
        unfold ptsToU64
        sep_perm
      refine rt24_b46_finish hExt hnewK2 hnewK30 (by simp [SwissTableState.replicateEmpty])
        hnew0Inv (by simp [SwissTableState.replicateEmpty, hitems0])
        (by simp [SwissTableState.replicateEmpty, hitems0])
        hnewCtrlVa (by rw [hnewCtrlSub]) htbl_ne0 htbl_align htbl_bound holdItems holdInv
        (fun _ => hmask0) (fun hne => False.elim (hne hnil)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo oldHdr.ctrl .discarded (List.replicate 8 TAG_EMPTY) ∗
        (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr newSt0 ∗
         allocOps.Pool (if oldSt.entries.isEmpty then b1
           else allocOps.afterDealloc b1 (tableAllocBytes 24 8 oldSt.buckets)) ∗
         HasherEnv ∗ R)) ?_
      exact Entails.trans (sepConj_elim_right _ _)
        (hPost newSt0 hnew0Inv (by intro h; have := congrArg List.length h; simp [newSt0, SwissTableState.replicateEmpty] at this)
          hnew0Del0 (by simp [newSt0, SwissTableState.replicateEmpty, SwissTableState.buckets])
          (by simp [newSt0, SwissTableState.replicateEmpty, hitems0])
          (by simp [newSt0, SwissTableState.replicateEmpty, hitems0])
          hnew0Kv)
    · have hneOld : oldSt.entries ≠ [] := by intro h; simp [h] at hempty
      have holdInvCopy := holdInv
      rcases holdInvCopy with ⟨hnil, _, _⟩ | ⟨oldK, holdK2, holdK30, holdLen, _, _, _, _⟩
      · exact False.elim (hneOld hnil)
      unfold RawTableBackingAt
      have hemptyFalse : oldSt.entries.isEmpty = false := by cases he : oldSt.entries <;> simp [he] at hneOld ⊢
      rw [hemptyFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜oldHdr.bucketMask = BitVec.ofNat 64 (oldSt.entries.length - 1) ∧
            allocOps.ValidAlloc (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
              (tableAllocBytes 24 8 oldSt.entries.length) ∧
            oldHdr.ctrl = (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length)) +
              BitVec.ofNat 64 (24 * oldSt.entries.length)⌝ ∗
          allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
            (tableAllocBytes 24 8 oldSt.entries.length) ∗
          SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ∗
          ptsTo oldHdr.ctrl .full (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
        (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
         ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
         ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
         ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
         ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
         allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
         SwissBucketsBelowAt 24 entryRep newCtrl (List.replicate (2 ^ newK) .empty) ∗
         ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) ((List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)).map (BucketEntry.ctrlByte hash))) ∗
         allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨holdMask, holdVa, _⟩ => ?_
      -- Reclaim all old buckets (all vacant!) + old control bytes into `ptsToUninit oldBase oldReq`!
      have hreclaimOld :
          (SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ∗
           ptsTo oldHdr.ctrl .full (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ⊢
          |==> ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
            (tableAllocBytes 24 8 oldSt.entries.length) := by
        have h1 : SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ⊢
            ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length)) (24 * oldSt.entries.length) :=
          Entails.trans (swissBucketsMovePrefixAt_zero 24 entryRep oldHdr.ctrl oldSt.entries)
            (Entails.trans (swissBucketsMovePrefixAt_skip_range 24 entryRep oldHdr.ctrl oldSt.entries
              (Nat.zero_le _) (Nat.le_refl _) hallNotFull)
              (swissBucketsMovePrefixAt_finish 24 entryRep oldHdr.ctrl oldSt.entries))
        have h2 : ptsTo oldHdr.ctrl .full (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash))) ⊢
            |==> ptsToUninit oldHdr.ctrl (oldSt.entries.length + 8) := by
          have hlenM : (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash))).length =
              oldSt.entries.length + 8 := by
            rw [holdLen]; exact mirrorCtrlBytes_length (by simp [holdLen]) (pow2_four_or_ge8 holdK2)
          rw [← hlenM]; exact ptsTo_uninit_of_full _ _
        refine Entails.trans (sepConj_mono h1 h2) ?_
        refine Entails.trans (bupd_frame_l _ _) ?_
        exact bupd_mono (ptsToUninit_merge_tableBacking 24 oldHdr.ctrl oldSt.entries.length (by rw [holdLen]; exact dvd8_mul24 _))
      -- Absorb `|==>` into `B46` (`B46` starts with `Op.load`, which absorbs `|==>` via `instElimBupdWpOpsLoad`!)
      refine Entails.trans (by sep_perm : _ ⊢
        (SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ∗
         ptsTo oldHdr.ctrl .full (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
        (allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
          (tableAllocBytes 24 8 oldSt.entries.length) ∗
         ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
         ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
         ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
         ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
         ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
         allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
         SwissBucketsBelowAt 24 entryRep newCtrl (List.replicate (2 ^ newK) .empty) ∗
         ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) ((List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)).map (BucketEntry.ctrlByte hash))) ∗
         allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _ hreclaimOld) ?_
      refine Entails.trans (by
        rw [hemptyFalse, hnewCtrlSub]; simp only [Bool.false_eq_true, ↓reduceIte, rawTableHdrOwn]
        dsimp only [newSt0, SwissTableState.replicateEmpty]
        unfold ptsToU64
        sep_perm)
        (rt24_b46_finish hExt hnewK2 hnewK30 (by simp [SwissTableState.replicateEmpty])
          hnew0Inv (by simp [SwissTableState.replicateEmpty, hitems0])
          (by simp [SwissTableState.replicateEmpty, hitems0])
          hnewCtrlVa (by rw [hnewCtrlSub]) htbl_ne0 htbl_align htbl_bound holdItems holdInv
          (fun h => by rw [hemptyFalse] at h; cases h)
          (fun _ => ⟨oldK, holdK2, holdK30, holdLen, by rw [← holdLen]; exact holdMask,
            by rw [← holdLen]; exact holdVa, by simpa [SwissTableState.buckets, holdLen] using hcanDealloc hneOld⟩)
          (hPost newSt0 hnew0Inv (by intro h; have := congrArg List.length h; simp [newSt0, SwissTableState.replicateEmpty] at this)
            hnew0Del0 (by simp [newSt0, SwissTableState.replicateEmpty, SwissTableState.buckets])
            (by simp [newSt0, SwissTableState.replicateEmpty, hitems0])
            (by simp [newSt0, SwissTableState.replicateEmpty, hitems0])
            hnew0Kv))
  · -- `oldSt.items > 0`: `oldSt.entries ≠ []` -> enter `B34 → B35 → B46`!
    have hitemsNe0 : (BitVec.ofNat 64 oldSt.items == 0#64) ≠ true := by
      intro h
      have hto := congrArg BitVec.toNat (beq_iff_eq.mp h)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitemsLt] at hto
      exact hitems0 hto
    rw [ite_eq_right hitemsNe0]
    have hneOld : oldSt.entries ≠ [] := by
      intro hnil
      rcases holdInv with ⟨_, _, hit0⟩ | ⟨k0, _, _, hlen0, _, _, _, _⟩
      · exact hitems0 hit0
      · rw [hnil] at hlen0; simp at hlen0; have := Nat.two_pow_pos k0; omega
    have holdInvCopy := holdInv
    rcases holdInvCopy with ⟨hnil, _, _⟩ | ⟨oldK, holdK2, holdK30, holdLen, hitemsCnt, _, _, _⟩
    · exact False.elim (hneOld hnil)
    have hemptyFalse : oldSt.entries.isEmpty = false := by cases he : oldSt.entries <;> simp [he] at hneOld ⊢
    unfold RawTableBackingAt
    rw [hemptyFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜oldHdr.bucketMask = BitVec.ofNat 64 (oldSt.entries.length - 1) ∧
          allocOps.ValidAlloc (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
            (tableAllocBytes 24 8 oldSt.entries.length) ∧
          oldHdr.ctrl = (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length)) +
            BitVec.ofNat 64 (24 * oldSt.entries.length)⌝ ∗
        allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * oldSt.entries.length))
          (tableAllocBytes 24 8 oldSt.entries.length) ∗
        SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ∗
        ptsTo oldHdr.ctrl .full (mirrorCtrlBytes oldSt.entries.length (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
      (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
       ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
       ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
       ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
       allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl (List.replicate (2 ^ newK) .empty) ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) ((List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)).map (BucketEntry.ctrlByte hash))) ∗
       allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨holdMask, holdVa, _⟩ => ?_
    have holdCtrlLen : (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash))).length = 2 ^ oldK + 8 :=
      mirrorCtrlBytes_length (by simp [holdLen]) (pow2_four_or_ge8 holdK2)
    rw [holdLen]
    -- Step `B34`: load group 0 of `oldCtrl`, `cmge #0 &&& BITMASK_MASK`, reload `rem = items` -> `B35`!
    prog_steps_block
    rw [word64OfBytesLE_take8_drop, simd_cmge8b_eq_pure,
      show (9259542123273814144#64 : BitVec 64) = BITMASK_MASK by decide,
      cmgeZero8b_mirrorCtrlBytes_and_bitmask holdK2 holdLen (Nat.two_pow_pos oldK)]
    have hinitPrefix := swissBucketsMovePrefixAt_zero 24 entryRep oldHdr.ctrl oldSt.entries
    have hal0 : GroupMaskAligned oldSt.entries 0 0 (groupFullMask hash oldSt.entries 0) :=
      GroupMaskAligned.of_groupFullMask hash (by rw [holdLen]; exact pow2_four_or_ge8 holdK2)
        (fun _ => rfl) (fun h8 => by omega)
    have hinv0 := ResizeScanInv.init_of_tableInv holdInv hnewK2 hnewK30 hfit
    -- Build `hB46` continuation for `rt24_b35_item_loop` (reclaims old ctrl bytes into `oldBacking` and calls `rt24_b46_finish`)!
    have hB46Loop : ∀ (newSt' : SwissTableState K V),
        ResizeScanInv hash oldSt.entries oldSt.entries.length newSt' →
        newSt'.entries.length = 2 ^ newK →
        (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
         ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (24 * 2 ^ oldK) ∗
         ptsTo oldHdr.ctrl .full (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash))) ∗
         SwissBucketsBelowAt 24 entryRep newCtrl newSt'.entries ∗
         ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte hash))) ∗
         (allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK)) ∗
          ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
          ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
          ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
          allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
          allocOps.Pool b1 ∗ R)) ⊢
          (mkRt24Ctx ext cfg onExit ab postWrap).wpBlk 46
            [.int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 oldHdr.bucketMask,
             .int .w64 newCtrl, .int .w64 oldHdr.ctrl] := by
      intro newSt' hinvEnd hnewLen'
      obtain ⟨hnewInv', hnewItems', hnewDel0', hnewGl', hnewKv'⟩ := hinvEnd.finish
      have hreclaimCtrl :
          (ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (24 * 2 ^ oldK) ∗
           ptsTo oldHdr.ctrl .full (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ⊢
          |==> ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK)) := by
        have h2 : ptsTo oldHdr.ctrl .full (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash))) ⊢
            |==> ptsToUninit oldHdr.ctrl (2 ^ oldK + 8) := by
          rw [← holdCtrlLen]; exact ptsTo_uninit_of_full _ _
        refine Entails.trans (sepConj_mono_right _ h2) ?_
        refine Entails.trans (bupd_frame_l _ _) ?_
        exact bupd_mono (ptsToUninit_merge_tableBacking 24 oldHdr.ctrl (2 ^ oldK) (dvd8_mul24 _))
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (24 * 2 ^ oldK) ∗
         ptsTo oldHdr.ctrl .full (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash)))) ∗
        (allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK)) ∗
         ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
         ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
         ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
         ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
         ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
         allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
         SwissBucketsBelowAt 24 entryRep newCtrl newSt'.entries ∗
         ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte hash))) ∗
         allocOps.Pool b1 ∗ HasherEnv ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _ hreclaimCtrl) ?_
      refine Entails.trans (by
        rw [hemptyFalse, hnewCtrlSub, holdLen]; simp only [Bool.false_eq_true, ↓reduceIte, rawTableHdrOwn]
        unfold ptsToU64
        sep_perm)
        (rt24_b46_finish hExt hnewK2 hnewK30 hnewLen'
          hnewInv' (by omega) (by simpa [SwissTableState.buckets, hnewLen', hnewItems', hitemsCnt] using hnewGl')
          hnewCtrlVa (by rw [hnewCtrlSub]) htbl_ne0 htbl_align htbl_bound holdItems holdInv
          (fun h => by rw [hemptyFalse] at h; cases h)
          (fun _ => ⟨oldK, holdK2, holdK30, holdLen, by rw [← holdLen]; exact holdMask,
            by rw [← holdLen]; exact holdVa, by simpa [SwissTableState.buckets, holdLen] using hcanDealloc hneOld⟩)
          (hPost newSt' hnewInv' (by intro h; rw [h] at hnewLen'; simp at hnewLen'; have := Nat.two_pow_pos newK; omega)
            hnewDel0' hnewLen' (by omega)
            (by simpa [SwissTableState.buckets, hnewLen', hnewItems', hitemsCnt] using hnewGl') hnewKv'))
    have hLoopCall := rt24_b35_item_loop hExt hmove holdK2 holdK30 hnewK2 hnewK30 holdLen hB46Loop
      oldSt.items 0 0 (groupFullMask hash oldSt.entries 0) (SwissTableState.replicateEmpty (2 ^ newK))
      (by omega) (by simp [SwissTableState.replicateEmpty, hitemsCnt])
      (Nat.two_pow_pos oldK) (by omega) (by simp [SwissTableState.replicateEmpty]) hal0 hinv0
    dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk, postWrap, SwissTableState.replicateEmpty] at hLoopCall
    rw [show oldHdr.ctrl + BitVec.ofNat 64 0 = oldHdr.ctrl by bv_omega,
        show BitVec.ofNat 64 0 = 0#64 by rfl] at hLoopCall
    refine Entails.trans (by sep_perm : _ ⊢
      SwissBucketsBelowAt 24 entryRep oldHdr.ctrl oldSt.entries ∗
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       ptsTo oldHdr.ctrl .full (mirrorCtrlBytes (2 ^ oldK) (oldSt.entries.map (BucketEntry.ctrlByte hash))) ∗
       SwissBucketsBelowAt 24 entryRep newCtrl (List.replicate (2 ^ newK) .empty) ∗
       ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) ((List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)).map (BucketEntry.ctrlByte hash))) ∗
       allocOps.Block (oldHdr.ctrl - BitVec.ofNat 64 (24 * 2 ^ oldK)) (tableAllocBytes 24 8 (2 ^ oldK)) ∗
       ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ newK)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 tablePtr) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSt.items)) ∗
       ptsToU64 tablePtr .full oldHdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full oldHdr.bucketMask ∗
       ptsToU64 (tablePtr + 16#64) .full oldHdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full oldHdr.items ∗
       allocOps.Block allocBase (tableAllocBytes 24 8 (2 ^ newK)) ∗
       allocOps.Pool b1 ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hinitPrefix) ?_
    exact Entails.trans (by sep_perm) hLoopCall

end VerifiedLibraries.RustStd.Collections.Rehash24CallV5

end
