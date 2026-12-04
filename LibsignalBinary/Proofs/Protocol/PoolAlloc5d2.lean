/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` Cap Monotonicity & `commitUserAlloc` Bump (`Protocol.PoolAlloc5d2`)

Part of [LibsignalBinary](../../../README.md).

Proves class-cap monotonicity (`caps_max_mono`), per-request cost dominances
(`bump_le_poolAlloc`, `poolAlloc_le_mallocCost_slotted`), and the user-slot commit step
(`commitUserAlloc_deser_bump`) for `DeserPoolPred`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5d2

export LibsignalBinary.Proofs.Common.PoolPotentialCore (filter_map_set_bump1)

open VerifiedLibraries.Mallocng (SlottedSizeClassChoice)
open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc SlotStatus
  MMAP_THRESHOLD MMAP_SC mallocPhysCost mallocSlotsCost sizeClassStride sizeToClass
  sizeToClassFromQ sizeToClassFromQ_lt_48 sizeToClassFromQ_units_ge ctz32Pure commitUserAllocState)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (set_filter_len_eq set_filter_sum_eq
  units_le_stride_fin)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isMedSc_iff medSlotWeight
  isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400 isUserSlot isNestedSlot
  groupUserSlots tagParentSc childTag minCntTo leafPaidPhys leafPaidS6400
  otherSlotPhys otherSlotS6400 rootPaidPhys rootPaidS6400
  sumBelow sumBelow_mono sumBelow_congr sumBelow_bump
  slottedChoice_sc_bounds_126 slottedChoice_stride_le_of_ge127 leafPaid_bounds_fin
  isNewLeafAt isNewNested15At isNewNested19 newRootCountAt newRootUserAt
  newLeafUserAt newLeafCountAt newNested15UserAt newNested15CountAt newNested19User newNested19Count
  mmap63NewCount NewGroupWf SlotTagWf
  maxLeafCount leafCountSumAt maxN15At maxN19 maxMedRootSlots maxOtherRootCount maxNewGroups
  DeserCapsOk capsPaidPhys capsPaidS6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (NewSlotNewChild)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 (filter_set_false_to_true)

/-! ## 1. Cap Monotonicity -/

theorem caps_max_mono
    {ru ru' : Nat → Nat} {cuL cuL' : Nat → Nat → Nat} {cu15 cu15' : Nat → Nat}
    {cu19 cu19' m63 m63' : Nat}
    (hru : ∀ r, ru r ≤ ru' r) (hcuL : ∀ c t, cuL c t ≤ cuL' c t)
    (hcu15 : ∀ t, cu15 t ≤ cu15' t) (hcu19 : cu19 ≤ cu19') (hm63 : m63 ≤ m63') :
    (∀ c t, maxLeafCount cuL c t ≤ maxLeafCount cuL' c t) ∧
    (∀ t, maxN15At cuL cu15 t ≤ maxN15At cuL' cu15' t) ∧
    maxN19 cuL cu15 cu19 ≤ maxN19 cuL' cu15' cu19' ∧
    (∀ r, maxMedRootSlots ru cuL cu15 cu19 r ≤ maxMedRootSlots ru' cuL' cu15' cu19' r) ∧
    (∀ r, maxOtherRootCount ru r ≤ maxOtherRootCount ru' r) ∧
    maxNewGroups ru cuL cu15 cu19 m63 ≤ maxNewGroups ru' cuL' cu15' cu19' m63' := by
  have hml : ∀ c t, maxLeafCount cuL c t ≤ maxLeafCount cuL' c t := fun c t => by
    unfold maxLeafCount; dsimp only; split
    · exact Nat.le_refl 0
    · exact Nat.add_le_add_left (Nat.div_le_div_right (hcuL c t)) 1
  have hls : ∀ t, leafCountSumAt cuL t ≤ leafCountSumAt cuL' t := fun t =>
    sumBelow_mono 20 fun c _ => hml c t
  have hm15 : ∀ t, maxN15At cuL cu15 t ≤ maxN15At cuL' cu15' t := fun t => by
    unfold maxN15At
    split
    · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add (hcu15 4) (hls 1))) 1
    · split
      · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add (hcu15 5) (hls 3))) 1
      · split
        · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add (hcu15 6) (hls 2))) 1
        · exact Nat.le_refl 0
  have hm19 : maxN19 cuL cu15 cu19 ≤ maxN19 cuL' cu15' cu19' :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add hcu19 (hm15 5)) (hls 5))) 1
  have hmm : ∀ r, maxMedRootSlots ru cuL cu15 cu19 r ≤ maxMedRootSlots ru' cuL' cu15' cu19' r := fun r => by
    unfold maxMedRootSlots
    split
    · exact Nat.add_le_add (hru 15) (hls 0)
    · split
      · exact Nat.add_le_add (Nat.add_le_add (hru 19) (hm15 4)) (hls 4)
      · split
        · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hru 23) (hm15 6)) hm19) (hls 6)
        · exact Nat.le_refl 0
  have hmo : ∀ r, maxOtherRootCount ru r ≤ maxOtherRootCount ru' r := fun r => by
    unfold maxOtherRootCount
    split
    · exact Nat.le_refl 0
    · split
      · refine Nat.add_le_add_left ?_ 1
        split
        · exact Nat.div_le_div_right (hru 7)
        · split
          · exact Nat.div_le_div_right (hru 8)
          · split
            · exact Nat.div_le_div_right (hru 9)
            · exact hru r
      · exact Nat.le_refl 0
  have hng : maxNewGroups ru cuL cu15 cu19 m63 ≤ maxNewGroups ru' cuL' cu15' cu19' m63' := by
    unfold maxNewGroups; dsimp only
    have s1 : sumBelow (fun t => leafCountSumAt cuL t) 7 ≤ sumBelow (fun t => leafCountSumAt cuL' t) 7 :=
      sumBelow_mono 7 fun t _ => hls t
    have s2 := sumBelow_mono 48 fun r _ => hmo r
    have d15 := Nat.div_le_div_right (c := 8) (hmm 15)
    have d19 := Nat.div_le_div_right (c := 4) (hmm 19)
    have d23 := Nat.div_le_div_right (c := 2) (hmm 23)
    have n4 := hm15 4; have n5 := hm15 5; have n6 := hm15 6
    omega
  exact ⟨hml, hm15, hm19, hmm, hmo, hng⟩

/-! ## 2. Cost Dominances (`bump_le_poolAlloc` & `poolAlloc_le_mallocCost_slotted`) -/

@[expose] def BumpDelta (sc : Nat) (dP dS : Nat) : Prop :=
  (dP = 0 ∧ dS = 0) ∨
  (7 ≤ sc ∧ dP = rootPaidPhys sc ∧ dS = rootPaidS6400 sc) ∨
  (sc = 19 ∧ dP = 1188 ∧ dS = 3708) ∨
  (sc = 15 ∧ dP = 594 ∧ dS = 1854) ∨
  (∃ t < 7, sc < 20 ∧ sc ≠ 15 ∧ sc ≠ 19 ∧ 0 < minCntTo sc (tagParentSc t) ∧
    dP = leafPaidPhys sc t ∧ dS = leafPaidS6400 sc t)

theorem bump_le_poolAlloc {req sc dP dS : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD) (hsc48 : sc < 48)
    (hch : SlottedSizeClassChoice req sc) (hb : BumpDelta sc dP dS) :
    dP ≤ poolAllocPhys req ∧ dS ≤ poolAllocSlots6400 req := by
  by_cases h126 : req ≤ 126
  · obtain ⟨hsc9, h64, h108, _⟩ := slottedChoice_sc_bounds_126 h1 h126 hch
    have hp_eq : poolAllocPhys req = 384 := by unfold poolAllocPhys; simp [show req ≠ 0 by omega, h126]
    rw [hp_eq]
    rcases hb with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨t, ht7, hsc20, _, _, hk_pos, rfl, rfl⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have hnot64 : ¬ req ≤ 64 := fun h => by have := h64 h; omega
      unfold poolAllocSlots6400; simp only [show req ≠ 0 by omega, hnot64, h126, ↓reduceIte]
      by_cases hr108 : req ≤ 108
      · have hsc7 : sc = 7 := by have := h108 hr108; omega
        subst hsc7; simp only [hr108, ↓reduceIte]; decide
      · simp only [hr108, ↓reduceIte]
        rcases (by omega : sc = 7 ∨ sc = 8 ∨ sc = 9) with rfl | rfl | rfl <;> decide
    · omega
    · omega
    · obtain ⟨_, _, _, _, hb5, hb7, hb9⟩ := leafPaid_bounds_fin ⟨sc, hsc20⟩ ⟨t, ht7⟩ hk_pos
      have hc9 := hb9 hsc9
      refine ⟨hc9.1.trans (by decide), ?_⟩
      unfold poolAllocSlots6400; simp only [show req ≠ 0 by omega, h126, ↓reduceIte]
      by_cases hr64 : req ≤ 64
      · simp only [hr64, ↓reduceIte]; exact (hb5 (h64 hr64)).2.trans (by decide)
      · by_cases hr108 : req ≤ 108
        · simp only [hr64, hr108, ↓reduceIte]; exact (hb7 (h108 hr108)).2.trans (by decide)
        · simp only [hr64, hr108, ↓reduceIte]; exact hc9.2.trans (by decide)
  · obtain ⟨_, hstr_le⟩ := slottedChoice_stride_le_of_ge127 (by omega) hlt hch
    have hp_eq : poolAllocPhys req = 2 * req + 24576 := by unfold poolAllocPhys; simp [show req ≠ 0 by omega, h126]
    have hs_eq : poolAllocSlots6400 req = 25600 := by
      unfold poolAllocSlots6400
      simp [show req ≠ 0 by omega, show ¬ req ≤ 64 by omega, show ¬ req ≤ 108 by omega, h126]
    rw [hp_eq, hs_eq]
    rcases hb with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨t, ht7, hsc20, _, _, hk_pos, rfl, rfl⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · by_cases hle9 : sc ≤ 9
      · rcases (by omega : sc = 8 ∨ sc = 9) with rfl | rfl
        · have : rootPaidPhys 8 = 149 ∧ rootPaidS6400 8 = 463 := by decide
          omega
        · have : rootPaidPhys 9 = 173 ∧ rootPaidS6400 9 = 540 := by decide
          omega
      · by_cases hm : isMedSc sc = true
        · rcases (isMedSc_iff sc).mp hm with rfl | rfl | rfl
          · have : rootPaidPhys 15 = 594 ∧ rootPaidS6400 15 = 1854 := by decide
            omega
          · have : rootPaidPhys 19 = 1188 ∧ rootPaidS6400 19 = 3708 := by decide
            omega
          · have : rootPaidPhys 23 = 2376 ∧ rootPaidS6400 23 = 7416 := by decide
            omega
        · unfold rootPaidPhys rootPaidS6400
          simp only [show ¬ sc < 7 by omega, show sc ≠ 7 by omega, show sc ≠ 8 by omega,
            show sc ≠ 9 by omega, hm, Bool.false_eq_true, hsc48, ↓reduceIte]
          omega
    · omega
    · omega
    · obtain ⟨_, _, hbP, hbS, _⟩ := leafPaid_bounds_fin ⟨sc, hsc20⟩ ⟨t, ht7⟩ hk_pos
      exact ⟨hbP.trans (by omega), hbS.trans (by decide)⟩

theorem poolAlloc_le_mallocCost_slotted {req : Nat} (_h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD) :
    poolAllocPhys req ≤ mallocPhysCost req ∧
    poolAllocSlots6400 req ≤ 6400 * mallocSlotsCost req := by
  have hs_eq : mallocSlotsCost req = 32 := by unfold mallocSlotsCost; simp [hlt]
  refine ⟨?_, by rw [hs_eq]; unfold poolAllocSlots6400; repeat (first | split | omega)⟩
  by_cases h53k : req ≤ 53248
  · have hm131 : 131072 ≤ mallocPhysCost req := by
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
    unfold poolAllocPhys; repeat (first | split | omega)
  · let q := (req + 3) / 16
    have hq_bds : 3328 ≤ q ∧ q < 8191 := by unfold MMAP_THRESHOLD at hlt; omega
    have hstr : 32768 ≤ sizeClassStride (sizeToClass req) := by
      change 32768 ≤ sizeClassStride (sizeToClassFromQ q)
      have hu := sizeToClassFromQ_units_ge hq_bds.2
      have hst := units_le_stride_fin ⟨sizeToClassFromQ q, sizeToClassFromQ_lt_48 hq_bds.2⟩
      dsimp only at hst; omega
    have halign : ∀ x, x ≤ Arm64.pageAlignUp x := fun x => by
      change x ≤ (x + 4095) / 4096 * 4096; omega
    have hm1m : 1048576 ≤ mallocPhysCost req := by
      have ha := halign (Nat.max (req + 20) (32 * sizeClassStride (sizeToClass req) + 16))
      have hmx : 32 * sizeClassStride (sizeToClass req) + 16 ≤
          Nat.max (req + 20) (32 * sizeClassStride (sizeToClass req) + 16) := Nat.le_max_right _ _
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
    unfold MMAP_THRESHOLD at hlt; unfold poolAllocPhys; repeat (first | split | omega)

/-! ## 3. `commitUserAlloc` Bump Theorem (`commitUserAlloc_deser_bump`) -/

private theorem sumBelow_bump_mul {f : Nat → Nat} {u : Nat → Nat} {n k : Nat} (hk : k < n) :
    sumBelow (fun r => f r * (if r = k then u r + 1 else u r)) n =
      sumBelow (fun r => f r * u r) n + f k := by
  have hc : ∀ r < n, f r * (if r = k then u r + 1 else u r) =
      (if r = k then f r * u r + f k else f r * u r) := fun r _ => by
    by_cases he : r = k
    · subst he; simp [Nat.mul_add]
    · simp [he]
  rw [sumBelow_congr n hc, sumBelow_bump _ hk]

private theorem sumBelow2_bump_mul {f : Nat → Nat → Nat} {u : Nat → Nat → Nat}
    {c0 t0 : Nat} (hc0 : c0 < 20) (ht0 : t0 < 7) :
    sumBelow (fun t => sumBelow (fun c => f c t * (if c = c0 ∧ t = t0 then u c t + 1 else u c t)) 20) 7 =
      sumBelow (fun t => sumBelow (fun c => f c t * u c t) 20) 7 + f c0 t0 := by
  have houter : ∀ t < 7,
      sumBelow (fun c => f c t * (if c = c0 ∧ t = t0 then u c t + 1 else u c t)) 20 =
      (if t = t0 then sumBelow (fun c => f c t * u c t) 20 + f c0 t0
        else sumBelow (fun c => f c t * u c t) 20) := fun t _ => by
    by_cases het : t = t0
    · rw [het]; simp only [↓reduceIte, and_true]; exact sumBelow_bump_mul hc0
    · simp only [het, ↓reduceIte, and_false]
  rw [sumBelow_congr 7 houter, sumBelow_bump _ ht0]

set_option maxHeartbeats 400000 in
theorem commitUserAlloc_deser_bump {gid0 ma0 sc req off : Nat}
    {tagOf1 : Nat → Nat} {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {st' : MallocngState} {gPos : Nat} (hgPos : gPos < st'.groups.length)
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hidx : ctz32Pure (st'.groups[gPos]'hgPos).availMask < (st'.groups[gPos]'hgPos).slots.length)
    (hsl_free : (st'.groups[gPos]'hgPos).slots[ctz32Pure (st'.groups[gPos]'hgPos).availMask]'hidx = .free hdr3)
    (hg_sc : (st'.groups[gPos]'hgPos).sc = sc) (hsc48 : sc < 48)
    (hwf1 : NewGroupWf gid0 st') (hnc1 : NewSlotNewChild gid0 st')
    (htwf1 : SlotTagWf gid0 tagOf1 st') (hcaps1 : DeserCapsOk gid0 tagOf1 ru cuL cu15 cu19 m63Paid st')
    (hmc1 : 101 * ((st'.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6) :
    let g := st'.groups[gPos]'hgPos
    let g' : GroupDesc := { g with
      availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
      slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    let st'' := commitUserAllocState st' gPos g'
    NewGroupWf gid0 st'' ∧
    NewSlotNewChild gid0 st'' ∧
    SlotTagWf gid0 tagOf1 st'' ∧
    ∃ (ru' : Nat → Nat) (cuL' : Nat → Nat → Nat) (cu15' : Nat → Nat) (cu19' dP dS : Nat),
      DeserCapsOk gid0 tagOf1 ru' cuL' cu15' cu19' m63Paid st'' ∧
      101 * ((st''.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru' cuL' cu15' cu19' m63Paid + 6 ∧
      capsPaidPhys ru' cuL' cu15' cu19' m63Paid = capsPaidPhys ru cuL cu15 cu19 m63Paid + dP ∧
      capsPaidS6400 ru' cuL' cu15' cu19' m63Paid = capsPaidS6400 ru cuL cu15 cu19 m63Paid + dS ∧
      BumpDelta sc dP dS := by
  let idx := ctz32Pure (st'.groups[gPos]'hgPos).availMask
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
  let st'' := commitUserAllocState st' gPos g'
  have hgs'' : st''.groups = st'.groups.set gPos g' := rfl
  have hg'_len : g'.slots.length = g.slots.length := by dsimp only [g']; rw [List.length_set]
  have hg'_user : groupUserSlots g' = groupUserSlots g + 1 := by
    unfold groupUserSlots; dsimp only [g']
    exact filter_set_false_to_true isUserSlot g.slots hidx (by dsimp only [g]; rw [hsl_free]; rfl) rfl
  have hwf'' : NewGroupWf gid0 st'' := by
    refine ⟨fun x hx => ?_, fun x hx hge h48 => ?_⟩
    · rw [hgs''] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf1.1 x hin
      · exact hwf1.1 g (List.getElem_mem hgPos)
    · rw [hgs''] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact hwf1.2 x hin hge h48
      · have hp := hwf1.2 g (List.getElem_mem hgPos) hge h48
        refine ⟨hg'_len ▸ hp.1, fun sl hsl hns => ?_, hg'_len ▸ hp.2.2.1, hg'_len ▸ hp.2.2.2⟩
        dsimp only [g'] at hsl ⊢
        rcases List.mem_or_eq_of_mem_set hsl with hin | rfl
        · exact hp.2.1 sl hin hns
        · cases hns
  have hnc'' : NewSlotNewChild gid0 st'' := by
    intro px hpx hge k hk cgid r o heq
    rw [hgs''] at hpx; rcases List.mem_or_eq_of_mem_set hpx with hin | rfl
    · exact hnc1 px hin hge k hk cgid r o heq
    · by_cases hki : k = idx
      · subst hki; dsimp only [g'] at heq; rw [List.getElem_set_self] at heq; nomatch heq
      · have hk0 : k < g.slots.length := by rwa [hg'_len] at hk
        have heq0 : g.slots[k]'hk0 = .nestedGroup cgid r o := by
          dsimp only [g'] at heq; rwa [List.getElem_set_ne (Ne.symm hki)] at heq
        exact hnc1 g (List.getElem_mem hgPos) hge k hk0 cgid r o heq0
  have htwf'' : SlotTagWf gid0 tagOf1 st'' := by
    refine ⟨fun x hx hge hmp0 => ?_, fun px hpx hge cgid preq0 off0 hm => ?_⟩
    · rw [hgs''] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | rfl
      · exact htwf1.1 x hin hge hmp0
      · rw [hg'_len]; exact htwf1.1 g (List.getElem_mem hgPos) hge hmp0
    · rw [hgs''] at hpx; rcases List.mem_or_eq_of_mem_set hpx with hin | rfl
      · exact htwf1.2 px hin hge cgid preq0 off0 hm
      · have hct_eq : childTag g' (tagOf1 g'.groupId) = childTag g (tagOf1 g.groupId) := by
          unfold childTag; rw [hg'_len]
        rw [hct_eq]; dsimp only [g'] at hm
        rcases List.mem_or_eq_of_mem_set hm with hin | heq_sl
        · exact htwf1.2 g (List.getElem_mem hgPos) hge cgid preq0 off0 hin
        · nomatch heq_sl
  have hlen_eq : ∀ p : GroupDesc → Bool, p g' = p g →
      (st''.groups.filter p).length = (st'.groups.filter p).length := fun p hp =>
    set_filter_len_eq st'.groups hgPos g' p hp
  have h63'' : mmap63NewCount gid0 st'' = mmap63NewCount gid0 st' := hlen_eq _ rfl
  have hrp'' : ∀ r, newRootPhysAt gid0 r st'' = newRootPhysAt gid0 r st' := fun r =>
    set_filter_sum_eq st'.groups hgPos g' (isNewRootAt gid0 r) GroupDesc.physBytes rfl rfl
  have hrc'' : ∀ r, newRootCountAt gid0 r st'' = newRootCountAt gid0 r st' := fun r => hlen_eq _ rfl
  have hlc'' : ∀ c t, newLeafCountAt gid0 tagOf1 c t st'' = newLeafCountAt gid0 tagOf1 c t st' := fun _ _ => hlen_eq _ rfl
  have h15c'' : ∀ t, newNested15CountAt gid0 tagOf1 t st'' = newNested15CountAt gid0 tagOf1 t st' := fun _ => hlen_eq _ rfl
  have h19c'' : newNested19Count gid0 st'' = newNested19Count gid0 st' := hlen_eq _ rfl
  have hru_bump : ∀ r, newRootUserAt gid0 r st'' = newRootUserAt gid0 r st' + (if isNewRootAt gid0 r g then 1 else 0) :=
    fun r => filter_map_set_bump1 st'.groups hgPos g' (isNewRootAt gid0 r) groupUserSlots rfl hg'_user
  have hlu_bump : ∀ c t, newLeafUserAt gid0 tagOf1 c t st'' = newLeafUserAt gid0 tagOf1 c t st' +
      (if isNewLeafAt gid0 tagOf1 c t g then 1 else 0) :=
    fun c t => filter_map_set_bump1 st'.groups hgPos g' (isNewLeafAt gid0 tagOf1 c t) groupUserSlots rfl hg'_user
  have h15u_bump : ∀ t, newNested15UserAt gid0 tagOf1 t st'' = newNested15UserAt gid0 tagOf1 t st' +
      (if isNewNested15At gid0 tagOf1 t g then 1 else 0) :=
    fun t => filter_map_set_bump1 st'.groups hgPos g' (isNewNested15At gid0 tagOf1 t) groupUserSlots rfl hg'_user
  have h19u_bump : newNested19User gid0 st'' = newNested19User gid0 st' + (if isNewNested19 gid0 g then 1 else 0) :=
    filter_map_set_bump1 st'.groups hgPos g' (isNewNested19 gid0) groupUserSlots rfl hg'_user
  refine ⟨hwf'', hnc'', htwf'', ?_⟩
  by_cases hg_ge : gid0 ≤ g.groupId
  · by_cases hg_mp : 0 < g.mapPages
    · let ru' := fun r => if r = sc then ru r + 1 else ru r
      have hmono := caps_max_mono (ru := ru) (ru' := ru') (cuL := cuL) (cuL' := cuL)
        (cu15 := cu15) (cu15' := cu15) (cu19 := cu19) (cu19' := cu19) (m63 := m63Paid) (m63' := m63Paid)
        (fun r => by dsimp only [ru']; split <;> omega) (fun _ _ => Nat.le_refl _)
        (fun _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have h7_sc : 7 ≤ sc := hg_sc ▸ ((hwf1.2 g (List.getElem_mem hgPos) hg_ge (hg_sc ▸ hsc48)).2.2.2 hg_mp).1
      refine ⟨ru', cuL, cu15, cu19, rootPaidPhys sc, rootPaidS6400 sc, ?_,
        Nat.le_trans hmc1 (Nat.add_le_add_right hmono.2.2.2.2.2 6),
        by unfold capsPaidPhys; dsimp only [ru']; rw [sumBelow_bump_mul hsc48]; omega,
        by unfold capsPaidS6400; dsimp only [ru']; rw [sumBelow_bump_mul hsc48]; omega,
        Or.inr (Or.inl ⟨h7_sc, rfl, rfl⟩)⟩
      refine ⟨h63'' ▸ hcaps1.1, fun r hr => ?_, fun c hc t ht => ?_, fun t ht => ?_,
        ?_, h19c'' ▸ hcaps1.2.2.2.2.2.1, fun r hr ho => ?_, fun r hr => ?_⟩
      · rw [hru_bump r]; dsimp only [ru']
        by_cases he : r = sc
        · subst he; have := hcaps1.2.1 r hr; simp only [↓reduceIte]; split <;> omega
        · have hf : isNewRootAt gid0 r g = false := by
            unfold isNewRootAt; dsimp only [g]; rw [hg_sc, beq_false_of_ne (Ne.symm he), Bool.and_false]
          simp [he, hf, hcaps1.2.1 r hr]
      · rw [hlu_bump c t, hlc'' c t]
        have hf : isNewLeafAt gid0 tagOf1 c t g = false := by unfold isNewLeafAt; simp [Nat.ne_of_gt hg_mp]
        simp [hf]; exact hcaps1.2.2.1 c hc t ht
      · rw [h15u_bump t, h15c'' t]
        have hf : isNewNested15At gid0 tagOf1 t g = false := by unfold isNewNested15At; simp [Nat.ne_of_gt hg_mp]
        simp [hf]; exact hcaps1.2.2.2.1 t ht
      · rw [h19u_bump]
        have hf : isNewNested19 gid0 g = false := by unfold isNewNested19; simp [Nat.ne_of_gt hg_mp]
        simp [hf]; exact hcaps1.2.2.2.2.1
      · rw [hrp'' r, hrc'' r]
        obtain ⟨p1, p2, p3⟩ := hcaps1.2.2.2.2.2.2.1 r hr ho
        have hle_r : ru r ≤ ru' r := by dsimp only [ru']; split <;> omega
        have m1 := Nat.mul_le_mul_left (otherSlotPhys r) hle_r
        have m2 := Nat.mul_le_mul_left (otherSlotS6400 r) hle_r
        have m3 := hmono.2.2.2.2.1 r
        exact ⟨by omega, by omega, by omega⟩
      · rw [hrp'' r]
        exact Nat.le_trans (hcaps1.2.2.2.2.2.2.2 r hr)
          (Nat.add_le_add_right (Nat.mul_le_mul_left (medSlotWeight r) (hmono.2.2.2.1 r)) _)
    · have hg_mp0 : g.mapPages = 0 := by omega
      have hru'' : ∀ r, newRootUserAt gid0 r st'' = newRootUserAt gid0 r st' := fun r => by
        rw [hru_bump r]; have hf : isNewRootAt gid0 r g = false := by unfold isNewRootAt; simp [hg_mp0]
        simp [hf]
      have hg_wf0 := (hwf1.2 g (List.getElem_mem hgPos) hg_ge (hg_sc ▸ hsc48)).2.2.1 hg_mp0
      have hsc19_le : sc ≤ 19 := hg_sc ▸ hg_wf0.1
      by_cases h19 : sc = 19
      · let cu19' := cu19 + 1
        have hmono := caps_max_mono (ru := ru) (ru' := ru) (cuL := cuL) (cuL' := cuL)
          (cu15 := cu15) (cu15' := cu15) (cu19 := cu19) (cu19' := cu19') (m63 := m63Paid) (m63' := m63Paid)
          (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _) (by omega) (Nat.le_refl _)
        refine ⟨ru, cuL, cu15, cu19', 1188, 3708, ?_,
          Nat.le_trans hmc1 (Nat.add_le_add_right hmono.2.2.2.2.2 6),
          by unfold capsPaidPhys; dsimp only [cu19']; omega,
          by unfold capsPaidS6400; dsimp only [cu19']; omega,
          Or.inr (Or.inr (Or.inl ⟨h19, rfl, rfl⟩))⟩
        refine ⟨h63'' ▸ hcaps1.1, fun r hr => hru'' r ▸ hcaps1.2.1 r hr,
          fun c hc t ht => ?_, fun t ht => ?_, ?_, ?_,
          fun r hr ho => by rw [hrp'' r, hrc'' r]; exact hcaps1.2.2.2.2.2.2.1 r hr ho,
          fun r hr => by
            rw [hrp'' r]; exact Nat.le_trans (hcaps1.2.2.2.2.2.2.2 r hr)
              (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmono.2.2.2.1 r)) _)⟩
        · rw [hlu_bump c t, hlc'' c t]
          have hf : isNewLeafAt gid0 tagOf1 c t g = false := by
            unfold isNewLeafAt; dsimp only [g]; rw [hg_sc, h19]
            by_cases hc19 : c = 19
            · subst hc19; simp
            · simp [beq_false_of_ne (Ne.symm hc19)]
          simp [hf]; exact hcaps1.2.2.1 c hc t ht
        · rw [h15u_bump t, h15c'' t]
          have hf : isNewNested15At gid0 tagOf1 t g = false := by
            unfold isNewNested15At; dsimp only [g]; rw [hg_sc, h19]; simp
          simp [hf]; exact hcaps1.2.2.2.1 t ht
        · rw [h19u_bump]; have := hcaps1.2.2.2.2.1; dsimp only [cu19']; split <;> omega
        · rw [h19c'']; exact Nat.le_trans hcaps1.2.2.2.2.2.1 hmono.2.2.1
      · by_cases h15 : sc = 15
        · let t0 := tagOf1 g.groupId
          have ht_props := htwf1.1 g (List.getElem_mem hgPos) hg_ge hg_mp0
          have hg15 := hg_wf0.2.2.2.2.1 (hg_sc.trans h15)
          have ht_in : t0 ∈ ([4, 5, 6] : List Nat) := by
            obtain ⟨ht7, ht_psc⟩ := ht_props
            unfold tagParentSc at ht_psc
            have hge4 : 4 ≤ t0 := by
              rcases hg15 with ⟨_, hp19⟩ | ⟨_, hp23⟩
              · rw [← ht_psc] at hp19; split at hp19 <;> (try split at hp19) <;> dsimp only [t0] <;> omega
              · rw [← ht_psc] at hp23; split at hp23 <;> (try split at hp23) <;> dsimp only [t0] <;> omega
            simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [t0] at hge4 ⊢; omega
          let cu15' := fun t => if t = t0 then cu15 t + 1 else cu15 t
          have hmono := caps_max_mono (ru := ru) (ru' := ru) (cuL := cuL) (cuL' := cuL)
            (cu15 := cu15) (cu15' := cu15') (cu19 := cu19) (cu19' := cu19) (m63 := m63Paid) (m63' := m63Paid)
            (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
            (fun t => by dsimp only [cu15']; split <;> omega) (Nat.le_refl _) (Nat.le_refl _)
          have hsum15 : cu15' 4 + cu15' 5 + cu15' 6 = cu15 4 + cu15 5 + cu15 6 + 1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
            dsimp only [cu15']; rcases ht_in with h | h | h <;> rw [h] <;> simp <;> omega
          refine ⟨ru, cuL, cu15', cu19, 594, 1854, ?_,
            Nat.le_trans hmc1 (Nat.add_le_add_right hmono.2.2.2.2.2 6),
            by unfold capsPaidPhys; rw [hsum15]; omega,
            by unfold capsPaidS6400; rw [hsum15]; omega,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨h15, rfl, rfl⟩)))⟩
          refine ⟨h63'' ▸ hcaps1.1, fun r hr => hru'' r ▸ hcaps1.2.1 r hr,
            fun c hc t ht => ?_, fun t ht => ?_, ?_, ?_,
            fun r hr ho => by rw [hrp'' r, hrc'' r]; exact hcaps1.2.2.2.2.2.2.1 r hr ho,
            fun r hr => by
              rw [hrp'' r]; exact Nat.le_trans (hcaps1.2.2.2.2.2.2.2 r hr)
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmono.2.2.2.1 r)) _)⟩
          · rw [hlu_bump c t, hlc'' c t]
            have hf : isNewLeafAt gid0 tagOf1 c t g = false := by
              unfold isNewLeafAt; dsimp only [g]; rw [hg_sc, h15]
              by_cases hc15 : c = 15
              · subst hc15; simp
              · simp [beq_false_of_ne (Ne.symm hc15)]
            simp [hf]; exact hcaps1.2.2.1 c hc t ht
          · rw [h15u_bump t, h15c'' t]
            obtain ⟨b1, b2⟩ := hcaps1.2.2.2.1 t ht
            refine ⟨?_, Nat.le_trans b2 (hmono.2.1 t)⟩
            dsimp only [cu15']
            by_cases he : t = t0
            · subst he; simp only [↓reduceIte]; split <;> omega
            · have hf : isNewNested15At gid0 tagOf1 t g = false := by
                unfold isNewNested15At; dsimp only [t0] at he; simp [Ne.symm he]
              simp [he, hf, b1]
          · rw [h19u_bump]
            have hf : isNewNested19 gid0 g = false := by
              unfold isNewNested19; dsimp only [g]; rw [hg_sc, h15]; simp
            simp [hf]; exact hcaps1.2.2.2.2.1
          · rw [h19c'']; exact Nat.le_trans hcaps1.2.2.2.2.2.1 hmono.2.2.1
        · let t0 := tagOf1 g.groupId
          obtain ⟨ht7, ht_psc⟩ := htwf1.1 g (List.getElem_mem hgPos) hg_ge hg_mp0
          have hsc20 : sc < 20 := by omega
          have hk_pos : 0 < minCntTo sc (tagParentSc t0) := by
            dsimp only [t0]; rw [ht_psc, ← hg_sc]
            exact (hg_wf0.2.2.2.2.2.2 (hg_sc ▸ h15) (hg_sc ▸ h19)).1
          let cuL' := fun c t => if c = sc ∧ t = t0 then cuL c t + 1 else cuL c t
          have hmono := caps_max_mono (ru := ru) (ru' := ru) (cuL := cuL) (cuL' := cuL')
            (cu15 := cu15) (cu15' := cu15) (cu19 := cu19) (cu19' := cu19) (m63 := m63Paid) (m63' := m63Paid)
            (fun _ => Nat.le_refl _) (fun c t => by dsimp only [cuL']; split <;> omega)
            (fun _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
          refine ⟨ru, cuL', cu15, cu19, leafPaidPhys sc t0, leafPaidS6400 sc t0, ?_,
            Nat.le_trans hmc1 (Nat.add_le_add_right hmono.2.2.2.2.2 6),
            by unfold capsPaidPhys; dsimp only [cuL', t0]; rw [sumBelow2_bump_mul hsc20 ht7]; omega,
            by unfold capsPaidS6400; dsimp only [cuL', t0]; rw [sumBelow2_bump_mul hsc20 ht7]; omega,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨t0, ht7, hsc20, h15, h19, hk_pos, rfl, rfl⟩)))⟩
          refine ⟨h63'' ▸ hcaps1.1, fun r hr => hru'' r ▸ hcaps1.2.1 r hr,
            fun c hc t ht => ?_, fun t ht => ?_, ?_, ?_,
            fun r hr ho => by rw [hrp'' r, hrc'' r]; exact hcaps1.2.2.2.2.2.2.1 r hr ho,
            fun r hr => by
              rw [hrp'' r]; exact Nat.le_trans (hcaps1.2.2.2.2.2.2.2 r hr)
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmono.2.2.2.1 r)) _)⟩
          · rw [hlu_bump c t, hlc'' c t]
            obtain ⟨b1, b2⟩ := hcaps1.2.2.1 c hc t ht
            refine ⟨?_, Nat.le_trans b2 (hmono.1 c t)⟩
            dsimp only [cuL']
            by_cases he : c = sc ∧ t = t0
            · rcases he with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; split <;> omega
            · simp only [he, ↓reduceIte]
              have hf : isNewLeafAt gid0 tagOf1 c t g = false := by
                unfold isNewLeafAt; dsimp only [g]
                by_cases hc_eq : c = sc
                · rw [hg_sc, hc_eq, beq_false_of_ne (fun h => he ⟨hc_eq, h.symm⟩), Bool.and_false]
                · rw [hg_sc, beq_false_of_ne (Ne.symm hc_eq)]; simp only [Bool.and_false, Bool.false_and]
              simp [hf, b1]
          · rw [h15u_bump t, h15c'' t]
            obtain ⟨b1, b2⟩ := hcaps1.2.2.2.1 t ht
            have hf : isNewNested15At gid0 tagOf1 t g = false := by
              unfold isNewNested15At; dsimp only [g]; rw [hg_sc]; simp [h15]
            simp [hf]; exact ⟨b1, Nat.le_trans b2 (hmono.2.1 t)⟩
          · rw [h19u_bump]
            have hf : isNewNested19 gid0 g = false := by
              unfold isNewNested19; dsimp only [g]; rw [hg_sc]; simp [h19]
            simp [hf]; exact hcaps1.2.2.2.2.1
          · rw [h19c'']; exact Nat.le_trans hcaps1.2.2.2.2.2.1 hmono.2.2.1
  · have hng_f : decide (gid0 ≤ g.groupId) = false := decide_eq_false hg_ge
    refine ⟨ru, cuL, cu15, cu19, 0, 0, ?_, hmc1, by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hru'' : ∀ r, newRootUserAt gid0 r st'' = newRootUserAt gid0 r st' := fun r => by
      rw [hru_bump r]; simp [show isNewRootAt gid0 r g = false by unfold isNewRootAt; simp [hng_f]]
    have hlu'' : ∀ c t, newLeafUserAt gid0 tagOf1 c t st'' = newLeafUserAt gid0 tagOf1 c t st' := fun c t => by
      rw [hlu_bump c t]; simp [show isNewLeafAt gid0 tagOf1 c t g = false by unfold isNewLeafAt; simp [hng_f]]
    have h15u'' : ∀ t, newNested15UserAt gid0 tagOf1 t st'' = newNested15UserAt gid0 tagOf1 t st' := fun t => by
      rw [h15u_bump t]; simp [show isNewNested15At gid0 tagOf1 t g = false by unfold isNewNested15At; simp [hng_f]]
    have h19u'' : newNested19User gid0 st'' = newNested19User gid0 st' := by
      rw [h19u_bump]; simp [show isNewNested19 gid0 g = false by unfold isNewNested19; simp [hng_f]]
    refine ⟨h63'' ▸ hcaps1.1, fun r hr => hru'' r ▸ hcaps1.2.1 r hr,
      fun c hc t ht => by rw [hlu'' c t, hlc'' c t]; exact hcaps1.2.2.1 c hc t ht,
      fun t ht => by rw [h15u'' t, h15c'' t]; exact hcaps1.2.2.2.1 t ht,
      h19u'' ▸ hcaps1.2.2.2.2.1, h19c'' ▸ hcaps1.2.2.2.2.2.1,
      fun r hr ho => by rw [hrp'' r, hrc'' r]; exact hcaps1.2.2.2.2.2.2.1 r hr ho,
      fun r hr => hrp'' r ▸ hcaps1.2.2.2.2.2.2.2 r hr⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc5d2
