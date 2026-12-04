/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Generated.GetDecomp
import ProofLib.VDec.IR.SimdLib
import ProofLib.VDec.Extract.Bridge

/-!
# Machine Verification of `hashbrown_get` (`CaseStudies.Hashbrown.Proofs.Get`)

Verifies `hashbrown_get(&map, k)` against `hbGetSpec` via `ProofLib.VDec.Extract`:
- Fast exit (`items == 0`): returns `x0 = 0` immediately (`m = []`, so `cliMapLookup k m = none`).
- Triangular 8-byte NEON probe loop in `hbGetPureFuel` (`cmeq8b` on `h2Tag k`, `0x8080808080808080`
  bitmask inner loop over `rbit64 + clz64` reading key `[x13, #-0x10]` and value `[x13, #-0x8]`
  on match, and `cmeq8b + umaxv8b` `TAG_EMPTY` termination check), lifted to `AbiCallOk` via
  `VDec.Extract.liftFnAtom_pure_pairRel_sound`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
open VDec.IR VDec.Lift VDec.Extract

/-! ## 1. Pure Probe-Termination, Refinement, & Arithmetic Lemmas -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (k', v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem cliMapLookup_empty_of_items_zero {entries : List BucketEntry}
    {growthLeft : Nat} {m : CliMap} (k : BitVec 64)
    (hinv : SwissTableInv entries growthLeft 0)
    (href : RefinesAssocMap entries m) :
    cliMapLookup k m = none := by
  have hcnt : entries.countP BucketEntry.isFull = 0 := by
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hitems, _⟩
    · rfl
    · exact hitems.symm
  have hmlen : m.length = 0 := href.2.1.symm.trans hcnt
  cases m with
  | nil => rfl
  | cons _ _ => simp at hmlen

private theorem bucketEntry_count_partition :
    ∀ xs : List BucketEntry,
      xs.length =
        xs.countP BucketEntry.isFull +
        xs.countP BucketEntry.isDeleted +
        xs.countP BucketEntry.isEmpty
  | [] => rfl
  | x :: xs => by
    have ih := bucketEntry_count_partition xs
    cases x <;>
      simp [List.countP_cons, BucketEntry.isFull, BucketEntry.isDeleted, BucketEntry.isEmpty] <;>
      omega

private theorem exists_getElem_of_countP_pos {p : BucketEntry → Bool} :
    ∀ xs : List BucketEntry, 0 < xs.countP p →
      ∃ idx : Nat, idx < xs.length ∧ ∃ e, xs[idx]? = some e ∧ p e = true
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : p x = true
    · exact ⟨0, by simp, x, rfl, hx⟩
    · simp only [List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hi, e, hget, hpe⟩ := exists_getElem_of_countP_pos xs h
      exact ⟨i + 1, by simp; omega, e, hget, hpe⟩

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  unfold fullCapacity
  split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by
        match k with
        | 0 | 1 | 2 | 3 => omega
        | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
      omega

private theorem exists_empty_bucket {entries : List BucketEntry} {k growthLeft items : Nat}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k)
    (hitems : items = entries.countP BucketEntry.isFull)
    (hcap : items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k)) :
    ∃ eIdx : Nat, eIdx < 2 ^ k ∧ entries[eIdx]? = some .empty := by
  have hpart := bucketEntry_count_partition entries
  have hlt := fullCapacity_lt_pow2 hk2
  have hpos : 0 < entries.countP BucketEntry.isEmpty := by omega
  obtain ⟨idx, hidx, e, hget, he⟩ := exists_getElem_of_countP_pos entries hpos
  cases e with
  | empty => exact ⟨idx, by omega, hget⟩
  | deleted => simp [BucketEntry.isEmpty] at he
  | full _ _ => simp [BucketEntry.isEmpty] at he

private theorem hensel_tri_identity (s d : Nat) :
    4 * (s + 1 + 2 * d) * (s + 2 + 2 * d) =
      4 * s * (s + 1) + 8 * (s + 1 + d) + 16 * (s + 1 + d) * d := by
  have h1 : (s + 1 + 2 * d) * (s + 2 + 2 * d) =
      s * (s + 1) + 2 * (s + 1 + d) + 4 * (s + 1 + d) * d := by
    have hds1 : 2 * d * s = 2 * (s * d) := by rw [Nat.mul_assoc, Nat.mul_comm d s]
    have hds2 : s * (2 * d) = 2 * (s * d) := by rw [Nat.mul_comm s (2 * d), hds1]
    have hdd1 : 2 * d * (2 * d) = 4 * (d * d) := by
      calc 2 * d * (2 * d) = 2 * (d * (2 * d)) := Nat.mul_assoc 2 d (2 * d)
        _ = 2 * (2 * (d * d)) := by rw [← Nat.mul_assoc d 2 d, Nat.mul_comm d 2, Nat.mul_assoc]
        _ = 4 * (d * d) := by rw [← Nat.mul_assoc]
    have h4sd : 4 * s * d = 4 * (s * d) := Nat.mul_assoc 4 s d
    have h4dd : 4 * d * d = 4 * (d * d) := Nat.mul_assoc 4 d d
    simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_one, Nat.one_mul,
               hds1, hds2, hdd1, h4sd, h4dd]
    omega
  calc
    4 * (s + 1 + 2 * d) * (s + 2 + 2 * d)
      = 4 * ((s + 1 + 2 * d) * (s + 2 + 2 * d)) := Nat.mul_assoc _ _ _
    _ = 4 * (s * (s + 1) + 2 * (s + 1 + d) + 4 * (s + 1 + d) * d) := by rw [h1]
    _ = 4 * s * (s + 1) + 8 * (s + 1 + d) + 16 * (s + 1 + d) * d := by
          simp only [Nat.left_distrib, ← Nat.mul_assoc]

private theorem exists_tri_step_mod :
    ∀ (m q : Nat), q < 2 ^ m →
      ∃ s : Nat, s < 2 ^ m ∧ (4 * s * (s + 1)) % (8 * 2 ^ m) = 8 * q
  | 0, q, hq => ⟨0, by omega, by simp [show q = 0 by omega]⟩
  | m + 1, q, hq => by
    have hH_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    obtain ⟨s, hs, hmod⟩ := exists_tri_step_mod m (q % 2 ^ m) (Nat.mod_lt q hH_pos)
    have hdiv := (Nat.div_add_mod (4 * s * (s + 1)) (8 * 2 ^ m)).symm
    rw [hmod] at hdiv
    let c := (4 * s * (s + 1)) / (8 * 2 ^ m)
    have hq_cases : q = q % 2 ^ m ∨ q = q % 2 ^ m + 2 ^ m := by
      by_cases hlt : q < 2 ^ m
      · left; exact (Nat.mod_eq_of_lt hlt).symm
      · right
        have hsub : q - 2 ^ m < 2 ^ m := by omega
        have hq_eq : q = (q - 2 ^ m) + 2 ^ m * 1 := by omega
        have hqm : q % 2 ^ m = q - 2 ^ m := by
          conv => lhs; rw [hq_eq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
        omega
    have hs_mod :
        (4 * s * (s + 1)) % (8 * 2 ^ (m + 1)) = 8 * (q % 2 ^ m) ∨
        (4 * s * (s + 1)) % (8 * 2 ^ (m + 1)) = 8 * (q % 2 ^ m) + 8 * 2 ^ m := by
      rw [hpow]
      have h16 : 8 * (2 * 2 ^ m) = 16 * 2 ^ m := by omega
      rw [h16, hdiv]
      let k := c / 2
      have hmul2 : 8 * 2 ^ m * (2 * k) = (16 * 2 ^ m) * k := by
        rw [← Nat.mul_assoc, show 8 * 2 ^ m * 2 = 16 * 2 ^ m by omega]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hc2 with hc0 | hc1
      · left
        have hc_eq : c = 2 * k := by omega
        have heq : 8 * 2 ^ m * c + 8 * (q % 2 ^ m) = 8 * (q % 2 ^ m) + (16 * 2 ^ m) * k := by
          rw [hc_eq, hmul2]; omega
        rw [heq, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
      · right
        have hc_eq : c = 2 * k + 1 := by omega
        have heq : 8 * 2 ^ m * c + 8 * (q % 2 ^ m) =
            (8 * (q % 2 ^ m) + 8 * 2 ^ m) + (16 * 2 ^ m) * k := by
          rw [hc_eq, Nat.left_distrib, Nat.mul_one, hmul2]; omega
        rw [heq, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
    let d := 2 ^ m - 1 - s
    have hH_eq : 2 ^ m = s + 1 + d := by omega
    let s' := 2 ^ (m + 1) - 1 - s
    have hs'_lt : s' < 2 ^ (m + 1) := by omega
    have hs'_eq1 : s' = s + 1 + 2 * d := by omega
    have hs'_eq2 : s' + 1 = s + 2 + 2 * d := by omega
    have hs'_tri :
        (4 * s' * (s' + 1)) % (8 * 2 ^ (m + 1)) =
          (4 * s * (s + 1) + 8 * 2 ^ m) % (8 * 2 ^ (m + 1)) := by
      rw [hs'_eq2, hs'_eq1, hensel_tri_identity s d, ← hH_eq, hpow]
      have h16 : 8 * (2 * 2 ^ m) = 16 * 2 ^ m := by omega
      rw [h16, Nat.add_mul_mod_self_left]
    rcases hq_cases with hq0 | hq1
    · rcases hs_mod with hm0 | hm1
      · exact ⟨s, by omega, by rw [hm0, ← hq0]⟩
      · refine ⟨s', hs'_lt, ?_⟩
        rw [hs'_tri, ← Nat.mod_add_mod, hm1, hpow]
        have hlt : 8 * q < 8 * (2 * 2 ^ m) := by omega
        have heq : 8 * (q % 2 ^ m) + 8 * 2 ^ m + 8 * 2 ^ m = 8 * q + (8 * (2 * 2 ^ m)) * 1 := by
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rcases hs_mod with hm0 | hm1
      · refine ⟨s', hs'_lt, ?_⟩
        rw [hs'_tri, ← Nat.mod_add_mod, hm0, hpow]
        have hlt : 8 * q < 8 * (2 * 2 ^ m) := by omega
        have heq : 8 * (q % 2 ^ m) + 8 * 2 ^ m = 8 * q := by omega
        rw [heq, Nat.mod_eq_of_lt hlt]
      · exact ⟨s, by omega, by rw [hm1]; omega⟩

private theorem exists_probe_empty_group {entries : List BucketEntry} {k growthLeft items : Nat}
    (hash : BitVec 64)
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k)
    (hitems : items = entries.countP BucketEntry.isFull)
    (hcap : items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k)) :
    ∃ step lane : Nat,
      step < 2 ^ k ∧ lane < 8 ∧
      groupLaneByte entries (probeGroupPos hash (2 ^ k) step) lane = TAG_EMPTY := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    change ∃ step lane : Nat,
      step < 4 ∧ lane < 8 ∧ groupLaneByte entries (probeGroupPos hash 4 step) lane = TAG_EMPTY
    let pos := probeGroupPos hash 4 0
    have hpos : pos < 4 := Nat.mod_lt _ (by omega)
    refine ⟨0, 4 - pos, by omega, by omega, ?_⟩
    exact groupLaneByte_of_four_pad hlen (by omega) (by omega)
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨eIdx, heIdx, hget⟩ := exists_empty_bucket hk2 hlen hitems hcap
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hpow : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; omega
    have hM_pos : 0 < 8 * 2 ^ m := by have := Nat.two_pow_pos m; omega
    let h0 := hash.toNat % (8 * 2 ^ m)
    have hh0 : h0 < 8 * 2 ^ m := Nat.mod_lt _ hM_pos
    let diff := (eIdx + 8 * 2 ^ m - h0) % (8 * 2 ^ m)
    have hdiff : diff < 8 * 2 ^ m := Nat.mod_lt _ hM_pos
    let q := diff / 8
    let lane := diff % 8
    have hq_lt : q < 2 ^ m := by omega
    have hlane_lt : lane < 8 := by omega
    obtain ⟨s, hs, htri⟩ := exists_tri_step_mod m q hq_lt
    refine ⟨s, lane, by rw [hpow]; omega, hlane_lt, ?_⟩
    have hidx_eq :
        (probeGroupPos hash (2 ^ (m + 3)) s + lane) % (2 ^ (m + 3)) = eIdx := by
      unfold probeGroupPos
      rw [hpow] at heIdx ⊢
      let M := 8 * 2 ^ m
      have hred : ((hash.toNat + 4 * s * (s + 1)) % M + lane) % M = (h0 + diff) % M := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod,
            show hash.toNat % M = h0 from rfl,
            Nat.add_mod (4 * s * (s + 1)) lane M, htri,
            Nat.mod_eq_of_lt (show lane < M by omega),
            show 8 * q + lane = diff by omega,
            Nat.mod_eq_of_lt hdiff]
      rw [hred]
      by_cases hle : h0 ≤ eIdx
      · have hdiff_eq : diff = eIdx - h0 := by
          have heq : eIdx + M - h0 = (eIdx - h0) + M * 1 := by omega
          change (eIdx + M - h0) % M = eIdx - h0
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hdiff_eq, show h0 + (eIdx - h0) = eIdx by omega, Nat.mod_eq_of_lt heIdx]
      · have hdiff_eq : diff = eIdx + M - h0 := by
          change (eIdx + M - h0) % M = eIdx + M - h0
          exact Nat.mod_eq_of_lt (by omega)
        rw [hdiff_eq, show h0 + (eIdx + M - h0) = eIdx + M * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heIdx]
    have hnot_four : 2 ^ (m + 3) ≠ 4 := by rw [hpow]; have := Nat.two_pow_pos m; omega
    unfold groupLaneByte
    simp only [hlen, hnot_four, false_and, ↓reduceIte, hidx_eq, hget]
    rfl

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    have hassoc : assocLookup key m = some val := (assocLookup_eq_cliMapLookup key m).trans hlook
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hassoc
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _htStep_lt, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ :=
        hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte
          simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]
          rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem allocated_of_items_ne_zero_get {entries : List BucketEntry}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : items ≠ 0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
  rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact absurd h0 hne
  · exact ⟨k, hk2, hk30, hlen⟩

/-! ## 2. BitVector Bridge Lemmas -/

private theorem word64OfBytesLE_readSlice {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0 = leWord64 bs off := by
  rw [show Carbon.Pure.readSlice bs off 8 = leBytes64 (leWord64 bs off) from
    (Carbon.Pure.leBytes64_word64OfBytesLE hbnd).symm]
  exact Carbon.Pure.word64OfBytesLE_leBytes64 (leWord64 bs off)

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem sub_add_of_add_eq_zero (a b c d : BitVec 64) (hd : d + c = 0#64) :
    (a - b) + d = a - (b + c) := by
  have hmid : (a - (b + c)) + (b + c) = ((a - (b + c)) + c) + b := by
    conv => lhs; arg 2; rw [BitVec.add_comm b c]
    rw [← BitVec.add_assoc]
  calc
    (a - b) + d
      = (((a - (b + c)) + (b + c)) - b) + d := by rw [BitVec.sub_add_cancel]
    _ = ((((a - (b + c)) + c) + b) - b) + d := by rw [hmid]
    _ = ((a - (b + c)) + c) + d := by rw [BitVec.add_sub_cancel]
    _ = (a - (b + c)) + (d + c) := by rw [BitVec.add_assoc, BitVec.add_comm c d]
    _ = a - (b + c) := by rw [hd, BitVec.add_zero]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [sub_add_of_add_eq_zero _ _ 16#64 0xfffffffffffffff0#64 rfl, hsh]

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  have _ := hidx
  unfold bucketSlotAddr
  let b := ((BitVec.ofNat 64 idx) <<< 4) + 8#64
  have lhs_eq : (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff8#64 = ctrl - b :=
    sub_add_of_add_eq_zero ctrl _ 8#64 0xfffffffffffffff8#64 rfl
  have h16 : b + 8#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    dsimp only [b]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  have rhs_eq : (ctrl - (b + 8#64)) + 8#64 = ctrl - b := by
    have hmid : (ctrl - (b + 8#64)) + (b + 8#64) = ((ctrl - (b + 8#64)) + 8#64) + b := by
      conv => lhs; arg 2; rw [BitVec.add_comm b 8#64]
      rw [← BitVec.add_assoc]
    calc
      (ctrl - (b + 8#64)) + 8#64
        = (((ctrl - (b + 8#64)) + 8#64) + b) - b := by rw [BitVec.add_sub_cancel]
      _ = ((ctrl - (b + 8#64)) + (b + 8#64)) - b := by rw [hmid]
      _ = ctrl - b := by rw [BitVec.sub_add_cancel]
  rw [lhs_eq, ← h16, rhs_eq]

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    let pos := probeGroupPos hash (2 ^ k) step
    (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  intro pos
  rw [and_two_pow_sub_one_eq _ hk]
  congr 1
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
  have htoNat :
      (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)).toNat =
        pos + 8 * (step + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [htoNat]
  unfold pos probeGroupPos
  rw [Nat.mod_add_mod, Nat.add_assoc]
  congr 1
  congr 1
  have htri : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + 8 * (step + 1) := by
    simp only [Nat.left_distrib, Nat.right_distrib]
    omega
  exact htri.symm

private theorem clear_bit8_getLsbD (m8 : BitVec 8) {lane j : Nat}
    (hl : lane < 8) (hj : j < 8) :
    (m8 &&& ~~~(1#8 <<< lane)).getLsbD j = (m8.getLsbD j && (j != lane)) := by
  have h1 : ∀ d < 8, (1#8 : BitVec 8).getLsbD d = decide (d = 0) := by
    intro d hd; match d with | 0 => rfl | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hj, decide_true, Bool.true_and]
  by_cases hlt : j < lane
  · have hne : (j != lane) = true := bne_iff_ne.mpr (by omega)
    simp [hlt, hne]
  · rw [h1 (j - lane) (by omega)]
    by_cases heq : j = lane
    · subst heq; simp
    · have hne : (j != lane) = true := bne_iff_ne.mpr heq
      have hsub : j - lane ≠ 0 := by omega
      simp [hlt, hne, hsub]

private theorem clear_bit8_lt {m8 : BitVec 8} {lane : Nat}
    (hl : lane < 8) (hset : m8.getLsbD lane = true) :
    (m8 &&& ~~~(1#8 <<< lane)).toNat < m8.toNat := by
  have hle : (m8 &&& ~~~(1#8 <<< lane)).toNat ≤ m8.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : m8 &&& ~~~(1#8 <<< lane) ≠ m8 := by
    intro heq
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD lane) heq
    rw [clear_bit8_getLsbD m8 hl hl] at hbit
    simp [hset] at hbit
  exact Nat.lt_of_le_of_ne hle (fun h => hne (BitVec.eq_of_toNat_eq h))

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64}
    (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by rw [hlen]; exact Nat.mod_lt _ hpow_pos
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
    intro hpad
    have : groupLaneByte entries pos lane = TAG_EMPTY := by
      unfold groupLaneByte; simp [hpad]
    exact h2Tag_ne_tagEmpty key (hgl.symm.trans this)
  obtain ⟨e, he⟩ : ∃ e, entries[(pos + lane) % (2 ^ k)]? = some e :=
    ⟨entries[(pos + lane) % (2 ^ k)]'hidx_lt, List.getElem?_eq_getElem hidx_lt⟩
  have hcb : e.ctrlByte = h2Tag key := by
    rw [hlen] at hnot_pad
    unfold groupLaneByte at hgl
    simp only [hlen, hnot_pad, ↓reduceIte, he] at hgl
    exact hgl
  obtain ⟨k', v', rfl, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag hcb
  exact ⟨k', v', he, hh2⟩

private theorem dup8b_h2Tag_trunc32 (key : BitVec 64) :
    ((fxState key >>> 57).truncate 32).truncate 8 = h2Tag key := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-! ## 3. Region Packing, Pure Fuel-Loop Correctness, & Lift to `Carbon.AbiCallOk` -/

private def hdrBytes (h : RawMapHdr) : List (BitVec 8) :=
  leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items
private theorem rawMapHdrOwn_coalesce (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h = ptsTo mapPtr .full (hdrBytes h) := by
  unfold rawMapHdrOwn hdrBytes ptsToU64
  rw [ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64])]
  simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 from fun _ => rfl]; sep_perm
private abbrev fullRegions (rs : List ReadRegion) : List SepRegion := rs.map fun r => (r.1, .full, r.2)
private theorem sepRegionsToMem_fullRegions : ∀ rs : List ReadRegion, sepRegionsToMem (fullRegions rs) = rs
  | [] => rfl
  | r :: rest => by simp only [sepRegionsToMem, fullRegions, List.map_cons]; exact congrArg (r :: ·) (sepRegionsToMem_fullRegions rest)
private def fullBucketRegions (ctrl : BitVec 64) (entries : List BucketEntry) : Nat → List ReadRegion
  | 0 => []
  | n + 1 => match entries[n]? with
    | some (.full k v) => (bucketSlotAddr ctrl n, leBytes64 k ++ leBytes64 v) :: fullBucketRegions ctrl entries n
    | _ => fullBucketRegions ctrl entries n
private def uninitBucketsOwn (ctrl : BitVec 64) (entries : List BucketEntry) : Nat → SepProp
  | 0 => emp
  | n + 1 => match entries[n]? with
    | some (.full _ _) => uninitBucketsOwn ctrl entries n
    | _ => uninitBucketsOwn ctrl entries n ∗ ptsToUninit (bucketSlotAddr ctrl n) 16
private theorem tableBucketsPrefixOwn_split (ctrl : BitVec 64) (entries : List BucketEntry) :
    ∀ n, TableBucketsPrefixOwn ctrl entries n =
      (regionsOwn (fullRegions (fullBucketRegions ctrl entries n)) ∗ uninitBucketsOwn ctrl entries n)
  | 0 => by simp only [TableBucketsPrefixOwn, fullBucketRegions, uninitBucketsOwn, fullRegions, List.map_nil, regionsOwn]; sep_perm
  | n + 1 => by
    unfold TableBucketsPrefixOwn fullBucketRegions uninitBucketsOwn; rw [tableBucketsPrefixOwn_split ctrl entries n]
    cases entries[n]? with
    | none => simp only [Option.getD, BucketSlotOwn]; sep_perm
    | some e => cases e with
      | full k v => simp only [Option.getD, BucketSlotOwn, fullRegions, List.map_cons, regionsOwn]; sep_perm
      | empty | deleted => simp only [Option.getD, BucketSlotOwn]; sep_perm
private theorem mem_fullBucketRegions {ctrl : BitVec 64} {entries : List BucketEntry}
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v')) :
    ∀ n, idx < n → (bucketSlotAddr ctrl idx, leBytes64 k' ++ leBytes64 v') ∈ fullBucketRegions ctrl entries n
  | 0, h => by omega
  | n + 1, h => by
    unfold fullBucketRegions; by_cases heq : n = idx
    · subst heq; simp [hget]
    · cases entries[n]? with
      | none => exact mem_fullBucketRegions hget n (by omega)
      | some e => cases e with
        | full _ _ => exact List.mem_cons_of_mem _ (mem_fullBucketRegions hget n (by omega))
        | empty | deleted => exact mem_fullBucketRegions hget n (by omega)

private abbrev ReadDisjoint (r1 r2 : ReadRegion) : Prop :=
  r1.2.length = 0 ∨ r2.2.length = 0 ∨ r1.1.toNat + r1.2.length ≤ r2.1.toNat ∨ r2.1.toNat + r2.2.length ≤ r1.1.toNat

private theorem fullRegions_head_disjoint (r : ReadRegion) :
    ∀ rest : List ReadRegion, (ptsTo r.1 .full r.2 ∗ regionsOwn (fullRegions rest)) ⊢ ⌜∀ r' ∈ rest, ReadDisjoint r r'⌝
  | [] => pure_intro fun _ h => by cases h
  | r' :: rest' => by
    simp only [fullRegions, List.map_cons, regionsOwn]
    have h1 : (ptsTo r.1 .full r.2 ∗ (ptsTo r'.1 .full r'.2 ∗ regionsOwn (fullRegions rest'))) ⊢ ⌜ReadDisjoint r r'⌝ :=
      Entails.trans (Q := (ptsTo r.1 .full r.2 ∗ ptsTo r'.1 .full r'.2) ∗ _) (by sep_perm)
        (Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full r.1 r.2))
          (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ptsToUninit_disjoint_ptsTo) bupd_pure_elim_sep))))
    have h2 : (ptsTo r.1 .full r.2 ∗ (ptsTo r'.1 .full r'.2 ∗ regionsOwn (fullRegions rest'))) ⊢ ⌜∀ x ∈ rest', ReadDisjoint r x⌝ :=
      Entails.trans (Q := (ptsTo r.1 .full r.2 ∗ regionsOwn (fullRegions rest')) ∗ _) (by sep_perm)
        (Entails.trans (sepConj_elim_left _ _) (fullRegions_head_disjoint r rest'))
    exact Entails.trans (assert_pure_left h1) (pure_sepConj_elim_left fun hd1 =>
      Entails.trans h2 (pure_elim fun hd2 => pure_intro fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hd1) (hd2 x)))

private theorem fullRegions_disjoint_bounds :
    ∀ rs : List ReadRegion, regionsOwn (fullRegions rs) ⊢ ⌜rs.Pairwise ReadDisjoint ∧ ∀ r ∈ rs, r.1.toNat + r.2.length ≤ 2 ^ 64⌝
  | [] => pure_intro ⟨.nil, fun _ h => by cases h⟩
  | r :: rest => by
    simp only [fullRegions, List.map_cons, regionsOwn]
    have htl := Entails.trans (sepConj_elim_right (ptsTo r.1 .full r.2) _) (fullRegions_disjoint_bounds rest)
    have hbnd : (ptsTo r.1 .full r.2 ∗ regionsOwn (fullRegions rest)) ⊢ ⌜r.1.toNat + r.2.length ≤ 2 ^ 64⌝ :=
      if hnil : r.2 = [] then pure_intro (by rw [hnil]; have := r.1.isLt; simp; omega)
      else Entails.trans (sepConj_elim_left _ _) (Entails.trans (ptsTo_va_bound hnil)
        (pure_elim fun hva => pure_intro (by have : USER_VA_LIMIT ≤ 2 ^ 64 := (by decide); omega)))
    exact Entails.trans (assert_pure_left (fullRegions_head_disjoint r rest)) (pure_sepConj_elim_left fun h1 =>
      Entails.trans (assert_pure_left hbnd) (pure_sepConj_elim_left fun h2 =>
        Entails.trans htl (pure_elim fun ⟨h3, h4⟩ => pure_intro
          ⟨List.pairwise_cons.mpr ⟨h1, h3⟩, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h2) (h4 x)⟩)))

private theorem readMemRegions_of_mem {rs : List ReadRegion} {b : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} {w : MemWidth} (hdisj : rs.Pairwise ReadDisjoint)
    (hbnd : ∀ r ∈ rs, r.1.toNat + r.2.length ≤ 2 ^ 64) (hmem : (b, bs) ∈ rs) (hoff : off + w.bytes ≤ bs.length) :
    readMemRegions rs (b + BitVec.ofNat 64 off) w = some (Carbon.Pure.readSlice bs off w.bytes) := by
  have hw : 0 < w.bytes := by cases w <;> decide
  induction rs with
  | nil => cases hmem
  | cons r rest ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hhead, htail⟩
    have hrb : r.1.toNat + r.2.length ≤ 2 ^ 64 := hbnd r (List.mem_cons_self ..)
    have hbb : b.toNat + bs.length ≤ 2 ^ 64 := hbnd (b, bs) hmem
    conv => lhs; unfold readMemRegions
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hd : ((b + BitVec.ofNat 64 off) - b).toNat = off := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
      simp only [hd, hoff, decide_true, ↓reduceIte]
    · have ha : (b + BitVec.ofNat 64 off).toNat = b.toNat + off := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hsub : ((b + BitVec.ofNat 64 off) - r.1).toNat = ((b + BitVec.ofNat 64 off).toNat + (2 ^ 64 - r.1.toNat)) % 2 ^ 64 := by
        rw [BitVec.toNat_sub]; omega
      have hmiss : ¬ (((b + BitVec.ofNat 64 off) - r.1).toNat + w.bytes ≤ r.2.length) := by
        have hd : r.2.length = 0 ∨ bs.length = 0 ∨ r.1.toNat + r.2.length ≤ b.toNat ∨ b.toNat + bs.length ≤ r.1.toNat :=
          hhead (b, bs) hmem'
        rcases hd with h0 | h0 | hle | hle
        · omega
        · omega
        · have : ((b + BitVec.ofNat 64 off) - r.1).toNat = b.toNat + off - r.1.toNat := (by omega)
          omega
        · have : ((b + BitVec.ofNat 64 off) - r.1).toNat = 2 ^ 64 - (r.1.toNat - (b.toNat + off)) := (by omega)
          omega
      simp only [hmiss, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih htail (fun x hx => hbnd x (List.mem_cons_of_mem _ hx)) hmem'

private abbrev getRetRel (res : Option (BitVec 64)) (r0 r1 : BitVec 64) : Prop :=
  match res with | some v => r0 = 1#64 ∧ r1 = v | none => r0 = 0#64
private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key → ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)
private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private theorem get_inner_pure_ok (mem : List ReadRegion) (ctrl key step8 : BitVec 64) (w128 h2v : BitVec 128)
    (k pos baseFuel : Nat) (entries : List BucketEntry) (m : CliMap) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hpos : pos < 2 ^ k) (href : RefinesAssocMap entries m)
    (hread_slot : ∀ idx k' v', idx < 2 ^ k → entries[idx]? = some (.full k' v') →
      readMemRegions mem (bucketSlotAddr ctrl idx) .X64 = some (leBytes64 k') ∧
      readMemRegions mem (bucketSlotAddr ctrl idx + 8#64) .X64 = some (leBytes64 v'))
    (hblock5 : ∀ f, baseFuel ≤ f → noKeyInGroup entries k pos key →
      ∃ r0 r1, GetDecomp.hbGetPureFuelBlk5 mem f w128 0xffffffffffffffffffffffffffffffff#128 key step8
          (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (2 ^ k - 1)) ctrl h2v = some (r0, r1) ∧
        getRetRel (cliMapLookup key m) r0 r1) :
    ∀ (cnt : Nat) (m8 : BitVec 8) (fuel : Nat), m8.toNat ≤ cnt → baseFuel + 2 * cnt ≤ fuel → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8.getLsbD l = false →
        ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)) →
      ∃ r0 r1, GetDecomp.hbGetPureFuelBlk3 mem fuel (VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64)
          (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (2 ^ k - 1)) ctrl key w128 0xffffffffffffffffffffffffffffffff#128
          step8 h2v = some (r0, r1) ∧ getRetRel (cliMapLookup key m) r0 r1
  | 0, m8, _, hcnt, _, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, fuel, hcnt, hfuel, hm8_ne, hsub, hchecked => by
    rcases fuel with _ | _ | f2; · omega
    · omega
    let mask64 := VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64
    have hspec := rbit_clz_lsr3_msbMask_spec m8 hm8_ne
    let lane := (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3).toNat
    have hlane_lt : lane < 8 := hspec.1
    have hlane_set : m8.getLsbD lane = true := hspec.2.1
    have hclear_eq := hspec.2.2.2
    obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    obtain ⟨hkey_rd, hval_rd⟩ := hread_slot idx k' v' hidx_lt hget
    rw [GetDecomp.hbGetPureFuelBlk3_succ]; dsimp only
    rw [show (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3) = BitVec.ofNat 64 lane from
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)).symm),
        show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 idx by
          rw [and_two_pow_sub_one_eq _ hk30, show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega],
        inner_slot_addr_eq ctrl (by omega : idx < 2 ^ 30), hkey_rd]
    dsimp only [Bind.bind, Option.bind]; rw [Carbon.Pure.word64OfBytesLE_leBytes64, conditionHolds_EQ_subPState]
    by_cases heq : key = k'
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      rw [GetDecomp.hbGetPureFuelBlk8_succ, inner_val_addr_eq ctrl (by omega : idx < 2 ^ 30), hval_rd]
      dsimp only [Bind.bind, Option.bind]; rw [Carbon.Pure.word64OfBytesLE_leBytes64]
      have hlook : cliMapLookup k' m = some v' := by rw [← assocLookup_eq_cliMapLookup]; exact (href.2.2 k' v').mpr ⟨idx, hget⟩
      exact ⟨(0x1#32 : BitVec 32).zeroExtend 64, v', rfl, by rw [hlook]; exact ⟨by decide, rfl⟩⟩
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      rw [GetDecomp.hbGetPureFuelBlk4_succ, conditionHolds_NE_logicalPState]
      let m8' := m8 &&& ~~~(1#8 <<< lane)
      have hchecked' : ∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val) := fun l hl hgl' hclr val hfull => by
        rw [clear_bit8_getLsbD m8 hlane_lt hl] at hclr
        by_cases hll : l = lane
        · subst hll; rw [hget] at hfull; cases hfull; exact heq rfl
        · rw [bne_iff_ne.mpr hll, Bool.and_true] at hclr; exact hchecked l hl hgl' hclr val hfull
      by_cases hne0 : (mask64 - 1#64) &&& mask64 = 0#64
      · dsimp only [mask64] at hne0
        simp only [bne_eq_false_iff_eq.mpr hne0, Bool.false_eq_true, ↓reduceIte]
        have hm8'_zero : m8' = 0#8 := (expandByteMask_and_msb_eq_zero_iff m8').mp (by rw [← hclear_eq]; exact hne0)
        exact hblock5 f2 (by omega) fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp)
      · dsimp only [mask64] at hne0
        simp only [bne_iff_ne.mpr hne0, ↓reduceIte]; rw [hclear_eq]
        have hm8'_ne : m8' ≠ 0#8 := fun h0 => hne0 (by rw [hclear_eq, show m8 &&& ~~~(1#8 <<< lane) = 0#8 from h0]; decide)
        have hlt' : m8'.toNat < m8.toNat := clear_bit8_lt hlane_lt hlane_set
        exact get_inner_pure_ok mem ctrl key step8 w128 h2v k pos baseFuel entries m hk30 hlen hpos href hread_slot hblock5
          cnt m8' f2 (by omega) (by omega) hm8'_ne
          (fun l hl hset => by rw [clear_bit8_getLsbD m8 hlane_lt hl, Bool.and_eq_true] at hset; exact hsub l hl hset.1)
          hchecked'

private theorem get_probe_pure_ok (mem : List ReadRegion) (ctrl key : BitVec 64)
    (k growthLeft items : Nat) (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hb_cases : entries.length = 4 ∨ 8 ≤ entries.length)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m)
    (hread_ctrl : ∀ pos < 2 ^ k, readMemRegions mem (ctrl + BitVec.ofNat 64 pos) .X64 =
      some (Carbon.Pure.readSlice (ctrlBytesOf k entries) pos 8))
    (hread_slot : ∀ idx k' v', idx < 2 ^ k → entries[idx]? = some (.full k' v') →
      readMemRegions mem (bucketSlotAddr ctrl idx) .X64 = some (leBytes64 k') ∧
      readMemRegions mem (bucketSlotAddr ctrl idx + 8#64) .X64 = some (leBytes64 v')) :
    ∀ (rem step fuel : Nat) (posRaw : BitVec 64), step + rem = 2 ^ k → 520 * rem ≤ fuel →
      (∀ s l : Nat, s < step → l < 8 → groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      ∃ r0 r1, GetDecomp.hbGetPureFuelBlk2 mem fuel posRaw (BitVec.ofNat 64 (2 ^ k - 1)) ctrl
          (evalDup8b ((fxState key >>> 57).truncate 32)) 0xffffffffffffffffffffffffffffffff#128 key
          (BitVec.ofNat 64 (step * 8)) = some (r0, r1) ∧ getRetRel (cliMapLookup key m) r0 r1
  | 0, step, _, _, hrem, _, hno_empty, _, _ => by
    exfalso
    rcases hinv with ⟨hnil, _, _⟩ | ⟨k', _, _, hlen', hitems, hcap, _, _⟩
    · rw [hnil] at hlen; have := Nat.two_pow_pos k; simp at hlen; omega
    · have hk_eq : k' = k := Nat.le_antisymm
        (Nat.le_of_not_lt fun h => Nat.ne_of_gt (Nat.pow_lt_pow_right (by omega) h) (hlen'.symm.trans hlen))
        (Nat.le_of_not_lt fun h => Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) h) (hlen'.symm.trans hlen))
      subst hk_eq; obtain ⟨s, l, hs, hl, hempty⟩ := exists_probe_empty_group (fxHash key) hk2 hlen hitems hcap
      exact hno_empty s l (by omega) hl hempty
  | rem + 1, step, fuel, posRaw, hrem, hfuel, hno_empty, hno_match, hpos_mask => by
    rcases fuel with _ | f1; · omega
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries) pos
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (by rw [← hlen]; exact hb_cases)
    have hlane_eq : ∀ l < 8, VDec.IR.byteLane64 w l = groupLaneByte entries pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hpos_lt) hl; rwa [hlen] at h
    let matchMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == h2Tag key)
    have hblock5 : ∀ f, 520 * rem + 2 ≤ f → noKeyInGroup entries k pos key →
        ∃ r0 r1, GetDecomp.hbGetPureFuelBlk5 mem f (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128 key
            (BitVec.ofNat 64 (step * 8)) (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (2 ^ k - 1)) ctrl
            (evalDup8b ((fxState key >>> 57).truncate 32)) = some (r0, r1) ∧ getRetRel (cliMapLookup key m) r0 r1 := fun f hf hno_match_cur => by
      rcases f with _ | _ | f3; · omega
      · omega
      let emptyMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == 0xff#8)
      rw [GetDecomp.hbGetPureFuelBlk5_succ, evalCmeq8b_allFF_eq w, evalUmaxv8b_expandByteMask_zext64_bit0 emptyMask8]
      by_cases hempty_ne : emptyMask8 ≠ 0#8
      · simp only [bne_iff_ne.mpr hempty_ne, ↓reduceIte]; rw [GetDecomp.hbGetPureFuelBlk7_succ]
        have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries pos l = TAG_EMPTY :=
          Classical.byContradiction fun hnone_l => hempty_ne <| (VDec.IR.packMask8_eq_zero_iff _).mpr fun l hl => by
            rw [hlane_eq l hl]; exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
        have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
          (fun s l hs hl hgl val => if hlt : s < step then hno_match s hlt l hl hgl val
            else by have hse : s = step := (by omega)
                    subst hse; exact hno_match_cur l hl hgl val)
        exact ⟨0#64, key, rfl, by rw [hnone]⟩
      · have hempty_zero : emptyMask8 = 0#8 := Classical.byContradiction hempty_ne
        simp only [bne_eq_false_iff_eq.mpr hempty_zero, Bool.false_eq_true, ↓reduceIte]; rw [GetDecomp.hbGetPureFuelBlk6_succ]
        have hno_empty_cur : ∀ l < 8, groupLaneByte entries pos l ≠ TAG_EMPTY := fun l hl heq => by
          have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hempty_zero l hl
          rw [hlane_eq l hl, heq] at hf0; exact absurd hf0 (by decide)
        rw [show BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) from BitVec.eq_of_toNat_eq (by
          have c8 : (8#64 : BitVec 64).toNat = 8 := rfl; have := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)]
        exact get_probe_pure_ok mem ctrl key k growthLeft items entries m hk2 hk30 hlen hb_cases hinv href
          hread_ctrl hread_slot rem (step + 1) f3 (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) (by omega) (by omega)
          (fun s l hs hl => if hlt : s < step then hno_empty s l hlt hl
            else by have hse : s = step := (by omega)
                    subst hse; exact hno_empty_cur l hl)
          (fun s hs => if hlt : s < step then hno_match s hlt
            else by have hse : s = step := (by omega)
                    subst hse; exact hno_match_cur)
          (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
    rw [GetDecomp.hbGetPureFuelBlk2_succ]; dsimp only
    rw [hpos_mask, hread_ctrl pos hpos_lt]; dsimp only [Bind.bind, Option.bind]
    rw [word64OfBytesLE_readSlice (by rw [hclen]; omega),
        evalCmeq8b_dup8b_eq w ((fxState key >>> 57).truncate 32), dup8b_h2Tag_trunc32 key,
        show ((VDec.IR.expandByteMask matchMask8).zeroExtend 128).truncate 64 = VDec.IR.expandByteMask matchMask8 from
          BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi],
        conditionHolds_EQ_logicalPState]
    by_cases hzero : VDec.IR.expandByteMask matchMask8 &&& 0x8080808080808080#64 = 0#64
    · simp only [beq_iff_eq.mpr hzero, ↓reduceIte]
      have hmask_zero := (expandByteMask_and_msb_eq_zero_iff matchMask8).mp hzero
      exact hblock5 f1 (by omega) fun l hl hgl => by
        exfalso; have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hmask_zero l hl
        rw [hlane_eq l hl, hgl] at hf0; simp at hf0
    · simp only [beq_eq_false_iff_ne.mpr hzero, Bool.false_eq_true, ↓reduceIte]
      have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hzero (by rw [h0]; decide)
      exact get_inner_pure_ok mem ctrl key (BitVec.ofNat 64 (step * 8)) (w.zeroExtend 128)
        (evalDup8b ((fxState key >>> 57).truncate 32)) k pos (520 * rem + 2) entries m hk30 hlen hpos_lt href
        hread_slot hblock5 255 matchMask8 f1 (by have := matchMask8.isLt; omega) (by omega) hmask_ne
        (fun l hl hset => by rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset; exact hset)
        (fun l hl hgl hclr => by exfalso; rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr; simp at hclr)

/-- Atom-level contract for `hbGetAtom` (`hashbrown_get`). -/
theorem hb_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbGetAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbGetAtom.id) ctx
      (hbGetSpec block mapPtr key entries m) := by
  intro rb cap hsp hle
  refine Reaches.mono_pre (P' := ∃ₛ h : RawMapHdr,
      ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
        ptsTo mapPtr .full (hdrBytes h) ∗ TableBackingOwn block h entries)) (by
    dsimp only [hbGetSpec]; unfold U64MapOwn
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    exact sepExists_mono fun h => by rw [rawMapHdrOwn_coalesce]; sep_perm) (Reaches.exists_left fun h => Reaches.pure_left ?_)
  rintro ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
  have hhdr_len : (hdrBytes h).length = 32 := by simp [hdrBytes, leBytes64]
  have finish (rest : List ReadRegion) (fuel : Nat) (R : SepProp)
      (hsplit : ptsTo mapPtr .full (hdrBytes h) ∗ TableBackingOwn block h entries =
        regionsOwn (fullRegions ((mapPtr, hdrBytes h) :: rest)) ∗ R)
      (heval : ((mapPtr, hdrBytes h) :: rest).Pairwise ReadDisjoint →
        (∀ r ∈ (mapPtr, hdrBytes h) :: rest, r.1.toNat + r.2.length ≤ 2 ^ 64) →
        ∃ r0 r1, (if h.items == 0#64 then GetDecomp.hbGetPureFuelBlk7 ((mapPtr, hdrBytes h) :: rest) fuel key
          else GetDecomp.hbGetPureFuelBlk1 ((mapPtr, hdrBytes h) :: rest) fuel key mapPtr) = some (r0, r1) ∧
          getRetRel (cliMapLookup key m) r0 r1) :
      Reaches onExit (pl.atomAddr hbGetAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗
          ptsTo mapPtr .full (hdrBytes h) ∗ TableBackingOwn block h entries)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ (hbGetSpec block mapPtr key entries m).post rb rb') := by
    let rs := (mapPtr, hdrBytes h) :: rest
    refine Reaches.mono_pre (assert_pure_left (Entails.trans (Q := regionsOwn (fullRegions rs) ∗ _)
      (by rw [hsplit]; sep_perm) (Entails.trans (sepConj_elim_left _ _) (fullRegions_disjoint_bounds rs))))
      (Reaches.pure_left fun ⟨hdisj, hbnd⟩ => ?_)
    have hcall := AbiCallOk.frame R <| liftFnAtom_pure_pairRel_sound (onExit := onExit) hbGetAtom
      GetDecomp.hbGetMachCFG GetDecomp.hbGetHints GetDecomp.hbGetIR 2
      (fun rb => rb.x0 = mapPtr ∧ rb.x1 = key) (fun _ => fullRegions rs)
      (fun _ r0 r1 => getRetRel (cliMapLookup key m) r0 r1) (fun _ => fuel + 1) hcode GetDecomp.hbGet_decompiled
      GetDecomp.hbGet_all64 rfl rfl rfl {} (fun rb ⟨hx0, hx1⟩ => by
        rcases heval hdisj hbnd with ⟨r0, r1, hr, hrel⟩
        refine ⟨r0, r1, ?_, hrel⟩
        rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl, hx0, hx1, sepRegionsToMem_fullRegions]
        refine GetDecomp.hbGetPureFuel_eq_some _ rs (fuel + 1) mapPtr key ?_
        unfold GetDecomp.hbGetPureFuel; rw [GetDecomp.hbGetPureFuelBlk0_succ,
          show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          readMemRegions_of_mem hdisj hbnd (List.mem_cons_self ..) (by rw [hhdr_len]; decide)]
        dsimp only [Bind.bind, Option.bind]
        rw [show Carbon.Pure.readSlice (hdrBytes h) 24 8 = leBytes64 h.items from rfl,
            Carbon.Pure.word64OfBytesLE_leBytes64]; exact hr) (by decide) GetDecomp.hbGet_noAllocas
    let tgtSpec : AbiSpec := ⟨0,
      fun rb => ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗ ptsTo mapPtr .full (hdrBytes h) ∗ TableBackingOwn block h entries,
      (hbGetSpec block mapPtr key entries m).post⟩
    exact (AbiCallOk.conseq (spec' := tgtSpec) (Nat.le_refl 0)
      (fun _ => by dsimp only [AbiSpec.frame, purePairRelAbiSpec, tgtSpec]; rw [hsplit]; sep_perm)
      (fun _ rb' => by
        dsimp only [AbiSpec.frame, purePairRelAbiSpec, tgtSpec, hbGetSpec]
        refine Entails.trans (Q := ⌜getRetRel (cliMapLookup key m) rb'.x0 rb'.x1⌝ ∗ (regionsOwn (fullRegions rs) ∗ R))
          (by sep_perm) (sepConj_mono_right _ ?_)
        rw [← hsplit]; dsimp only [U64MapOwn]; refine Entails.trans ?_ (sepExists_intro _ h); rw [rawMapHdrOwn_coalesce]
        exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩ Entails.rfl) hcall) rb cap hsp hle
  by_cases hitems0 : h.items = 0#64
  · have hnone := cliMapLookup_empty_of_items_zero key ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href
    exact finish [] 1 (TableBackingOwn block h entries)
      (by simp only [fullRegions, List.map_cons, List.map_nil, regionsOwn]; sep_perm)
      fun _ _ => ⟨0#64, key, by simp [hitems0, GetDecomp.hbGetPureFuelBlk7], by rw [hnone]⟩
  · obtain ⟨k, hk2, hk30, hlen⟩ := allocated_of_items_ne_zero_get hinv (fun hz => hitems0 (BitVec.eq_of_toNat_eq hz))
    have hne_empty : entries.isEmpty = false := by
      cases entries with | nil => have := Nat.two_pow_pos k; simp at hlen; omega | cons _ _ => rfl
    have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by
      rw [hlen]; by_cases hk2_eq : k = 2
      · left; subst hk2_eq; rfl
      · right; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega
    have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (by rw [← hlen]; exact hb_cases)
    let rest := (h.ctrl, ctrlBytesOf k entries) :: fullBucketRegions h.ctrl entries (2 ^ k)
    let ab := h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)
    let backingP : Prop := h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧ h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
      h.items = BitVec.ofNat 64 h.items.toNat ∧ ab ≠ 0#64 ∧ ab.toNat % 16 = 0 ∧ h.ctrl.toNat = ab.toNat + 16 * 2 ^ k ∧
      ab.toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧ ab.toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64
    let R : SepProp := ⌜backingP⌝ ∗ block ab (tableAllocBytes (2 ^ k)) ∗ uninitBucketsOwn h.ctrl entries (2 ^ k)
    have hsplit : ptsTo mapPtr .full (hdrBytes h) ∗ TableBackingOwn block h entries =
        regionsOwn (fullRegions ((mapPtr, hdrBytes h) :: rest)) ∗ R := by
      unfold TableBackingOwn TableBucketsOwn
      simp only [hne_empty, Bool.false_eq_true, ↓reduceIte, hlen, rest, R, fullRegions, List.map_cons, regionsOwn]
      rw [tableBucketsPrefixOwn_split]; sep_perm
    refine Reaches.mono_pre (assert_pure_left (Entails.trans (Q := ⌜backingP⌝ ∗ _)
      (by rw [hsplit]; dsimp only [R]; sep_perm) (pure_sepConj_elim_left fun hbp => pure_intro hbp.1)))
      (Reaches.pure_left fun hbmask => ?_)
    exact finish rest (520 * 2 ^ k + 1) R hsplit fun hdisj hbnd => by
      rw [beq_eq_false_iff_ne.mpr hitems0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [GetDecomp.hbGetPureFuelBlk1_succ]; dsimp only
      rw [show readMemRegions16 ((mapPtr, hdrBytes h) :: rest) mapPtr = some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) by
            simp only [readMemRegions16, hhdr_len, BitVec.sub_self, BitVec.toNat_ofNat,
              show decide (0 + 16 ≤ 32) = true from rfl, ↓reduceIte]; rfl]
      dsimp only [Bind.bind, Option.bind]
      rw [show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).take 8 = leBytes64 h.ctrl from rfl,
          show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).drop 8 = leBytes64 h.bucketMask from rfl,
          Carbon.Pure.word64OfBytesLE_leBytes64, Carbon.Pure.word64OfBytesLE_leBytes64,
          show (((0xa95#64 &&& 0xffffffff0000ffff#64 ||| 0x27220000#64) &&& 0xffff0000ffffffff#64 |||
            0xc1b700000000#64) &&& 0xffffffffffff#64 ||| 0x517c000000000000#64) = FX_SEED by decide, hbmask]
      refine get_probe_pure_ok ((mapPtr, hdrBytes h) :: rest) h.ctrl key k h.growthLeft.toNat h.items.toNat entries m
        hk2 hk30 hlen hb_cases hinv href
        (fun pos hpos => readMemRegions_of_mem hdisj hbnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          (by rw [hclen]; simp only [MemWidth.bytes]; omega))
        (fun idx k' v' hidx hget =>
          let hm : (bucketSlotAddr h.ctrl idx, leBytes64 k' ++ leBytes64 v') ∈ (mapPtr, hdrBytes h) :: rest :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_fullBucketRegions hget (2 ^ k) hidx))
          ⟨by simpa [BitVec.add_zero] using readMemRegions_of_mem hdisj hbnd hm (w := .X64) (off := 0) (by simp [leBytes64]),
            readMemRegions_of_mem hdisj hbnd hm (w := .X64) (off := 8) (by simp [leBytes64])⟩)
        (2 ^ k) 0 (520 * 2 ^ k) (fxHash key) (by omega) (Nat.le_refl _) (fun _ _ hs => by omega) (fun _ hs => by omega)
        (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp)

/-- Symbol-level contract for `hashbrown_get` matching `HashbrownMapOps.get_ok`. -/
@[fn_spec "hashbrown_get"]
theorem hb_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbGetAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_get") ctx
      (hbGetSpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_get]
  exact hb_get_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown

end
