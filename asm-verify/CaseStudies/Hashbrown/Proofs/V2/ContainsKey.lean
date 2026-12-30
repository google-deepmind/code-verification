/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Generated.ContainsKeyDecomp
import ProofLib.Arm64.V5

/-!
# Machine Verification of `hashbrown_contains_key` (`CaseStudies.Hashbrown.Proofs.V2.ContainsKey`)

Verifies `hashbrown_contains_key(&map, k)` against `hbContainsKeySpec` via ProofLib V5
(`ProofLib.Arm64.V5` Tier-0 `MidProg` over `hbContainsKey_l2` / `hbContainsKey_lowerSoundWith`):
- Fast exit (`items == 0`): returns `0` immediately (`m = []`, so `cliMapLookup k m = none`).
- Triangular 8-byte NEON SwissTable probe loop over `hbContainsKey_l2`, exported directly to
  `AbiCallOk` via `abiCallOk_of_midFn_ext`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.ContainsKeyDecomp
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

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
    ∀ xs : List BucketEntry, 0 < xs.countP p → ∃ idx : Nat, idx < xs.length ∧ ∃ e, xs[idx]? = some e ∧ p e = true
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
    ∀ (m q : Nat), q < 2 ^ m → ∃ s : Nat, s < 2 ^ m ∧ (4 * s * (s + 1)) % (8 * 2 ^ m) = 8 * q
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
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
      · right
        have hc_eq : c = 2 * k + 1 := by omega
        have heq : 8 * 2 ^ m * c + 8 * (q % 2 ^ m) =
            (8 * (q % 2 ^ m) + 8 * 2 ^ m) + (16 * 2 ^ m) * k := by
          rw [hc_eq, Nat.left_distrib, Nat.mul_one, hmul2]; omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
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

private theorem allocated_of_items_ne_zero_ck {entries : List BucketEntry}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : items ≠ 0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
  rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact absurd h0 hne
  · exact ⟨k, hk2, hk30, hlen⟩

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

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [sub_add_of_add_eq_zero _ _ 16#64 0xfffffffffffffff0#64 rfl, hsh]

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

private theorem readSlice8_eq_leBytes64 (bs : List (BitVec 8)) {pos : Nat}
    (h : pos + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs pos 8 = leBytes64 (leWord64 bs pos) := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h
  have h2 : Arm64.word64OfBytesLE bs pos = leWord64 bs pos := by
    unfold leWord64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
    simp only [Nat.add_assoc]
  rw [← h1, h2]

private theorem fxState_h2Tag_trunc (key : BitVec 64) :
    ((fxState key >>> 57).zeroExtend 128 &&& 0xff#128) = (h2Tag key).zeroExtend 128 := by
  rw [fxState_ushiftRight_57_eq_zeroExtend]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · have hff : (0xff#128 : BitVec 128).getLsbD i = true := by
      change ((BitVec.allOnes 8).setWidth 128).getLsbD i = true
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi, h8]
    simp [hi, h8, show i < 64 by omega, hff]
  · have hff : (0xff#128 : BitVec 128).getLsbD i = false := by
      change ((BitVec.allOnes 8).setWidth 128).getLsbD i = false
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [h8]
    rw [hff, Bool.and_false, BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]

private theorem mapSimdLanes_eq_pure (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    AsmCore.mapSimdLanes q esize v f = pureMapSimdLanes q esize v f := rfl

private theorem zipSimdLanes_eq_pure (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    AsmCore.zipSimdLanes q esize vn vm f = pureZipSimdLanes q esize vn vm f := rfl

private theorem getLsbD_concat8 (b : Nat → BitVec 8) {k : Nat} (hk : k < 64) :
    (((((((b 7 ++ b 6) ++ b 5) ++ b 4) ++ b 3) ++ b 2) ++ b 1) ++ b 0).getLsbD k =
      (b (k / 8)).getLsbD (k % 8) := by
  have hlo : ∀ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (j : Nat), j < 8 →
      (hi ++ lo).getLsbD j = lo.getLsbD j := fun _ _ _ hj => by
    rw [BitVec.getLsbD_append]; simp [hj]
  have hhi : ∀ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (j : Nat), 8 ≤ j →
      (hi ++ lo).getLsbD j = hi.getLsbD (j - 8) := fun _ _ j hj => by
    rw [BitVec.getLsbD_append]; simp [show ¬ j < 8 by omega]
  match hq : k / 8 with
  | 0 => rw [hlo _ _ _ (by omega)]; simp [show k % 8 = k by omega]
  | 1 => rw [hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 = k % 8 by omega]
  | 2 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 - 8 = k % 8 by omega]
  | 3 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 - 8 - 8 = k % 8 by omega]
  | 4 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 - 8 - 8 - 8 = k % 8 by omega]
  | 5 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 - 8 - 8 - 8 - 8 = k % 8 by omega]
  | 6 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hlo _ _ _ (by omega)]; simp [show k - 8 - 8 - 8 - 8 - 8 - 8 = k % 8 by omega]
  | 7 => rw [hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega), hhi _ _ _ (by omega)]; simp [show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 = k % 8 by omega]
  | _ + 8 => omega

private theorem umaxv8b_foldl_expandByteMask (m8 : BitVec 8) :
    (List.range 8).foldl (fun cur i =>
      let lane := (((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then lane else cur) 0#128 =
      if m8 == 0#8 then 0#128 else 0xff#128 := by
  have hlane : ∀ i < 8,
      ((((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128) =
        if m8.getLsbD i then 0xff#128 else 0#128 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hff : (0xff#128 : BitVec 128).getLsbD j = true := by
        change ((BitVec.allOnes 8).setWidth 128).getLsbD j = true
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have hbit : (expandByteMask m8).getLsbD (i * 8 + j) = m8.getLsbD i := by
        have h1 := getLsbD_concat8 (fun l => if m8.getLsbD l then 0xff#8 else 0x00#8) (k := i * 8 + j) (by omega)
        change _ = m8.getLsbD i
        rw [show expandByteMask m8 = (((((((if m8.getLsbD 7 then 0xff#8 else 0x00#8) ++
          (if m8.getLsbD 6 then 0xff#8 else 0x00#8)) ++ (if m8.getLsbD 5 then 0xff#8 else 0x00#8)) ++
          (if m8.getLsbD 4 then 0xff#8 else 0x00#8)) ++ (if m8.getLsbD 3 then 0xff#8 else 0x00#8)) ++
          (if m8.getLsbD 2 then 0xff#8 else 0x00#8)) ++ (if m8.getLsbD 1 then 0xff#8 else 0x00#8)) ++
          (if m8.getLsbD 0 then 0xff#8 else 0x00#8) from rfl, h1]
        rw [show (i * 8 + j) / 8 = i by omega, show (i * 8 + j) % 8 = j by omega]
        cases m8.getLsbD i
        · simp
        · change (BitVec.allOnes 8).getLsbD j = true; rw [BitVec.getLsbD_allOnes]; simp [hj8]
      simp only [show i * 8 + j < 128 by omega, decide_true, Bool.true_and, hbit, hff, Bool.and_true]
      cases m8.getLsbD i
      · simp
      · exact hff.symm
    · have hff : (0xff#128 : BitVec 128).getLsbD j = false := by
        change ((BitVec.allOnes 8).setWidth 128).getLsbD j = false
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj8]
      rw [hff, Bool.and_false]
      cases m8.getLsbD i
      · simp
      · exact hff.symm
  have hstep : ∀ (a b : Bool),
      (if BitVec.ult (if a then 0xff#128 else 0#128) (if b then 0xff#128 else 0#128)
        then (if b then 0xff#128 else 0#128)
        else (if a then 0xff#128 else 0#128)) =
        if (a || b) then 0xff#128 else 0#128 := fun a b => by cases a <;> cases b <;> rfl
  have hfold : ∀ (xs : List Nat) (acc : Bool), (∀ x ∈ xs, x < 8) →
      xs.foldl (fun cur i =>
        if BitVec.ult cur ((((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128)
        then ((((expandByteMask m8).zeroExtend 128) >>> (i * 8)) &&& 0xff#128)
        else cur) (if acc then 0xff#128 else 0#128) =
      if (acc || xs.any (fun i => m8.getLsbD i)) then 0xff#128 else 0#128 := by
    intro xs
    induction xs with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hxs
      simp only [List.foldl_cons, List.any_cons]
      rw [hlane x (hxs x List.mem_cons_self), hstep acc (m8.getLsbD x),
          ih (acc || m8.getLsbD x) (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), Bool.or_assoc]
      rfl
  have h0 := hfold (List.range 8) false (fun x hx => by simpa [List.mem_range] using hx)
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h0
  rw [h0]
  by_cases hz : m8 = 0#8
  · subst hz; simp
  · have hne : (m8 == 0#8) = false := beq_false_of_ne hz
    have hany : (List.range 8).any (fun i => m8.getLsbD i) = true := by
      rw [List.any_eq_true]
      apply Classical.byContradiction; intro h
      apply hz; apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases hb : m8.getLsbD i with
      | false => exact (show (0#8 : BitVec 8).getLsbD i = false by simp).symm
      | true => exact False.elim (h ⟨i, List.mem_range.mpr hi, hb⟩)
    simp [hne, hany]

private theorem bvClz_bvRbit_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (bvClz (bvRbit (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  have hrbit : ∀ k < 64, (bvRbit (expandHighBitMask m8)).getLsbD k =
      if k % 8 = 0 then m8.getLsbD (7 - k / 8) else false := by
    intro k hk
    rw [bvRbit_getLsbD _ hk]
    have h1 := getLsbD_concat8 (fun l => if m8.getLsbD l then 0x80#8 else 0x00#8) (k := 63 - k) (by omega)
    rw [show expandHighBitMask m8 = (((((((if m8.getLsbD 7 then 0x80#8 else 0x00#8) ++
      (if m8.getLsbD 6 then 0x80#8 else 0x00#8)) ++ (if m8.getLsbD 5 then 0x80#8 else 0x00#8)) ++
      (if m8.getLsbD 4 then 0x80#8 else 0x00#8)) ++ (if m8.getLsbD 3 then 0x80#8 else 0x00#8)) ++
      (if m8.getLsbD 2 then 0x80#8 else 0x00#8)) ++ (if m8.getLsbD 1 then 0x80#8 else 0x00#8)) ++
      (if m8.getLsbD 0 then 0x80#8 else 0x00#8) from rfl, h1]
    have h8 : ∀ (b : Bool) (j : Nat), j < 8 →
        (if b then 0x80#8 else 0x00#8).getLsbD j = if j = 7 then b else false := fun b j hj => by
      cases b; · simp
      · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    rw [h8 _ _ (by omega)]
    by_cases h0 : k % 8 = 0
    · simp only [h0, ↓reduceIte, show (63 - k) % 8 = 7 by omega, show (63 - k) / 8 = 7 - k / 8 by omega]
    · simp only [h0, ↓reduceIte, show ¬ (63 - k) % 8 = 7 by omega]
  have hstep1 : ∀ (v : BitVec 64) (a : Nat), v.getLsbD a = false →
      bvClz.go v (a + 1) = bvClz.go v a := fun v a h => by rw [bvClz.go]; simp [h]
  have hgo : ∀ (k : Nat), k < 8 →
      bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - k) * 8 + 8) =
        if m8.getLsbD k then k * 8 + 7 else bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - k) * 8) := by
    intro k hk
    have hf : ∀ d : Nat, d < 7 →
        (bvRbit (expandHighBitMask m8)).getLsbD ((7 - k) * 8 + 1 + d) = false := fun d hd => by
      rw [hrbit _ (by omega)]; simp [show ((7 - k) * 8 + 1 + d) % 8 ≠ 0 by omega]
    rw [show (7 - k) * 8 + 8 = ((7 - k) * 8 + 1 + 6) + 1 by omega, hstep1 _ _ (hf 6 (by omega)),
        show (7 - k) * 8 + 1 + 6 = ((7 - k) * 8 + 1 + 5) + 1 by omega, hstep1 _ _ (hf 5 (by omega)),
        show (7 - k) * 8 + 1 + 5 = ((7 - k) * 8 + 1 + 4) + 1 by omega, hstep1 _ _ (hf 4 (by omega)),
        show (7 - k) * 8 + 1 + 4 = ((7 - k) * 8 + 1 + 3) + 1 by omega, hstep1 _ _ (hf 3 (by omega)),
        show (7 - k) * 8 + 1 + 3 = ((7 - k) * 8 + 1 + 2) + 1 by omega, hstep1 _ _ (hf 2 (by omega)),
        show (7 - k) * 8 + 1 + 2 = ((7 - k) * 8 + 1 + 1) + 1 by omega, hstep1 _ _ (hf 1 (by omega)),
        show (7 - k) * 8 + 1 + 1 = ((7 - k) * 8 + 1 + 0) + 1 by omega, hstep1 _ _ (hf 0 (by omega)),
        show (7 - k) * 8 + 1 + 0 = (7 - k) * 8 + 1 by omega, bvClz.go,
        hrbit ((7 - k) * 8) (by omega)]
    simp only [show ((7 - k) * 8) % 8 = 0 by omega, ↓reduceIte,
      show 7 - ((7 - k) * 8) / 8 = k by omega, show 64 - 1 - (7 - k) * 8 = k * 8 + 7 by omega]
  unfold bvClz lowestSetBit8
  have h0' := hgo 0 (by omega); have h1' := hgo 1 (by omega)
  have h2' := hgo 2 (by omega); have h3' := hgo 3 (by omega)
  have h4' := hgo 4 (by omega); have h5' := hgo 5 (by omega)
  have h6' := hgo 6 (by omega); have h7' := hgo 7 (by omega)
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 0) * 8 + 8))) >>> 3 = _
  rw [h0']; by_cases hb0 : m8.getLsbD 0 = true; · simp [hb0]
  simp only [hb0]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 1) * 8 + 8))) >>> 3 = _
  rw [h1']; by_cases hb1 : m8.getLsbD 1 = true; · simp [hb1]
  simp only [hb1]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 2) * 8 + 8))) >>> 3 = _
  rw [h2']; by_cases hb2 : m8.getLsbD 2 = true; · simp [hb2]
  simp only [hb2]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 3) * 8 + 8))) >>> 3 = _
  rw [h3']; by_cases hb3 : m8.getLsbD 3 = true; · simp [hb3]
  simp only [hb3]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 4) * 8 + 8))) >>> 3 = _
  rw [h4']; by_cases hb4 : m8.getLsbD 4 = true; · simp [hb4]
  simp only [hb4]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 5) * 8 + 8))) >>> 3 = _
  rw [h5']; by_cases hb5 : m8.getLsbD 5 = true; · simp [hb5]
  simp only [hb5]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 6) * 8 + 8))) >>> 3 = _
  rw [h6']; by_cases hb6 : m8.getLsbD 6 = true; · simp [hb6]
  simp only [hb6]
  change (BitVec.ofNat 64 (bvClz.go (bvRbit (expandHighBitMask m8)) ((7 - 7) * 8 + 8))) >>> 3 = _
  rw [h7']; by_cases hb7 : m8.getLsbD 7 = true; · simp [hb7]
  simp only [hb7, Bool.false_eq_true, ↓reduceIte]
  rw [show (7 - 7) * 8 = 0 from rfl, bvClz.go]; rfl

private theorem packMask8_congr {p q : Nat → Bool} (h : ∀ i < 8, p i = q i) :
    packMask8 p = packMask8 q := by
  unfold packMask8
  rw [h 7 (by omega), h 6 (by omega), h 5 (by omega), h 4 (by omega),
      h 3 (by omega), h 2 (by omega), h 1 (by omega), h 0 (by omega)]

/-! ## 2. Spatial Slot Focusing on `TableBucketsOwn` -/

private theorem tableBucketsPrefixOwn_focus (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} : ∀ n, idx < n →
      TableBucketsPrefixOwn ctrl entries n ⊢
        BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]?.getD .empty) ∗
        (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]?.getD .empty) -∗
          TableBucketsPrefixOwn ctrl entries n)
  | 0, h => by omega
  | n + 1, h => by
      dsimp only [TableBucketsPrefixOwn]
      by_cases heq : idx = n
      · subst heq
        ipm enter
        ipm goal split left [H1]
        · ipm goal exact H1
        · ipm intro hs
          ipm frame
      · ipm enter
        ipm have [hslot, hback] by tableBucketsPrefixOwn_focus ctrl entries (idx := idx) n (by omega)
        ipm goal split left [hslot]
        · ipm goal exact hslot
        · ipm intro hslot
          ipm have hp from hyp hback with [hyp hslot]
          ipm frame

private theorem tableBucketsOwn_focus_key {ctrl : BitVec 64} {entries : List BucketEntry}
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗ TableBucketsOwn ctrl entries) := by
  unfold TableBucketsOwn
  ipm enter
  ipm have [hslot, hback1] by tableBucketsPrefixOwn_focus ctrl entries entries.length hidx
  simp only [hget, Option.getD_some, BucketSlotOwn]
  have hslice : AtomSep.Pure.readSlice (leBytes64 k' ++ leBytes64 v') 0 8 = leBytes64 k' := by
    simp only [AtomSep.Pure.readSlice, List.drop_zero]
    exact List.take_left' (show (leBytes64 k').length = 8 from rfl)
  have hfocus : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v')) := by
    simpa [hslice] using ptsTo_focus_ro (base := bucketSlotAddr ctrl idx)
      (addr := bucketSlotAddr ctrl idx) (dq := .full)
      (fullBs := leBytes64 k' ++ leBytes64 v') (off := 0) (len := 8)
      (by simp) (by simp)
  ipm have [hkey, hback2] by hfocus
  ipm goal split left [hkey]
  · ipm goal exact hkey
  · ipm intro hkey
    ipm have hslot from hyp hback2 with [hyp hkey]
    ipm have htbl from hyp hback1 with [hyp hslot]
    ipm goal exact htbl

private abbrev allFF128 : BitVec 128 := 0xffffffffffffffffffffffffffffffff#128
private abbrev dupTag8b (key : BitVec 64) : BitVec 128 :=
  AsmCore.mapSimdLanes false 8 0#128 fun _ =>
    BitVec.zeroExtend 128 ((fxState key) >>> 57) &&& 255#128
private abbrev retOf (key : BitVec 64) (m : CliMap) : BitVec 64 :=
  if (cliMapLookup key m).isSome then 1#64 else 0#64
private abbrev ctrlWord (entries : List BucketEntry) (k pos : Nat) : BitVec 128 :=
  (leWord64 (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) pos).zeroExtend 128
private abbrev NoMatchAt (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) (l : Nat) : Prop :=
  groupLaneByte entries pos l = h2Tag key → ∀ val : BitVec 64,
    entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ckBlk (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg
    hbContainsKey_l2 ab post tailPost onExit blk args



/-! ## 3. Machine-Level Contracts (`hb_contains_key_atom_ok` & `hb_contains_key_ok`) -/

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m =
      (∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          RefinesAssocMap entries m⌝ ∗
        (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
          ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
          ptsTo (mapPtr + 24#64) .full (leBytes64 h.items)) ∗
        TableBackingOwn block h entries) := rfl

private theorem tableBackingOwn_allocated (block : BitVec 64 → Nat → SepProp)
    (h : RawMapHdr) (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries =
      (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte))) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => simp at hlen; have := Nat.two_pow_pos k; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]

/-- Inner loop (Blocks 3 ↔ 4 → Block 8 or Block 5): scans set match-mask lanes in a group. -/
private theorem hb_contains_key_inner_loop
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp} {ctrl key : BitVec 64} {k pos step : Nat}
    {entries : List BucketEntry} {m : CliMap}
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (href : RefinesAssocMap entries m)
    (hret1 : (∃ v', cliMapLookup key m = some v') →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.int .w64 1#64])
    (hcont : (∀ l < 8, NoMatchAt entries k pos key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      ckBlk prog ext cfg onExit ab post tailPost 5
        [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
         .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 (BitVec.ofNat 64 pos),
         .v128 (dupTag8b key), .v128 allFF128, .v128 (ctrlWord entries k pos)]) :
    ∀ (n : Nat) (curMask : BitVec 8), curMask.toNat < n → curMask ≠ 0#8 →
      (∀ l < 8, curMask.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, curMask.getLsbD l = false → NoMatchAt entries k pos key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      ckBlk prog ext cfg onExit ab post tailPost 3
        [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
         .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 (BitVec.ofNat 64 pos),
         .v128 (dupTag8b key), .v128 allFF128, .v128 (ctrlWord entries k pos),
         .int .w64 (expandHighBitMask curMask)]
  | 0, _, hn, _, _, _ => by omega
  | n + 1, curMask, hn, hcur_ne, hsub, hdels => by
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      let lane := lowestSetBit8 curMask
      obtain ⟨hlane_lt, hlane_set, _⟩ := lowestSetBit8_spec hcur_ne
      change lane < 8 at hlane_lt
      change curMask.getLsbD lane = true at hlane_set
      have hgl := hsub lane hlane_lt hlane_set
      have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) :=
        fun ⟨hb4, hlo, hhi⟩ =>
          h2Tag_ne_tagEmpty key (hgl.symm.trans (groupLaneByte_of_four_pad hb4 hlo hhi))
      let idx := (pos + lane) % (2 ^ k)
      have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hctrl_idx : (entries[idx]'(by omega)).ctrlByte = h2Tag key := by
        unfold groupLaneByte at hgl; dsimp only at hgl; simp only [hnot_pad, ↓reduceIte] at hgl
        rwa [show entries[(pos + lane) % entries.length]? = some (entries[idx]'(by omega)) by
          simp only [hlen]; exact List.getElem?_eq_getElem (by omega)] at hgl
      obtain ⟨k', v', hent_eq, _⟩ := isFull_of_ctrlByte_eq_h2Tag hctrl_idx
      have hget_kv : entries[idx]? = some (.full k' v') := by
        rw [List.getElem?_eq_getElem (by omega), hent_eq]
      have haddr_eq :
          (ctrl - (((BitVec.ofNat 64 pos +
            BitVec.ofNat 64 (bvClz (bvRbit (expandHighBitMask curMask))) >>> 3) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) <<< 4)) + 0xfffffffffffffff0#64 =
          bucketSlotAddr ctrl idx := by
        rw [bvClz_bvRbit_expandHighBitMask_shr3, and_two_pow_sub_one_eq _ hk30,
            show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega]
        exact inner_slot_addr_eq ctrl
      ipm enter as [hF, hB, hC]
      ipm have [hslotKey, hback_bk] consuming hB by tableBucketsOwn_focus_key (by omega) hget_kv
      v5_ipm_do prog_enter
      repeat (v5_ipm_do prog_pure)
      rw [haddr_eq]
      v5_ipm_do prog_steps_block
      ipm have hbuckets from hyp hback_bk with [hyp hslotKey]
      split
      · rename_i hkeq
        have hk_eq : key = k' := eq_of_beq hkeq
        subst hk_eq
        have hlook : cliMapLookup key m = some v' :=
          (assocLookup_eq_cliMapLookup key m).symm.trans ((href.2.2 key v').mpr ⟨idx, hget_kv⟩)
        v5_ipm_do prog_steps_block
        ipm goal apply by hret1 ⟨v', hlook⟩
        ipm frame
      · rename_i hkne
        have hk_ne : key ≠ k' := fun heq => hkne (by rw [heq]; exact beq_self_eq_true _)
        v5_ipm_do prog_steps_block
        let nextMask := (curMask - 1#8) &&& curMask
        obtain ⟨hnext_lt, hnext_bits⟩ := clearLowest8_spec hcur_ne
        change nextMask.toNat < curMask.toNat at hnext_lt
        have hclr' :
            (expandHighBitMask curMask - 1#64) &&& expandHighBitMask curMask =
            expandHighBitMask nextMask := clearLowest_expandHighBitMask curMask
        have hdels' : ∀ l < 8, nextMask.getLsbD l = false → NoMatchAt entries k pos key l :=
          fun l hl hnb hgl_l val hbad => by
            rw [hnext_bits l hl] at hnb
            by_cases hll : l = lane
            · subst hll
              change entries[idx]? = some (.full key val) at hbad
              rw [hget_kv] at hbad; injection hbad with hf; injection hf with hke _
              exact hk_ne hke.symm
            · rw [decide_eq_true hll, Bool.true_and] at hnb
              exact hdels l hl hnb hgl_l val hbad
        rw [hclr']
        split
        · rename_i hnext_nz
          have hnext_ne : nextMask ≠ 0#8 := fun hz => by
            rw [hz, show expandHighBitMask 0#8 = 0#64 from rfl] at hnext_nz
            exact absurd hnext_nz (by decide)
          ipm goal apply by hb_contains_key_inner_loop hk30 hlen hpos href hret1 hcont n nextMask
            (by omega) hnext_ne
            (fun l hl hnb => hsub l hl (by rw [hnext_bits l hl, Bool.and_eq_true] at hnb; exact hnb.2))
            hdels'
          ipm frame
        · rename_i hnext_z
          have hnext_zero : nextMask = 0#8 := by
            have h0 : expandHighBitMask nextMask = 0#64 :=
              Classical.byContradiction fun hne => hnext_z (bne_iff_ne.mpr hne)
            exact (expandHighBitMask_eq_zero_iff nextMask).mp h0
          ipm goal apply by hcont (fun l hl => hdels' l hl (by rw [hnext_zero]; simp))
          ipm frame

/-- Outer triangular NEON probe loop (Blocks 2 → 3/4/5 → 6 → 2 or 7/8). -/
private theorem hb_contains_key_outer_loop
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp} {ctrl key : BitVec 64} {k growthLeft items : Nat}
    {entries : List BucketEntry} {m : CliMap}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m)
    (hret0 : cliMapLookup key m = none →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.int .w64 0#64])
    (hret1 : (∃ v', cliMapLookup key m = some v') →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.int .w64 1#64]) :
    ∀ (rem step : Nat) (rawPos : BitVec 64), step + rem = 2 ^ k →
      rawPos &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step → l < 8 →
        NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      ckBlk prog ext cfg onExit ab post tailPost 2
        [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
         .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 rawPos,
         .v128 (dupTag8b key), .v128 allFF128]
  | 0, step, _, hrem, _, hno_empty, _ => by
      exfalso
      rcases hinv with ⟨rfl, _, _⟩ | ⟨k', _, _, hlen', hitems, hcap, _⟩
      · simp at hlen; have := Nat.two_pow_pos k; omega
      · have hk_eq : k' = k := Classical.byContradiction fun hne => by
          have := hlen'.symm.trans hlen
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
            have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt <;> omega
        subst hk_eq
        obtain ⟨s, l, hs, hl, hem⟩ := exists_probe_empty_group (fxHash key) hk2 hlen hitems hcap
        exact hno_empty s l (by omega) hl hem
  | rem + 1, step, rawPos, hrem, hraw, hno_empty, hno_match_prev => by
      let pos := probeGroupPos (fxHash key) (2 ^ k) step
      let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_shape : entries.length = 4 ∨ 8 ≤ entries.length :=
        if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen)
        else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega)
      have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 := by
        dsimp only [ctrlBs]; rw [← hlen]
        exact mirrorCtrlBytes_length (List.length_map _) hb_shape
      have hlane_ctrl : ∀ i < 8, byteLane64 (leWord64 ctrlBs pos) i =
          groupLaneByte entries pos i := fun i hi => by
        dsimp only [ctrlBs]; rw [← hlen]
        exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
      let matchMask := packMask8 (fun i => groupLaneByte entries pos i == h2Tag key)
      let emptyMask := packMask8 (fun i => groupLaneByte entries pos i == TAG_EMPTY)
      have hdup_eq : dupTag8b key = pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128) := by
        unfold dupTag8b
        rw [mapSimdLanes_eq_pure]
        have hf : (fun _ : BitVec 128 => BitVec.zeroExtend 128 (fxState key >>> 57) &&& 255#128) =
            (fun _ : BitVec 128 => (h2Tag key).zeroExtend 128) :=
          funext fun _ => fxState_h2Tag_trunc key
        rw [hf]
      have hmatch_eq :
          BitVec.truncate 64
              (AsmCore.zipSimdLanes false 8 (ctrlWord entries k pos) (dupTag8b key)
                (fun a b => if a == b then 0xff#128 else 0#128)) &&&
            0x8080808080808080#64 =
          expandHighBitMask matchMask := by
        rw [hdup_eq, zipSimdLanes_eq_pure]
        have hc := cmeq_dup8b_eq_expandByteMask (leWord64 ctrlBs pos) (h2Tag key)
        dsimp only at hc
        change BitVec.truncate 64
          (pureZipSimdLanes false 8 ((leWord64 ctrlBs pos).zeroExtend 128)
            (pureMapSimdLanes false 8 0#128 (fun _ => (h2Tag key).zeroExtend 128))
            (fun a b => let cond := if true then a == b else (a &&& b) != 0#128
                        if cond then (1#128 <<< 8) - 1#128 else 0#128)) &&& BITMASK_MASK = _
        rw [hc, Pure.truncate64_zeroExtend128, expandByteMask_and_bitmask]
        exact congrArg expandHighBitMask (packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
      have hempty_eq :
          AsmCore.zipSimdLanes false 8 (ctrlWord entries k pos) allFF128
            (fun a b => if a == b then 0xff#128 else 0#128) =
          (expandByteMask emptyMask).zeroExtend 128 := by
        rw [zipSimdLanes_eq_pure]
        have hc := cmeq_allOnes8b_eq_expandByteMask (leWord64 ctrlBs pos) allFF128 rfl
        change pureZipSimdLanes false 8 ((leWord64 ctrlBs pos).zeroExtend 128) allFF128
          (fun a b => let cond := if true then a == b else (a &&& b) != 0#128
                      if cond then (1#128 <<< 8) - 1#128 else 0#128) = _
        rw [hc]
        exact congrArg (fun x => (expandByteMask x).zeroExtend 128)
          (packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
      have hafter :
          (∀ l < 8, NoMatchAt entries k pos key l) →
          Frame ∗ TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full ctrlBs ⊢
            ckBlk prog ext cfg onExit ab post tailPost 5
              [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
               .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 (BitVec.ofNat 64 pos),
               .v128 (dupTag8b key), .v128 allFF128, .v128 (ctrlWord entries k pos)] := by
        intro hgroup
        have hno_match_le : ∀ s l : Nat, s ≤ step → l < 8 →
            NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l :=
          fun s l hs hl =>
            if hlt : s < step then hno_match_prev s l hlt hl
            else (show s = step by omega) ▸ hgroup l hl
        ipm enter as [hF, hB, hC]
        v5_ipm_do prog_steps_block
        rw [hempty_eq, umaxv8b_foldl_expandByteMask]
        by_cases hem_zero : emptyMask = 0#8
        · simp only [hem_zero, beq_self_eq_true, ↓reduceIte]
          have hcond_f : ((((0#128 : BitVec 128).truncate 32).zeroExtend 64 &&& 1#64) != 0#64) = false := rfl
          try simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          rw [hstep8]
          ipm goal apply by hb_contains_key_outer_loop hk2 hk30 hlen hinv href hret0 hret1
            rem (step + 1) (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8))
            (by omega) (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
            (fun s l hs hl => by
              by_cases hlt : s < step
              · exact hno_empty s l hlt hl
              · have hs_eq : s = step := by omega
                subst hs_eq; intro hbad
                have h0 := (packMask8_eq_zero_iff _).mp hem_zero l hl
                rw [hbad, beq_self_eq_true] at h0; cases h0)
            (fun s l hs => hno_match_le s l (by omega))
          ipm frame
        · have hne_beq : (emptyMask == 0#8) = false := beq_false_of_ne hem_zero
          simp only [hne_beq, Bool.false_eq_true, ↓reduceIte]
          have hcond_t : ((((0xff#128 : BitVec 128).truncate 32).zeroExtend 64 &&& 1#64) != 0#64) = true := rfl
          try simp only [hcond_t, ↓reduceIte]
          obtain ⟨eLane, heLane_lt, heLane_eq⟩ := (packMask8_ne_zero_iff _).mp hem_zero
          have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href
            heLane_lt (eq_of_beq heLane_eq) hno_empty hno_match_le
          v5_ipm_do prog_steps_block
          ipm goal apply by hret0 hnone
          ipm frame
      -- Step Block 2: load 8-byte control group & branch on match mask
      have hpos8 : pos + 8 ≤ ctrlBs.length := by rw [hctrlBs_len]; omega
      have hfocus_ctrl : ptsTo ctrl .full ctrlBs ⊢
          ptsTo (ctrl + BitVec.ofNat 64 pos) .full (leBytes64 (leWord64 ctrlBs pos)) ∗
          (ptsTo (ctrl + BitVec.ofNat 64 pos) .full (leBytes64 (leWord64 ctrlBs pos)) -∗
            ptsTo ctrl .full ctrlBs) := by
        simpa [readSlice8_eq_leBytes64 ctrlBs hpos8] using
          (ptsTo_focus_ro (base := ctrl) (addr := ctrl + BitVec.ofNat 64 pos)
            (dq := .full) (fullBs := ctrlBs) (off := pos) (len := 8) rfl hpos8)
      ipm enter as [hF, hB, hC]
      ipm have [hgrp, hback_ctrl] consuming hC by hfocus_ctrl
      v5_ipm_do prog_enter
      v5_ipm_do prog_pure_n 2
      rw [hraw]
      v5_ipm_do prog_steps_block
      ipm have hctrlBytes from hyp hback_ctrl with [hyp hgrp]
      rw [hmatch_eq]
      split
      · rename_i hno_m
        have hm_zero : matchMask = 0#8 :=
          (expandHighBitMask_eq_zero_iff matchMask).mp (eq_of_beq hno_m)
        ipm goal apply by hafter (fun l hl hgl => by
          exfalso
          have h0 := (packMask8_eq_zero_iff _).mp hm_zero l hl
          rw [hgl, beq_self_eq_true] at h0; cases h0)
        ipm frame
      · rename_i hhas_m
        have hm_ne : matchMask ≠ 0#8 := fun hz => by
          rw [hz, show expandHighBitMask 0#8 = 0#64 from rfl] at hhas_m
          exact hhas_m rfl
        ipm goal apply by hb_contains_key_inner_loop hk30 hlen hpos_lt href hret1 hafter
          256 matchMask matchMask.isLt hm_ne
          (fun l hl hbit => eq_of_beq (by rwa [packMask8_getLsbD _ hl] at hbit))
          (fun l hl hbit hgl => by
            exfalso
            rw [packMask8_getLsbD _ hl, hgl, beq_self_eq_true] at hbit
            cases hbit)
        ipm frame

/-- Atom-level contract for `hbContainsKeyAtom` (`hashbrown_contains_key`). -/
theorem hb_contains_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbContainsKeyAtom.id) ctx
      (hbContainsKeySpec block mapPtr key entries m) := by
  have hven : ctx ⊢ AtomVeneersLoaded hashbrown_contains_keyAtom pl := by
    ipm enter
    ipm goal apply by atomVeneersLoaded_of_noRelocs rfl
    ipm frame!
  refine abiCallOk_of_midFn_ext 0 0 2 1 hbContainsKey_l2
    ([] : List (Arm64ExtCallee onExit ctx hbContainsKey_ccTable .sysv))
    (hbContainsKey_hints.frameSize + hbContainsKey_hints.maxCalleeStack)
    (fun xs =>
      match xs with
      | [x0, x1] => ⌜x0 = mapPtr ∧ x1 = key⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] => ⌜r0 = retOf key m⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [hbContainsKeySpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [hbContainsKeySpec, aapcs64GprVals, retOf]; exact Entails.refl _)
    (fun envCtx _ _ _ _ =>
      hbContainsKey_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
        prog_inline; intro ab _
        ipm enter as [hctx, [pure hx, hmap]]
        rcases hx with ⟨hx0, hx1⟩
        subst x0 x1
        ipm have exists h, [pure hmeta, [hctrl, hmask, hgl, hitems], hback] consuming hmap by
          u64MapOwn_open block mapPtr entries m
        v5_ipm_do prog_steps_block
        have ⟨_, _, _, hinv, href⟩ := hmeta
        split
        · rename_i hz
          have hitems0 : h.items = 0#64 := eq_of_beq hz
          have hlook : cliMapLookup key m = none :=
            cliMapLookup_empty_of_items_zero key
              ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href
          v5_ipm_do prog_steps_block
          simp only [matchGprList, retOf, hlook, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          ipm goal split left []
          · ipm goal pure; trivial
          · rw [u64MapOwn_open]
            ipm goal exists h
            ipm goal split left []
            · ipm goal pure; exact hmeta
            · ipm frame!
        · rename_i hnz
          have hitems_ne : h.items ≠ 0#64 := fun h0 => hnz (by rw [h0]; rfl)
          obtain ⟨k, hk2, hk30, hlen⟩ :=
            allocated_of_items_ne_zero_ck hinv (fun hz => hitems_ne (BitVec.eq_of_toNat_eq hz))
          let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
          ipm have [pure hbp, hblk, hbuckets, hctrlBytes] consuming hback by
            tableBackingOwn_allocated block h entries hlen
          v5_ipm_do prog_steps_block
          rw [hbp.1]
          let Frame : SepProp :=
            ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
            ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
            ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
            block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
          have hpack : Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
              U64MapOwn block mapPtr entries m := by
            rw [u64MapOwn_open]
            ipm enter
            dsimp only [Frame]
            ipm have [h0, h1, h2, h3, hb] from hyp H
            ipm goal exists h
            ipm goal split left []
            · ipm goal pure; exact hmeta
            · ipm goal split left [h0, h1, h2, h3]
              · rw [hbp.1]; ipm frame
              · rw [tableBackingOwn_allocated block h entries hlen]
                ipm goal split left []
                · ipm goal pure; exact hbp
                · ipm frame
          have hret0 : cliMapLookup key m = none →
              Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
                matchGprList 1 [.int .w64 0#64] (fun rs =>
                  match rs with
                  | [r0] => ⌜r0 = retOf key m⌝ ∗ U64MapOwn block mapPtr entries m
                  | _ => ⌜False⌝) := by
            intro hnone
            simp only [matchGprList, retOf, hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            ipm enter
            ipm goal split left []
            · ipm goal pure; trivial
            · ipm goal apply by hpack; ipm frame
          have hret1 : (∃ v', cliMapLookup key m = some v') →
              Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
                matchGprList 1 [.int .w64 1#64] (fun rs =>
                  match rs with
                  | [r0] => ⌜r0 = retOf key m⌝ ∗ U64MapOwn block mapPtr entries m
                  | _ => ⌜False⌝) := by
            rintro ⟨v', hsome⟩
            simp only [matchGprList, retOf, hsome, Option.isSome_some, ↓reduceIte]
            ipm enter
            ipm goal split left []
            · ipm goal pure; trivial
            · ipm goal apply by hpack; ipm frame
          ipm goal apply by hb_contains_key_outer_loop hk2 hk30 hlen hinv href hret0 hret1
            (2 ^ k) 0 (fxHash key) (by omega)
            (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero])
            (fun _ _ hs => by omega) (fun _ _ hs => by omega)
          dsimp only [Frame]
          ipm frame!)
    (hEntryCc := by decide)
    (hStack := by dsimp only [hbContainsKeySpec]; decide)

/-- Symbol-level contract for `hashbrown_contains_key` matching `HashbrownMapOps.contains_key_ok`. -/
@[fn_spec "hashbrown_contains_key"]
theorem hb_contains_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_contains_key") ctx
      (hbContainsKeySpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_contains]
  exact hb_contains_key_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown.Proofs.V2

end
