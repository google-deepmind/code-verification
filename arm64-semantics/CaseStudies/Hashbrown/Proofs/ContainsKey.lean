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
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.IR.SimdLib

/-!
# Machine Verification of `hashbrown_contains_key` (`CaseStudies.Hashbrown.Proofs.ContainsKey`)

Verifies `hashbrown_contains_key(&map, k)` against `hbContainsKeySpec` via `ProofLib.VDec.Extract`:
- Fast exit (`items == 0`): returns `0` immediately (`m = []`, so `cliMapLookup k m = none`).
- Triangular 8-byte NEON probe loop over the cyclic `--emit-pure` shallow evaluator
  `hbContainsKeyPureFuelBlk0..8`, lifted to `AbiCallOk` via `liftFnAtom_pure_sound`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process Carbon Carbon.ObjLink
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.ContainsKeyDecomp
open VDec.Lift VDec.Extract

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

private theorem word64OfBytesLE_readSlice_eq (bs : List (BitVec 8)) (pos : Nat) :
    Arm64.word64OfBytesLE (Carbon.Pure.readSlice bs pos 8) 0 = leWord64 bs pos := by
  have hget : ∀ i < 8, (Carbon.Pure.readSlice bs pos 8).getD i 0#8 = bs.getD (pos + i) 0#8 := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, Carbon.Pure.readSlice]
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  unfold leWord64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  simp only [Nat.zero_add, Nat.add_zero,
    show (0 : Nat) + 4 = 4 from rfl,
    hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    Nat.add_assoc]

private theorem clearBit8_spec {m8 : BitVec 8} {lane : Nat}
    (hlane : lane < 8) (hset : m8.getLsbD lane = true) :
    let m8' := m8 &&& ~~~(1#8 <<< lane)
    m8'.toNat < m8.toNat ∧
    ∀ l < 8, m8'.getLsbD l = (decide (l ≠ lane) && m8.getLsbD l) := by
  have hbits : ∀ l < 8, (m8 &&& ~~~(1#8 <<< lane)).getLsbD l = (decide (l ≠ lane) && m8.getLsbD l) := by
    intro l hl
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    by_cases hll : l = lane
    · subst hll; simp [hl]
    · by_cases hlt : l < lane
      · simp [hl, hll, hlt]
      · have h1 : (1#8 : BitVec 8).getLsbD (l - lane) = false := by
          rw [BitVec.getLsbD]
          cases hd : l - lane with
          | zero => omega
          | succ d => simp [Nat.testBit_succ]
        simp [hl, hll, hlt, h1]
  have hle : (m8 &&& ~~~(1#8 <<< lane)).toNat ≤ m8.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : (m8 &&& ~~~(1#8 <<< lane)) ≠ m8 := fun heq => by
    have hb := congrArg (fun x => x.getLsbD lane) heq
    rw [hbits lane hlane] at hb
    simp [hset] at hb
  exact ⟨Nat.lt_of_le_of_ne hle (fun h => hne (BitVec.eq_of_toNat_eq h)), hbits⟩

private theorem packMask8_ne_zero_exists (p : Nat → Bool) (hne : VDec.IR.packMask8 p ≠ 0#8) :
    ∃ l < 8, p l = true :=
  Classical.byContradiction fun hall => by
    apply hne
    rw [VDec.IR.packMask8_eq_zero_iff]
    intro l hl
    cases hp : p l with
    | false => rfl
    | true => exact False.elim (hall ⟨l, hl, hp⟩)

private theorem fxState_h2Tag_trunc (key : BitVec 64) :
    ((fxState key >>> 57).truncate 32).truncate 8 = h2Tag key := by
  rw [fxState_ushiftRight_57_eq_zeroExtend]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-! ## 2. Spatial `regionsOwn` & `readMemRegions` Helpers -/

private def rawMapHdrBytes (h : RawMapHdr) : List (BitVec 8) :=
  leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items

private theorem rawMapHdrOwn_eq_ptsTo (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h = ptsTo mapPtr .full (rawMapHdrBytes h) := by
  unfold rawMapHdrOwn rawMapHdrBytes ptsToU64
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      show (leBytes64 h.ctrl).length = 8 from rfl, show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).length = 16 from rfl,
      show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft).length = 24 from rfl]; sep_perm

private def fullSlotRegions (ctrl : BitVec 64) (entries : List BucketEntry) : Nat → List SepRegion
  | 0 => []
  | n + 1 => match entries[n]?.getD .empty with
    | .full k v => (bucketSlotAddr ctrl n, .full, leBytes64 k ++ leBytes64 v) :: fullSlotRegions ctrl entries n
    | _ => fullSlotRegions ctrl entries n

private def uninitSlots (ctrl : BitVec 64) (entries : List BucketEntry) : Nat → SepProp
  | 0 => emp
  | n + 1 => match entries[n]?.getD .empty with
    | .full _ _ => uninitSlots ctrl entries n
    | _ => uninitSlots ctrl entries n ∗ ptsToUninit (bucketSlotAddr ctrl n) 16

private theorem tableBucketsPrefixOwn_split (ctrl : BitVec 64) (entries : List BucketEntry) :
    ∀ n, TableBucketsPrefixOwn ctrl entries n = (regionsOwn (fullSlotRegions ctrl entries n) ∗ uninitSlots ctrl entries n)
  | 0 => by simp [TableBucketsPrefixOwn, fullSlotRegions, uninitSlots, regionsOwn]
  | n + 1 => by
      simp only [TableBucketsPrefixOwn, fullSlotRegions, uninitSlots]; rw [tableBucketsPrefixOwn_split ctrl entries n]
      cases entries[n]?.getD .empty <;> simp only [BucketSlotOwn, regionsOwn] <;> sep_perm

private theorem ptsTo_full_disjoint {a1 a2 : BitVec 64} {dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hb1 : a1.toNat + bs1.length ≤ 2 ^ 64) (hb2 : a2.toNat + bs2.length ≤ 2 ^ 64) :
    ptsTo a1 .full bs1 ∗ ptsTo a2 dq2 bs2 ⊢
      ⌜bs1.length = 0 ∨ bs2.length = 0 ∨ a1.toNat + bs1.length ≤ a2.toNat ∨ a2.toNat + bs2.length ≤ a1.toNat⌝ ∗
        ptsTo a1 .full bs1 ∗ ptsTo a2 dq2 bs2 := by
  by_cases h : bs1.length = 0 ∨ bs2.length = 0 ∨ a1.toNat + bs1.length ≤ a2.toNat ∨ a2.toNat + bs2.length ≤ a1.toNat
  · exact pure_sepConj_intro_left h Entails.rfl
  · let x := max a1.toNat a2.toNat
    have hx {a : BitVec 64} (hle : a.toNat ≤ x) (hlt : x < 2 ^ 64) : a + BitVec.ofNat 64 (x - a.toNat) = BitVec.ofNat 64 x :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [ptsTo_split_three_eq (base := a1) (bs := bs1) (off := x - a1.toNat) (len := 1) (by omega) (by omega),
        ptsTo_split_three_eq (base := a2) (bs := bs2) (off := x - a2.toNat) (len := 1) (by omega) (by omega),
        hx (by omega) (by omega), hx (by omega) (by omega)]
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _
      (ptsTo_disjoint_full (addr := BitVec.ofNat 64 x) (dq := dq2)
        (bs1 := (bs1.drop (x - a1.toNat)).take 1) (bs2 := (bs2.drop (x - a2.toNat)).take 1)
        (by simp; omega) (by simp; omega)))) (pure_sepConj_elim_left False.elim)

private theorem readMemRegions_cons_skip {base addr : BitVec 64} {bs : List (BitVec 8)} {rest : List ReadRegion}
    (hb : base.toNat + bs.length ≤ 2 ^ 64) (hout : addr.toNat < base.toNat ∨ base.toNat + bs.length ≤ addr.toNat) :
    readMemRegions ((base, bs) :: rest) addr .X64 = readMemRegions rest addr .X64 := by
  have hfail : ¬ ((addr - base).toNat + 8 ≤ bs.length) := by rw [BitVec.toNat_sub]; omega
  conv => lhs; unfold readMemRegions
  simp only [MemWidth.bytes, hfail, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem bucketSlotAddr_toNat {ctrl allocBase : BitVec 64} {buckets idx : Nat}
    (hctrl : ctrl.toNat = allocBase.toNat + 16 * buckets) (hidx : idx < buckets) :
    (bucketSlotAddr ctrl idx).toNat = allocBase.toNat + 16 * (buckets - 1 - idx) := by
  unfold bucketSlotAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := ctrl.isLt; omega

private theorem fullSlots_disjoint_read (mapPtr ctrl allocBase : BitVec 64) (hdrBs : List (BitVec 8))
    (entries : List BucketEntry) (hmap : mapPtr.toNat + hdrBs.length ≤ 2 ^ 64) (hhdr : 0 < hdrBs.length)
    (hctrl : ctrl.toNat = allocBase.toNat + 16 * entries.length) :
    ∀ n ≤ entries.length,
      ptsTo mapPtr .full hdrBs ∗ regionsOwn (fullSlotRegions ctrl entries n) ⊢
        ⌜∀ idx k' v', idx < n → entries[idx]? = some (.full k' v') →
          (mapPtr.toNat + hdrBs.length ≤ (bucketSlotAddr ctrl idx).toNat ∨ (bucketSlotAddr ctrl idx).toNat + 16 ≤ mapPtr.toNat) ∧
          readMemRegions (sepRegionsToMem (fullSlotRegions ctrl entries n)) (bucketSlotAddr ctrl idx) .X64 = some (leBytes64 k')⌝ ∗
        ptsTo mapPtr .full hdrBs ∗ regionsOwn (fullSlotRegions ctrl entries n)
  | 0, _ => pure_sepConj_intro_left (fun _ _ _ h => by omega) Entails.rfl
  | n + 1, hn => by
      simp only [fullSlotRegions]; cases hcur : entries[n]?.getD .empty with
      | empty | deleted =>
          exact Entails.trans (fullSlots_disjoint_read mapPtr ctrl allocBase hdrBs entries hmap hhdr hctrl n (by omega))
            (pure_sepConj_elim_left fun hr => pure_sepConj_intro_left (fun idx k' v' hlt hget =>
              hr idx k' v' (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h => by subst h; simp [hget] at hcur) hget) Entails.rfl)
      | full k0 v0 =>
          have han := bucketSlotAddr_toNat hctrl (by omega : n < entries.length)
          have hctrl_lt := ctrl.isLt; have hlen16 : (leBytes64 k0 ++ leBytes64 v0).length = 16 := rfl
          dsimp only [regionsOwn]
          refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (regionsOwn (fullSlotRegions ctrl entries n))
            (ptsTo_full_disjoint (dq2 := .full) hmap (by omega : (bucketSlotAddr ctrl n).toNat + (leBytes64 k0 ++ leBytes64 v0).length ≤ 2 ^ 64))) ?_)
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hdn => Entails.trans (by sep_perm) (Entails.trans
            (sepConj_mono_left (ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k0 ++ leBytes64 v0))
              (fullSlots_disjoint_read mapPtr ctrl allocBase hdrBs entries hmap hhdr hctrl n (by omega))) ?_)
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrest => pure_sepConj_intro_left (fun idx k' v' hlt hget => ?_) (by sep_perm)
          by_cases heq : n = idx
          · subst heq; simp only [hget, Option.getD_some, BucketEntry.full.injEq] at hcur; rcases hcur with ⟨rfl, rfl⟩
            exact ⟨by omega, by
              simp only [sepRegionsToMem, List.map_cons, readMemRegions, MemWidth.bytes, BitVec.sub_self,
                BitVec.toNat_zero, Nat.zero_add, hlen16, show 8 ≤ 16 by omega, decide_true, ↓reduceIte]
              rw [Carbon.Pure.readSlice, List.drop_zero, List.take_left' (show (leBytes64 k').length = 8 from rfl)]⟩
          · have hai := bucketSlotAddr_toNat hctrl (by omega : idx < entries.length)
            have ⟨hd, hr⟩ := hrest idx k' v' (by omega) hget
            exact ⟨hd, by simp only [sepRegionsToMem, List.map_cons]; rw [readMemRegions_cons_skip (by omega) (by omega)]; exact hr⟩

private theorem readMemRegions_hdr (mapPtr : BitVec 64) (h : RawMapHdr) (rest : List ReadRegion) :
    readMemRegions ((mapPtr, rawMapHdrBytes h) :: rest) (mapPtr + 0x18#64) .X64 = some (leBytes64 h.items) ∧
    readMemRegions16 ((mapPtr, rawMapHdrBytes h) :: rest) mapPtr = some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) := by
  have hlen32 : (rawMapHdrBytes h).length = 32 := by simp [rawMapHdrBytes]
  have hsub : (mapPtr + 0x18#64 - mapPtr).toNat = 24 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  refine ⟨by
    simp only [readMemRegions, MemWidth.bytes, hsub, hlen32, show 24 + 8 ≤ 32 by omega, decide_true, ↓reduceIte]
    unfold Carbon.Pure.readSlice rawMapHdrBytes
    rw [List.drop_left' (show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft).length = 24 from rfl),
        List.take_of_length_le (show (leBytes64 h.items).length ≤ 8 by simp)], by
    simp only [readMemRegions16, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, hlen32, show 16 ≤ 32 by omega, decide_true, ↓reduceIte]
    unfold Carbon.Pure.readSlice rawMapHdrBytes
    rw [List.drop_zero, List.append_assoc (leBytes64 h.ctrl ++ leBytes64 h.bucketMask),
        List.take_left' (show (leBytes64 h.ctrl ++ leBytes64 h.bucketMask).length = 16 from rfl)]⟩

/-! ## 3. Pure Fuel-Evaluation Proofs over `hbContainsKeyPureFuelBlk*` -/

private abbrev allFF128 : BitVec 128 := 0xffffffffffffffffffffffffffffffff#128
private abbrev retOf (key : BitVec 64) (m : CliMap) : BitVec 64 := if (cliMapLookup key m).isSome then 1#64 else 0#64
private abbrev ctrlWord (entries : List BucketEntry) (k pos : Nat) : BitVec 128 :=
  (leWord64 (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) pos).zeroExtend 128
private abbrev NoMatchAt (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) (l : Nat) : Prop :=
  groupLaneByte entries pos l = h2Tag key → ∀ val : BitVec 64, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)
private abbrev TableMemOk (mem : List ReadRegion) (ctrl : BitVec 64) (k : Nat) (entries : List BucketEntry) : Prop :=
  (∀ pos < 2 ^ k, readMemRegions mem (ctrl + BitVec.ofNat 64 pos) .X64 =
    some (Carbon.Pure.readSlice (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) pos 8)) ∧
  (∀ idx k' v', idx < 2 ^ k → entries[idx]? = some (.full k' v') →
    readMemRegions mem (bucketSlotAddr ctrl idx) .X64 = some (leBytes64 k'))

private theorem contains_inner_loop_ok {mem : List ReadRegion}
    {ctrl key : BitVec 64} {v0 : BitVec 128} {k pos step contFuel : Nat} {entries : List BucketEntry} {m : CliMap}
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) (href : RefinesAssocMap entries m)
    (hread_slot : ∀ idx k' v', idx < 2 ^ k → entries[idx]? = some (.full k' v') →
      readMemRegions mem (bucketSlotAddr ctrl idx) .X64 = some (leBytes64 k'))
    (hcont : (∀ l < 8, NoMatchAt entries k pos key l) → ∀ f, contFuel ≤ f →
      hbContainsKeyPureFuelBlk5 mem f (ctrlWord entries k pos) allFF128 (BitVec.ofNat 64 (step * 8))
        (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (2 ^ k - 1)) ctrl v0 key = some (retOf key m)) :
    ∀ (n fuel : Nat) (curMask : BitVec 8), 2 * n + contFuel ≤ fuel → curMask.toNat < n → curMask ≠ 0#8 →
      (∀ l < 8, curMask.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, curMask.getLsbD l = false → NoMatchAt entries k pos key l) →
      hbContainsKeyPureFuelBlk3 mem fuel (VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64)
        (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (2 ^ k - 1)) ctrl key
        (ctrlWord entries k pos) allFF128 (BitVec.ofNat 64 (step * 8)) v0 = some (retOf key m)
  | 0, _, _, _, hn, _, _, _ => by omega
  | n + 1, 0, _, hfuel, _, _, _, _ => by omega
  | n + 1, fuel' + 1, curMask, hfuel, hn, hcur_ne, hsub, hdels => by
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      let mask64 := VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64
      let laneBv := BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3
      let lane := laneBv.toNat
      obtain ⟨hlane_lt, hlane_set, _, hclr⟩ := VDec.IR.rbit_clz_lsr3_msbMask_spec curMask hcur_ne
      change lane < 8 at hlane_lt; change curMask.getLsbD lane = true at hlane_set
      have hgl := hsub lane hlane_lt hlane_set
      have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := fun ⟨hb4, hlo, hhi⟩ =>
        h2Tag_ne_tagEmpty key (hgl.symm.trans (groupLaneByte_of_four_pad hb4 hlo hhi))
      let idx := (pos + lane) % (2 ^ k)
      have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hctrl_idx : (entries[idx]'(by omega)).ctrlByte = h2Tag key := by
        unfold groupLaneByte at hgl; dsimp only at hgl; simp only [hnot_pad, ↓reduceIte] at hgl
        rwa [show entries[(pos + lane) % entries.length]? = some (entries[idx]'(by omega)) by simp only [hlen]; exact List.getElem?_eq_getElem (by omega)] at hgl
      obtain ⟨k', v', hent_eq, _⟩ := isFull_of_ctrlByte_eq_h2Tag hctrl_idx
      have hget_kv : entries[idx]? = some (.full k' v') := by rw [List.getElem?_eq_getElem (by omega), hent_eq]
      have haddr_eq : (ctrl - (((BitVec.ofNat 64 pos + laneBv) &&& BitVec.ofNat 64 (2 ^ k - 1)) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
        rw [and_two_pow_sub_one_eq _ hk30, show (BitVec.ofNat 64 pos + laneBv).toNat = pos + lane by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (pos % 2 ^ 64 + laneBv.toNat) % 2 ^ 64 = _; omega]; exact inner_slot_addr_eq ctrl
      rw [hbContainsKeyPureFuelBlk3_succ]; dsimp only [bind]
      rw [show (ctrl - (((BitVec.ofNat 64 pos + BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3) &&&
        BitVec.ofNat 64 (2 ^ k - 1)) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx from haddr_eq, hread_slot idx k' v' hidx_lt hget_kv]
      simp only [Option.bind_some, word64OfBytesLE_leBytes64, conditionHolds_EQ_subPState]
      by_cases hk_eq : key = k'
      · subst hk_eq; have hlook : cliMapLookup key m = some v' := (assocLookup_eq_cliMapLookup key m).symm.trans ((href.2.2 key v').mpr ⟨idx, hget_kv⟩)
        cases fuel' with | zero => omega | succ _ => simp [retOf, hlook, hbContainsKeyPureFuelBlk8]
      · simp only [beq_false_of_ne hk_eq, Bool.false_eq_true, ↓reduceIte]
        cases fuel' with | zero => omega | succ fuel'' =>
          rw [hbContainsKeyPureFuelBlk4_succ, conditionHolds_NE_logicalPState]
          let nextMask := curMask &&& ~~~(1#8 <<< lane)
          obtain ⟨hnext_lt, hnext_bits⟩ := clearBit8_spec hlane_lt hlane_set
          change nextMask.toNat < curMask.toNat at hnext_lt
          change ((mask64 - 1#64) &&& mask64) = VDec.IR.expandByteMask nextMask &&& 0x8080808080808080#64 at hclr
          have hdels' : ∀ l < 8, nextMask.getLsbD l = false → NoMatchAt entries k pos key l := fun l hl hnb hgl_l val hbad => by
            rw [hnext_bits l hl] at hnb
            by_cases hll : l = lane
            · subst hll; change entries[idx]? = some (.full key val) at hbad; rw [hget_kv] at hbad; injection hbad with hf; injection hf with hke _; exact hk_eq hke.symm
            · rw [decide_eq_true hll, Bool.true_and] at hnb; exact hdels l hl hnb hgl_l val hbad
          change (if (((mask64 - 1#64) &&& mask64) != 0#64) = true then _ else _) = _; rw [hclr]
          by_cases hnext_zero : nextMask = 0#8
          · simp only [(VDec.IR.expandByteMask_and_msb_eq_zero_iff nextMask).mpr hnext_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact hcont (fun l hl => hdels' l hl (by rw [hnext_zero]; simp)) fuel'' (by omega)
          · have hne0 : VDec.IR.expandByteMask nextMask &&& 0x8080808080808080#64 ≠ 0#64 := fun hz =>
              hnext_zero ((VDec.IR.expandByteMask_and_msb_eq_zero_iff nextMask).mp hz)
            simp only [bne_iff_ne.mpr hne0, ↓reduceIte]
            exact contains_inner_loop_ok hk30 hlen hpos href hread_slot hcont n fuel'' nextMask (by omega) (by omega) hnext_zero
              (fun l hl hnb => hsub l hl (by rw [hnext_bits l hl, Bool.and_eq_true] at hnb; exact hnb.2)) hdels'

private theorem contains_probe_loop_ok {mem : List ReadRegion}
    {ctrl key : BitVec 64} {k growthLeft items : Nat} {entries : List BucketEntry} {m : CliMap}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m) (hmem : TableMemOk mem ctrl k entries) :
    ∀ (rem step fuel : Nat) (rawPos : BitVec 64), rem * 520 ≤ fuel → step + rem = 2 ^ k →
      rawPos &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (∀ s l : Nat, s < step → l < 8 → groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step → l < 8 → NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l) →
      hbContainsKeyPureFuelBlk2 mem fuel rawPos (BitVec.ofNat 64 (2 ^ k - 1)) ctrl
        (VDec.IR.evalDup8b ((fxState key >>> 57).truncate 32)) allFF128 key (BitVec.ofNat 64 (step * 8)) = some (retOf key m)
  | 0, step, _, _, _, hrem, _, hno_empty, _ => by
      exfalso; rcases hinv with ⟨rfl, _, _⟩ | ⟨k', _, _, hlen', hitems, hcap, _⟩
      · simp at hlen; have := Nat.two_pow_pos k; omega
      · have hk_eq : k' = k := Classical.byContradiction fun hne => by
          have := hlen'.symm.trans hlen
          rcases Nat.lt_or_gt_of_ne hne with h | h <;> have := Nat.pow_lt_pow_right (by omega : 1 < 2) h <;> omega
        subst hk_eq; obtain ⟨s, l, hs, hl, hem⟩ := exists_probe_empty_group (fxHash key) hk2 hlen hitems hcap
        exact hno_empty s l (by omega) hl hem
  | rem + 1, _, 0, _, hfuel, _, _, _, _ => by omega
  | rem + 1, step, fuel' + 1, rawPos, hfuel, hrem, hraw, hno_empty, hno_match_prev => by
      let pos := probeGroupPos (fxHash key) (2 ^ k) step
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_shape : entries.length = 4 ∨ 8 ≤ entries.length :=
        if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen) else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega)
      let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
      have hlane_ctrl : ∀ i < 8, VDec.IR.byteLane64 (leWord64 ctrlBs pos) i = groupLaneByte entries pos i := fun i hi => by
        change Pure.byteLane64 (leWord64 ctrlBs pos) i = _; dsimp only [ctrlBs]; rw [← hlen]; exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
      let matchMask := VDec.IR.packMask8 (fun i => groupLaneByte entries pos i == h2Tag key)
      let emptyMask := VDec.IR.packMask8 (fun i => groupLaneByte entries pos i == TAG_EMPTY)
      have hmatch_eq : (VDec.IR.evalCmeq8b (ctrlWord entries k pos) (VDec.IR.evalDup8b ((fxState key >>> 57).truncate 32))).truncate 64 &&&
          0x8080808080808080#64 = VDec.IR.expandByteMask matchMask &&& 0x8080808080808080#64 := by
        rw [VDec.IR.evalCmeq8b_dup8b_eq, fxState_h2Tag_trunc, Pure.truncate64_zeroExtend128]
        exact congrArg (fun x => VDec.IR.expandByteMask x &&& 0x8080808080808080#64) (VDec.IR.packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
      have hafter : (∀ l < 8, NoMatchAt entries k pos key l) → ∀ f, rem * 520 + 2 ≤ f →
          hbContainsKeyPureFuelBlk5 mem f (ctrlWord entries k pos) allFF128 (BitVec.ofNat 64 (step * 8)) (BitVec.ofNat 64 pos)
            (BitVec.ofNat 64 (2 ^ k - 1)) ctrl (VDec.IR.evalDup8b ((fxState key >>> 57).truncate 32)) key = some (retOf key m) := fun hgroup f hf => by
        cases f with | zero => omega | succ f' =>
          have hempty_eq : VDec.IR.evalCmeq8b (ctrlWord entries k pos) allFF128 = (VDec.IR.expandByteMask emptyMask).zeroExtend 128 := by
            rw [VDec.IR.evalCmeq8b_allFF_eq]; exact congrArg (fun x => (VDec.IR.expandByteMask x).zeroExtend 128) (VDec.IR.packMask8_congr fun i hi => by rw [hlane_ctrl i hi]; rfl)
          have hno_match_le : ∀ s l : Nat, s ≤ step → l < 8 → NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l :=
            fun s l hs hl => if hlt : s < step then hno_match_prev s l hlt hl else (show s = step by omega) ▸ hgroup l hl
          rw [hbContainsKeyPureFuelBlk5_succ, hempty_eq, VDec.IR.evalUmaxv8b_expandByteMask_zext64_bit0]
          by_cases hem_zero : emptyMask = 0#8
          · simp only [hem_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            cases f' with | zero => omega | succ f'' =>
              rw [hbContainsKeyPureFuelBlk6_succ, show BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) from
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
              exact contains_probe_loop_ok hk2 hk30 hlen hinv href hmem rem (step + 1) f''
                (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) (Nat.le_of_add_le_add_right hf) (by omega)
                (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
                (fun s l hs hl => by
                  by_cases hlt : s < step
                  · exact hno_empty s l hlt hl
                  · have hs_eq : s = step := by omega
                    subst hs_eq; intro hbad; have h0 := (VDec.IR.packMask8_eq_zero_iff _).mp hem_zero l hl; rw [hbad, beq_self_eq_true] at h0; cases h0)
                (fun s l hs => hno_match_le s l (by omega))
          · simp only [bne_iff_ne.mpr hem_zero, ↓reduceIte]
            obtain ⟨eLane, heLane_lt, heLane_eq⟩ := packMask8_ne_zero_exists _ hem_zero
            have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href heLane_lt (eq_of_beq heLane_eq) hno_empty hno_match_le
            cases f' with | zero => omega | succ _ => simp [retOf, hnone, hbContainsKeyPureFuelBlk7]
      rw [hbContainsKeyPureFuelBlk2_succ]; dsimp only [bind, Option.bind]; rw [hraw, hmem.1 pos hpos_lt]; dsimp only
      rw [word64OfBytesLE_readSlice_eq ctrlBs pos, conditionHolds_EQ_logicalPState, hmatch_eq]
      by_cases hm_zero : matchMask = 0#8
      · simp only [(VDec.IR.expandByteMask_and_msb_eq_zero_iff matchMask).mpr hm_zero, beq_self_eq_true, ↓reduceIte]
        exact hafter (fun l hl hgl => by exfalso; have h0 := (VDec.IR.packMask8_eq_zero_iff _).mp hm_zero l hl; rw [hgl, beq_self_eq_true] at h0; cases h0) fuel' (by omega)
      · have hne0 : VDec.IR.expandByteMask matchMask &&& 0x8080808080808080#64 ≠ 0#64 := fun hz =>
          hm_zero ((VDec.IR.expandByteMask_and_msb_eq_zero_iff matchMask).mp hz)
        simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
        exact contains_inner_loop_ok hk30 hlen hpos_lt href hmem.2 hafter 256 fuel' matchMask (by omega) matchMask.isLt hm_zero
          (fun l hl hbit => eq_of_beq (by rwa [VDec.IR.packMask8_getLsbD _ hl] at hbit))
          (fun l hl hbit hgl => by exfalso; rw [VDec.IR.packMask8_getLsbD _ hl, hgl, beq_self_eq_true] at hbit; cases hbit)

private theorem hb_contains_key_pure_nonempty (mem : List ReadRegion) (mapPtr key : BitVec 64)
    (h : RawMapHdr) (k : Nat) (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat) (href : RefinesAssocMap entries m)
    (hitems_ne : h.items ≠ 0#64) (hbmask : h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1))
    (hhdr : readMemRegions mem (mapPtr + 0x18#64) .X64 = some (leBytes64 h.items) ∧
            readMemRegions16 mem mapPtr = some (leBytes64 h.ctrl ++ leBytes64 h.bucketMask))
    (hmem : TableMemOk mem h.ctrl k entries) :
    hbContainsKeyPureFuel mem (2 ^ k * 520 + 3) mapPtr key = some (retOf key m) := by
  unfold hbContainsKeyPureFuel; rw [hbContainsKeyPureFuelBlk0_succ]; dsimp only [bind]; rw [hhdr.1]
  simp only [Option.bind_some, word64OfBytesLE_leBytes64, beq_false_of_ne hitems_ne, Bool.false_eq_true, ↓reduceIte]
  rw [hbContainsKeyPureFuelBlk1_succ]; dsimp only [bind]; rw [hhdr.2]; simp only [Option.bind_some]
  rw [List.take_left' (show (leBytes64 h.ctrl).length = 8 from rfl), List.drop_left' (show (leBytes64 h.ctrl).length = 8 from rfl),
      word64OfBytesLE_leBytes64, word64OfBytesLE_leBytes64, hbmask]
  change hbContainsKeyPureFuelBlk2 mem (2 ^ k * 520 + 1) ((key * _) ^^^ ((key * _) >>> 32)) _ _
    (VDec.IR.evalDup8b (((key * _) >>> 57).truncate 32)) _ _ (0#64 ||| 0#64) = _
  rw [show ((((((0xa95#64 &&& 0xffffffff0000ffff#64) ||| 0x27220000#64) &&& 0xffff0000ffffffff#64) |||
      0xc1b700000000#64) &&& 0xffffffffffff#64) ||| 0x517c000000000000#64) = 0x517cc1b727220a95#64 from rfl]
  exact contains_probe_loop_ok hk2 hk30 hlen hinv href hmem (2 ^ k) 0 (2 ^ k * 520 + 1) (fxHash key) (by omega) (by omega)
    (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp) (fun _ _ hs => by omega) (fun _ _ hs => by omega)

/-! ## 4. Machine-Level Contracts (`hb_contains_key_atom_ok` & `hb_contains_key_ok`) -/

private theorem reaches_pure_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx F Rpost : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl)
    {rb : MachineRegs} {cap : Nat} (hsp : rb.sp.toNat % 16 = 0) (hle : 0 ≤ cap)
    {mapPtr key ret : BitVec 64} (hx : rb.x0 = mapPtr ∧ rb.x1 = key) (regs : List SepRegion) (fuel : Nat)
    (heval : hbContainsKeyPureFuel (sepRegionsToMem regs) fuel mapPtr key = some ret) (hpost : regionsOwn regs ∗ F ⊢ Rpost) :
    Reaches onExit (pl.atomAddr hbContainsKeyAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ regionsOwn regs ∗ F)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = ret⌝ ∗ Rpost) :=
  Reaches.conseq (by dsimp only [pureAbiSpec]; exact Entails.trans (pure_sepConj_intro_left hx Entails.rfl) (by sep_perm))
    (fun _ => by
      dsimp only [pureAbiSpec]; rw [sepConj_assoc, sepExists_sepConj_left]
      exact sepConj_mono_right _ (sepExists_mono fun _ => Entails.trans (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpost))))))
    (Reaches.frame F ((liftFnAtom_pure_sound (onExit := onExit) hbContainsKeyAtom hbContainsKeyMachCFG hbContainsKeyHints hbContainsKeyIR
      2 (fun rb' => rb'.x0 = mapPtr ∧ rb'.x1 = key) (fun _ => regs) (fun _ => ret) (fun _ => fuel)
      hcode hbContainsKey_decompiled hbContainsKey_all64 rfl rfl rfl {}
      (fun rb' ⟨hx0, hx1⟩ => by change evalPureFuel _ _ _ _ _ [.i64 rb'.x0, .i64 rb'.x1] = _; rw [hx0, hx1]; exact hbContainsKeyPureFuel_eq_some _ _ _ _ _ heval)) rb cap hsp hle))

/-- Atom-level contract for `hbContainsKeyAtom` (`hashbrown_contains_key`). -/
theorem hb_contains_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbContainsKeyAtom.id) ctx
      (hbContainsKeySpec block mapPtr key entries m) := by
  intro rb cap hsp hle; dsimp only [hbContainsKeySpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = mapPtr ∧ rb.x1 = key⌝ ∗ (U64MapOwn block mapPtr entries m ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (by sep_perm) (Reaches.pure_left fun hx => ?_)
  conv => arg 3; arg 1; unfold U64MapOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun h => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hmap => ?_
  have ⟨_, _, hmap_bnd, hinv, href⟩ := hmap
  have hhdr_len32 : (rawMapHdrBytes h).length = 32 := by simp [rawMapHdrBytes]
  have hpack_u64 : rawMapHdrOwn mapPtr .full h ∗ TableBackingOwn block h entries ⊢ U64MapOwn block mapPtr entries m := by
    dsimp only [U64MapOwn]; refine Entails.trans ?_ (sepExists_intro _ h); exact pure_sepConj_intro_left hmap Entails.rfl
  by_cases hitems0 : h.items = 0#64
  · have hlook : cliMapLookup key m = none := cliMapLookup_empty_of_items_zero key ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href
    have heval : hbContainsKeyPureFuel (sepRegionsToMem [(mapPtr, .full, rawMapHdrBytes h)]) 2 mapPtr key = some 0#64 := by
      change hbContainsKeyPureFuel [(mapPtr, rawMapHdrBytes h)] 2 mapPtr key = some 0#64
      unfold hbContainsKeyPureFuel; rw [hbContainsKeyPureFuelBlk0_succ]; dsimp only [bind]
      rw [(readMemRegions_hdr mapPtr h []).1, hitems0]; simp [hbContainsKeyPureFuelBlk7]
    rw [hlook]
    exact Reaches.mono_pre (by rw [rawMapHdrOwn_eq_ptsTo]; dsimp only [regionsOwn]; sep_perm)
      (reaches_pure_call hcode hsp hle hx [(mapPtr, .full, rawMapHdrBytes h)] 2 heval
        (by dsimp only [regionsOwn]; rw [← rawMapHdrOwn_eq_ptsTo]; exact Entails.trans (by sep_perm) hpack_u64))
  · obtain ⟨k, hk2, hk30, hlen⟩ := allocated_of_items_ne_zero_ck hinv (fun hz => hitems0 (BitVec.eq_of_toNat_eq hz))
    have hne : entries.isEmpty = false := by cases entries with | nil => simp at hlen; have := Nat.two_pow_pos k; omega | cons _ _ => rfl
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
    have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 := by
      dsimp only [ctrlBs]; rw [← hlen]; exact mirrorCtrlBytes_length (List.length_map _)
        (if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen) else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega))
    let allocBase := h.ctrl - BitVec.ofNat 64 (16 * entries.length)
    let regs := (mapPtr, .full, rawMapHdrBytes h) :: (h.ctrl, .full, ctrlBs) :: fullSlotRegions h.ctrl entries entries.length
    unfold TableBackingOwn; simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
    rw [sepConj_assoc, ← sepConj_assoc (rawMapHdrOwn _ _ _), sepConj_comm (rawMapHdrOwn _ _ _), sepConj_assoc, sepConj_assoc]
    refine Reaches.pure_left fun hbp => ?_
    have hctrl_eq : h.ctrl.toNat = allocBase.toNat + 16 * entries.length := by dsimp only [allocBase]; rw [hlen]; exact hbp.2.2.2.2.2.1
    have hctrl_bnd : h.ctrl.toNat + ctrlBs.length ≤ 2 ^ 64 := by
      have := hbp.2.2.2.2.2.1; have := hbp.2.2.2.2.2.2.2; unfold tableAllocBytes at *; rw [hctrlBs_len]; omega
    rw [rawMapHdrOwn_eq_ptsTo, TableBucketsOwn, tableBucketsPrefixOwn_split]
    refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left _
      (ptsTo_full_disjoint (a1 := mapPtr) (a2 := h.ctrl) (bs1 := rawMapHdrBytes h) (dq2 := .full) (by omega) hctrl_bnd))) ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hd_ctrl => ?_
    refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left _
      (fullSlots_disjoint_read mapPtr h.ctrl allocBase (rawMapHdrBytes h) entries (by omega) (by omega) hctrl_eq entries.length (Nat.le_refl _)))) ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hslots => ?_
    have hmem : TableMemOk (sepRegionsToMem regs) h.ctrl k entries := ⟨fun pos hpos => by
        have ha : (h.ctrl + BitVec.ofNat 64 pos).toNat = h.ctrl.toNat + pos := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [regs, sepRegionsToMem, List.map_cons]; rw [readMemRegions_cons_skip (by omega) (by omega)]
        have hsub : (h.ctrl + BitVec.ofNat 64 pos - h.ctrl).toNat = pos := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
        simp [readMemRegions, MemWidth.bytes, hsub, hctrlBs_len, show pos + 8 ≤ 2 ^ k + 8 by omega, ctrlBs],
      fun idx k' v' hidx hget => by
        have ⟨hd, hr⟩ := hslots idx k' v' (by omega) hget; have ha := bucketSlotAddr_toNat hctrl_eq (by omega : idx < entries.length)
        simp only [regs, sepRegionsToMem, List.map_cons]
        rw [readMemRegions_cons_skip (by omega) (by omega), readMemRegions_cons_skip hctrl_bnd (by omega)]; exact hr⟩
    refine Reaches.mono_pre (by dsimp only [regs, regionsOwn, ctrlBs]; rw [hlen]; sep_perm)
      (reaches_pure_call hcode hsp hle hx regs (2 ^ k * 520 + 3)
        (hb_contains_key_pure_nonempty (sepRegionsToMem regs) mapPtr key h k entries m hk2 hk30 hlen hinv href hitems0 hbp.1 (readMemRegions_hdr mapPtr h _) hmem)
        (by
          refine Entails.trans ?_ hpack_u64
          unfold TableBackingOwn; simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
          rw [rawMapHdrOwn_eq_ptsTo, TableBucketsOwn, tableBucketsPrefixOwn_split]
          dsimp only [regs, regionsOwn, ctrlBs]; rw [hlen]
          exact Entails.trans (pure_sepConj_intro_left hbp Entails.rfl) (by sep_perm)))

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

end CaseStudies.Hashbrown

end
