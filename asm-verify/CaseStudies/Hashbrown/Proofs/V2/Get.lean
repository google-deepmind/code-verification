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
import ProofLib.Arm64.V5

/-!
# Machine Verification of `hashbrown_get` (`CaseStudies.Hashbrown.Proofs.V2.Get`)

Verifies `hashbrown_get(&map, k)` against `hbGetSpec` via **ProofLib V5** (`ProofLib.Arm64.V5`
over `GetDecomp.hbGet_l2` and `GetDecomp.hbGet_lowerSoundWith`):
- Fast exit (`items == 0`): returns `x0 = 0` immediately (`m = []`, so `cliMapLookup k m = none`).
- Triangular 8-byte NEON probe loop (`dup v0.8b`, `cmeq v3.8b`, `0x8080808080808080` bitmask inner
  loop over `rbit + clz` reading key `[x13, #-0x10]` and value `[x13, #-0x8]` on match, and
  `cmeq + umaxv` `TAG_EMPTY` termination check), proved directly on `hbGet_l2` via structural
  recursion and lifted to `AbiCallOk` via `abiCallOk_of_midFn_ext`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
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

/-! ## 2. BitVector & V5 NEON Bridge Lemmas -/

private theorem bvClz_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x := by
  have hgo : ∀ k, bvClz.go x k = clz64.loop x k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold bvClz.go clz64.loop
      split
      · rfl
      · exact ih
  exact hgo 64

private theorem id_run_forIn_range_eq_foldl {α : Type} (n : Nat) (init : α) (f : α → Nat → α) :
    Id.run (forIn [0:n] init (fun i acc => Pure.pure (ForInStep.yield (f acc i)))) =
      (List.range n).foldl f init := by
  have h1 : ∀ (xs : List Nat) (acc : α),
      Id.run (forIn xs acc (fun i a => Pure.pure (ForInStep.yield (f a i)))) = xs.foldl f acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      rw [List.forIn_cons]
      exact ih (f acc x)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [h1, ← List.range_eq_range']

private theorem getLsbD_setBit64_or (x acc : BitVec 64) {k i : Nat} (hk : k < 64) (hi : i < 64) :
    (if x.getLsbD k = true then acc ||| (BitVec.ofNat 64 1 <<< (63 - k)) else acc).getLsbD i =
      (acc.getLsbD i || (decide (63 - i = k) && x.getLsbD k)) := by
  have h1 : ∀ d < 64, (BitVec.ofNat 64 1).getLsbD d = decide (d = 0) := fun d hd => by
    cases d with | zero => rfl | succ _ => simp [hd]
  by_cases hbit : x.getLsbD k = true
  · simp only [hbit, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and, Bool.and_true]
    by_cases heq : i = 63 - k
    · subst heq
      have hsub : 63 - (63 - k) = k := by omega
      have hlt0 : ¬(63 - k < 63 - k) := by omega
      have hsub0 : 63 - k - (63 - k) = 0 := by omega
      simp [hsub, hlt0, hsub0]
    · have hne : 63 - i ≠ k := by omega
      by_cases hlt : i < 63 - k
      · simp [hlt, hne]
      · rw [h1 (i - (63 - k)) (by omega)]
        simp [hlt, hne, show i - (63 - k) ≠ 0 by omega]
  · have hbitF : x.getLsbD k = false := Bool.eq_false_iff.mpr hbit
    simp [hbitF]

private theorem bvRbit_go_getLsbD (x : BitVec 64) :
    ∀ k (_hk : k ≤ 64) (acc : BitVec 64) i, i < 64 →
      (bvRbit.go x k acc).getLsbD i =
        (acc.getLsbD i || (decide (63 - i < k) && x.getLsbD (63 - i)))
  | 0, _, acc, i, _ => by simp [bvRbit.go]
  | k + 1, hk, acc, i, hi => by
    unfold bvRbit.go
    rw [bvRbit_go_getLsbD x k (by omega) _ i hi,
        show 64 - 1 - k = 63 - k from rfl, getLsbD_setBit64_or x acc (by omega) hi]
    by_cases heq : 63 - i = k
    · subst heq; simp [show 63 - i < 63 - i + 1 by omega]
    · have hlt : decide (63 - i < k + 1) = decide (63 - i < k) := by
        by_cases h : 63 - i < k <;> simp [h, show 63 - i < k + 1 ↔ 63 - i < k by omega]
      simp [heq, hlt]

private theorem rbit64_eq_bvRbit (x : BitVec 64) : bvRbit x = rbit64 x := by
  have hget : ∀ i < 64, (bvRbit x).getLsbD i = x.getLsbD (63 - i) := fun i hi => by
    unfold bvRbit
    rw [bvRbit_go_getLsbD x 64 (by omega) (BitVec.ofNat 64 0) i hi]
    simp [show 63 - i < 64 by omega]
  have hfold : ∀ (n : Nat) (_hn : n ≤ 64) (acc : BitVec 64) (i : Nat), i < 64 →
      ((List.range n).foldl (fun a j =>
        if x.getLsbD j then a ||| (BitVec.ofNat 64 1 <<< (63 - j)) else a) acc).getLsbD i =
        (acc.getLsbD i || (decide (63 - i < n) && x.getLsbD (63 - i))) := by
    intro n; induction n with
    | zero => intro _ acc i _; simp
    | succ k ih =>
      intro hk acc i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          getLsbD_setBit64_or x _ (by omega) hi, ih (by omega) acc i hi]
      by_cases heq : 63 - i = k
      · subst heq; simp [show 63 - i < 63 - i + 1 by omega]
      · have hlt : decide (63 - i < k + 1) = decide (63 - i < k) := by
          by_cases h : 63 - i < k <;> simp [h, show 63 - i < k + 1 ↔ 63 - i < k by omega]
        simp [heq, hlt]
  have hrbit_eq : rbit64 x = (List.range 64).foldl (fun a j =>
      if x.getLsbD j then a ||| (BitVec.ofNat 64 1 <<< (63 - j)) else a) 0#64 := by
    rw [← id_run_forIn_range_eq_foldl]
    unfold rbit64
    simp only [Id.run, Pure.pure, bind, Bind.bind]
    congr 1; funext j acc
    cases x.getLsbD j <;> rfl
  exact BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [hget i hi, hrbit_eq, hfold 64 (by omega) 0#64 i hi]
    simp [show 63 - i < 64 by omega]

private theorem umaxv8b_foldl_eq_pure (vn : BitVec 128) :
    (List.range 8).foldl (fun cur i =>
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then lane else cur) 0#128 = pureUmaxv8b vn := by
  rw [← id_run_forIn_range_eq_foldl]
  unfold pureUmaxv8b
  simp only [Id.run, Pure.pure, bind, Bind.bind]
  congr 1; funext i cur
  split <;> rfl

private theorem zext128_and_ff_eq (x : BitVec 64) :
    x.zeroExtend 128 &&& 0xff#128 = (x.truncate 8).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth]
  by_cases hi8 : i < 8
  · have hff : (0xff#128 : BitVec 128).getLsbD i = true := by
      have : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi, hi8]
    simp [hi, hi8, hff]
  · have hff : (0xff#128 : BitVec 128).getLsbD i = false := by
      have : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi8]
    simp [hi8, hff]

private theorem cmeq8b_dupGpr8b_eq (w : BitVec 64) (xn : BitVec 64) :
    zipSimdLanes false 8 (w.zeroExtend 128)
      (mapSimdLanes false 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128))
      (fun a b => if a == b then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == xn.truncate 8))).zeroExtend 128 := by
  simp only [zext128_and_ff_eq]
  exact cmeq_dup8b_eq_expandByteMask w (xn.truncate 8)

private theorem cmeq8b_allOnes_eq (w : BitVec 64) :
    zipSimdLanes false 8 (w.zeroExtend 128) 0xffffffffffffffffffffffffffffffff#128
      (fun a b => if a == b then 0xff#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == TAG_EMPTY))).zeroExtend 128 :=
  cmeq_allOnes8b_eq_expandByteMask w 0xffffffffffffffffffffffffffffffff#128 rfl

private theorem take_drop_eq_leBytes64 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    (bs.drop off).take 8 = leBytes64 (leWord64 bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm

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
  have h1 := inner_slot_addr_eq ctrl hidx
  have h8 : (0xfffffffffffffff0#64 : BitVec 64) + 8#64 = 0xfffffffffffffff8#64 := rfl
  rw [← h1, BitVec.add_assoc, h8]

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

/-! ## 3. Ownership Opening & Bucket Slot Focusing -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
        TableBackingOwn block h entries := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm have exists h, [pure hp, [hc, hb, hg, hi], hBack] from hyp H
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem u64MapOwn_close (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) (h : RawMapHdr)
    (hp : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
     ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
     ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
     TableBackingOwn block h entries) ⊢
      U64MapOwn block mapPtr entries m := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem tableBackingOwn_allocated (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1)⌝ ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗
      (TableBucketsOwn h.ctrl entries -∗
       ptsTo h.ctrl .full (ctrlBytesOf k entries) -∗
       TableBackingOwn block h entries) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter
  ipm have pure hbp from hyp H
  ipm goal split left []
  · ipm goal pure; exact hbp.1
  · ipm frame
    ipm intro hBkt, hCtrl
    ipm goal split left []
    · ipm goal pure; exact hbp
    · ipm frame

private theorem tableBucketsPrefixOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v')) :
    ∀ n, idx < n →
      TableBucketsPrefixOwn ctrl entries n ⊢
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
        ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
        (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
         ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
         TableBucketsPrefixOwn ctrl entries n)
  | 0, h => by omega
  | n + 1, h => by
    unfold TableBucketsPrefixOwn
    by_cases heq : n = idx
    · subst heq
      simp only [hget, Option.getD_some, BucketSlotOwn]
      have hsplit : ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k' ++ leBytes64 v') =
          (ptsTo (bucketSlotAddr ctrl n) .full (leBytes64 k') ∗
           ptsTo (bucketSlotAddr ctrl n + 8#64) .full (leBytes64 v')) := by
        rw [ptsTo_append (by simp [leBytes64])]
        rfl
      rw [hsplit]
      ipm enter
      ipm frame
      ipm intro hK, hV
      ipm frame
    · ipm enter
      ipm have [hK, hV, hBack] by tableBucketsPrefixOwn_focus_kv ctrl entries hget n (by omega)
      ipm frame
      ipm intro hK, hV
      ipm have hPre from hyp hBack with [hyp hK, hyp hV]
      ipm frame

private theorem tableBucketsOwn_focus_kv (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64} (hget : entries[idx]? = some (.full k' v'))
    (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') -∗
       TableBucketsOwn ctrl entries) :=
  tableBucketsPrefixOwn_focus_kv ctrl entries hget entries.length hidx

/-! ## 4. ProofLib V5 Inner & Outer NEON Probe Loops (Structural Recursion) -/

private abbrev hbGetH2v (key : BitVec 64) : BitVec 128 :=
  mapSimdLanes false 8 0#128 fun _ =>
    BitVec.zeroExtend 128 ((fxState key) >>> 57) &&& 255#128

private abbrev hbWpBlk (prog : MidProg) (ext : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg
    GetDecomp.hbGet_l2 ab post tailPost onExit blk args

private theorem hb_get_inner_loop {prog : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl key step8 : BitVec 64) (w128 h2v : BitVec 128)
    (k pos : Nat) (entries : List BucketEntry) (m : CliMap)
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (href : RefinesAssocMap entries m)
    (hret1 : ∀ v' : BitVec 64, cliMapLookup key m = some v' →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢ post [.int .w64 1#64, .int .w64 v'])
    (hblock5 : noKeyInGroup entries k pos key →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        hbWpBlk prog ext cfg onExit ab post tailPost 5
          [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
           .int .w64 step8, .int .w64 (BitVec.ofNat 64 pos), .v128 h2v,
           .v128 0xffffffffffffffffffffffffffffffff#128, .v128 w128]) :
    ∀ (cnt : Nat) (m8 : BitVec 8),
      m8.toNat ≤ cnt → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8.getLsbD l = false →
        ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)) →
      (TableBucketsOwn ctrl entries ∗ Frame) ⊢
        hbWpBlk prog ext cfg onExit ab post tailPost 3
          [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
           .int .w64 step8, .int .w64 (BitVec.ofNat 64 pos), .v128 h2v,
           .v128 0xffffffffffffffffffffffffffffffff#128, .v128 w128,
           .int .w64 (expandHighBitMask m8)]
  | 0, m8, hcnt, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, hcnt, hm8_ne, hsub, hchecked => by
    have hlow := lowestSetBit8_spec hm8_ne
    let lane := lowestSetBit8 m8
    have hlane_lt : lane < 8 := hlow.1
    have hlane_set : m8.getLsbD lane = true := hlow.2.1
    obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hidx_bv :
        (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 idx := by
      rw [and_two_pow_sub_one_eq _ hk30,
          show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    have hkey_addr :
        (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx :=
      inner_slot_addr_eq ctrl (by omega : idx < 2 ^ 30)
    have hval_addr :
        (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
          bucketSlotAddr ctrl idx + 8#64 :=
      inner_val_addr_eq ctrl (by omega : idx < 2 ^ 30)
    ipm enter
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    rw [rbit64_eq_bvRbit, bvClz_eq_clz64, clz64_rbit64_expandHighBitMask_shr3, hidx_bv, hkey_addr]
    ipm have [hK, hV, hBktBack] by tableBucketsOwn_focus_kv ctrl entries hget (by omega)
    v5_ipm_do prog_steps_block
    by_cases heq : key = k'
    · subst heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_self_eq_true key))]
      v5_ipm_do prog_steps_block
      ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
      have hlook : cliMapLookup key m = some v' := by
        rw [← assocLookup_eq_cliMapLookup]
        exact (href.2.2 key v').mpr ⟨idx, hget⟩
      ipm goal apply by hret1 v' hlook
      ipm frame
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [beq_eq_false_iff_ne.mpr heq]; decide))]
      ipm have hBkt from hyp hBktBack with [hyp hK, hyp hV]
      v5_ipm_do prog_steps_block
      rw [clearLowest_expandHighBitMask]
      let m8' := (m8 - 1#8) &&& m8
      have hclr := clearLowest8_spec hm8_ne
      have hchecked' : ∀ l < 8, groupLaneByte entries pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val) := fun l hl hgl' hclr' val hfull => by
        rw [hclr.2 l hl] at hclr'
        by_cases hll : l = lane
        · subst hll; rw [hget] at hfull; cases hfull; exact heq rfl
        · have hne : l ≠ lowestSetBit8 m8 := hll
          rw [decide_eq_true hne, Bool.true_and] at hclr'
          exact hchecked l hl hgl' hclr' val hfull
      by_cases hm8'_zero : m8' = 0#8
      · have hzero : expandHighBitMask m8' = 0#64 := (expandHighBitMask_eq_zero_iff m8').mpr hm8'_zero
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hzero]; decide))]
        ipm goal apply by hblock5 fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp)
        ipm frame
      · have hnz : expandHighBitMask m8' ≠ 0#64 := fun h0 =>
          hm8'_zero ((expandHighBitMask_eq_zero_iff m8').mp h0)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (bne_iff_ne.mpr hnz))]
        have hlt' : m8'.toNat < m8.toNat := hclr.1
        ipm goal apply by hb_get_inner_loop ctrl key step8 w128 h2v k pos entries m hk30 hlen hpos href
          hret1 hblock5 cnt m8' (by omega) hm8'_zero
          (fun l hl hset => by
            rw [hclr.2 l hl, Bool.and_eq_true] at hset
            exact hsub l hl hset.2)
          hchecked'
        ipm frame

private theorem hb_get_outer_loop {prog : MidProg} {ext : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (ctrl key : BitVec 64) (k growthLeft items : Nat)
    (entries : List BucketEntry) (m : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hb_cases : entries.length = 4 ∨ 8 ≤ entries.length)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m)
    (hret0 : cliMapLookup key m = none →
      (TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        post [.int .w64 0#64, .int .w64 key])
    (hret1 : ∀ v' : BitVec 64, cliMapLookup key m = some v' →
      (TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        post [.int .w64 1#64, .int .w64 v']) :
    ∀ (rem step : Nat) (posRaw : BitVec 64),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame) ⊢
        hbWpBlk prog ext cfg onExit ab post tailPost 2
          [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
           .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 posRaw,
           .v128 (hbGetH2v key), .v128 0xffffffffffffffffffffffffffffffff#128]
  | 0, step, _, hrem, hno_empty, _, _ => by
    exfalso
    rcases hinv with ⟨hnil, _, _⟩ | ⟨k', _, _, hlen', hitems, hcap, _, _⟩
    · rw [hnil] at hlen; have := Nat.two_pow_pos k; simp at hlen; omega
    · have hk_eq : k' = k := Nat.le_antisymm
        (Nat.le_of_not_lt fun h => Nat.ne_of_gt (Nat.pow_lt_pow_right (by omega) h) (hlen'.symm.trans hlen))
        (Nat.le_of_not_lt fun h => Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) h) (hlen'.symm.trans hlen))
      subst hk_eq
      obtain ⟨s, l, hs, hl, hempty⟩ := exists_probe_empty_group (fxHash key) hk2 hlen hitems hcap
      exact hno_empty s l (by omega) hl hempty
  | rem + 1, step, posRaw, hrem, hno_empty, hno_match, hpos_mask => by
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries) pos
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hclen : (ctrlBytesOf k entries).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (by rw [← hlen]; exact hb_cases)
    have hlane_eq : ∀ l < 8, byteLane64 w l = groupLaneByte entries pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes hb_cases (by rw [hlen]; exact hpos_lt) hl
      rwa [hlen] at h
    let matchMask8 := packMask8 (fun i => byteLane64 w i == h2Tag key)
    let emptyMask8 := packMask8 (fun i => byteLane64 w i == TAG_EMPTY)
    have hblock5 : noKeyInGroup entries k pos key →
        (TableBucketsOwn ctrl entries ∗ (ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame)) ⊢
          hbWpBlk prog ext cfg onExit ab post tailPost 5
            [.int .w64 key, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl,
             .int .w64 (BitVec.ofNat 64 (step * 8)), .int .w64 (BitVec.ofNat 64 pos),
             .v128 (hbGetH2v key), .v128 0xffffffffffffffffffffffffffffffff#128,
             .v128 (w.zeroExtend 128)] := fun hno_match_cur => by
      ipm enter
      v5_ipm_do prog_steps_block
      rw [cmeq8b_allOnes_eq, umaxv8b_foldl_eq_pure]
      by_cases hempty_zero : emptyMask8 = 0#8
      · have hbit0 :
            ((((pureUmaxv8b ((expandByteMask emptyMask8).zeroExtend 128)).truncate 32).zeroExtend 64) &&& 1#64) = 0#64 := by
          rw [pureUmaxv8b_expandByteMask, hempty_zero]; decide
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbit0]; decide))]
        v5_ipm_do prog_steps_block
        have hno_empty_cur : ∀ l < 8, groupLaneByte entries pos l ≠ TAG_EMPTY := fun l hl heq => by
          have hf0 := (packMask8_eq_zero_iff _).mp hempty_zero l hl
          rw [hlane_eq l hl, heq] at hf0
          exact absurd hf0 (by decide)
        have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
          BitVec.eq_of_toNat_eq (by
            have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hk30
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]
            omega)
        rw [hstep8]
        ipm goal apply by hb_get_outer_loop ctrl key k growthLeft items entries m hk2 hk30 hlen hb_cases
          hinv href hret0 hret1 rem (step + 1)
          (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) (by omega)
          (fun s l hs hl =>
            if hlt : s < step then hno_empty s l hlt hl
            else by
              have hse : s = step := by omega
              subst hse
              exact hno_empty_cur l hl)
          (fun s hs =>
            if hlt : s < step then hno_match s hlt
            else by
              have hse : s = step := by omega
              subst hse
              exact hno_match_cur)
          (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
        ipm frame
      · have hbit0 :
            ((((pureUmaxv8b ((expandByteMask emptyMask8).zeroExtend 128)).truncate 32).zeroExtend 64) &&& 1#64) = 1#64 := by
          rw [pureUmaxv8b_expandByteMask, beq_eq_false_iff_ne.mpr hempty_zero]; decide
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hbit0]; decide))]
        v5_ipm_do prog_steps_block
        have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries pos l = TAG_EMPTY :=
          Classical.byContradiction fun hnone_l => hempty_zero <|
            (packMask8_eq_zero_iff _).mpr fun l hl => by
              rw [hlane_eq l hl]
              exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
        have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
          (fun s l hs hl hgl val =>
            if hlt : s < step then hno_match s hlt l hl hgl val
            else by
              have hse : s = step := by omega
              subst hse
              exact hno_match_cur l hl hgl val)
        ipm goal apply by hret0 hnone
        ipm frame
    ipm enter
    ipm ctx rename H1 to hCtrl
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    rw [hpos_mask]
    ipm have [hSlice, hCtrlBack] consuming hCtrl by ptsTo_slice_ro pos 8 (by rw [hclen]; omega)
    rw [take_drop_eq_leBytes64 (by rw [hclen]; omega)]
    v5_ipm_do prog_steps_block
    ipm have hCtrl from hyp hCtrlBack with [hyp hSlice]
    have htag : ((fxState key) >>> 57).truncate 8 = h2Tag key := by
      rw [← fxHash_ushiftRight_57_eq]; exact fxHash_ushiftRight_57_truncate8 key
    rw [show hbGetH2v key = mapSimdLanes false 8 0#128 (fun _ =>
          BitVec.zeroExtend 128 ((fxState key) >>> 57) &&& 255#128) from rfl,
        cmeq8b_dupGpr8b_eq, htag, Pure.truncate64_zeroExtend128,
        show (9259542123273814144#64 : BitVec 64) = BITMASK_MASK from rfl,
        expandByteMask_and_bitmask]
    by_cases hmatch_zero : matchMask8 = 0#8
    · have hzero : expandHighBitMask matchMask8 = 0#64 :=
        (expandHighBitMask_eq_zero_iff matchMask8).mpr hmatch_zero
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hzero]; rfl))]
      ipm goal apply by hblock5 fun l hl hgl => by
        exfalso
        have hf0 := (packMask8_eq_zero_iff _).mp hmatch_zero l hl
        rw [hlane_eq l hl, hgl] at hf0
        simp at hf0
      ipm frame
    · have hnz : expandHighBitMask matchMask8 ≠ 0#64 := fun h0 =>
        hmatch_zero ((expandHighBitMask_eq_zero_iff matchMask8).mp h0)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [beq_eq_false_iff_ne.mpr hnz]; decide))]
      ipm goal apply by hb_get_inner_loop
        (Frame := ptsTo ctrl .full (ctrlBytesOf k entries) ∗ Frame)
        ctrl key (BitVec.ofNat 64 (step * 8)) (w.zeroExtend 128) (hbGetH2v key)
        k pos entries m hk30 hlen hpos_lt href hret1 hblock5
        255 matchMask8 (by have := matchMask8.isLt; omega) hmatch_zero
        (fun l hl hset => by
          rw [packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset
          exact hset)
        (fun l hl hgl hclr => by
          exfalso
          rw [packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr
          simp at hclr)
      ipm frame

/-! ## 5. Entry Proof & `AtomSep.AbiCallOk` Export -/

/-- Atom-level contract for `hbGetAtom` (`hashbrown_get`). -/
theorem hb_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbGetAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbGetAtom.id) ctx
      (hbGetSpec block mapPtr key entries m) := by
  refine abiCallOk_of_midFn_ext 0 0 2 2 GetDecomp.hbGet_l2
    ([] : List (Arm64ExtCallee onExit ctx GetDecomp.hbGet_ccTable .sysv))
    0
    (fun xs => match xs with
      | [a0, a1] => ⌜a0 = mapPtr ∧ a1 = key⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
        ⌜match cliMapLookup key m with
         | some v => r0 = 1#64 ∧ r1 = v
         | none => r0 = 0#64⌝ ∗
        U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun rb => by dsimp only [hbGetSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun _ rb' => by dsimp only [hbGetSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ _ => by
      have hVen : ctx ⊢ AtomVeneersLoaded hashbrown_getAtom pl := by
        ipm enter
        ipm goal apply by atomVeneersLoaded_of_relocs (by simp [hashbrown_getAtom])
        ipm frame
      exact GetDecomp.hbGet_lowerSoundWith onExit pl ctx envCtx hcode hVen)
    (fun xs hLen => by
      match xs with
      | [a0, a1] =>
        prog_inline
        intro ab _
        dsimp only
        ipm enter
        ipm have pure hx from hyp H1
        rcases hx with ⟨ha0, ha1⟩
        subst a0 a1
        ipm have exists h, [pure hp, hc, hb, hg, hi, hBack] by u64MapOwn_open block mapPtr entries m
        have hinv : SwissTableInv entries h.growthLeft.toNat h.items.toNat := hp.2.2.2.1
        have href : RefinesAssocMap entries m := hp.2.2.2.2
        v5_ipm_do prog_steps_block
        by_cases hitems0 : h.items = 0#64
        · simp only [hitems0, beq_self_eq_true, ↓reduceIte]
          have hnone := cliMapLookup_empty_of_items_zero key
            ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href
          v5_ipm_do prog_steps_block
          dsimp only [matchGprList]
          rw [hnone]
          ipm goal split left []
          · ipm goal pure; rfl
          · ipm goal apply by u64MapOwn_close block mapPtr entries m h hp
            rw [hitems0]
            ipm frame
        · simp only [beq_eq_false_iff_ne.mpr hitems0, Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          obtain ⟨k, hk2, hk30, hlen⟩ :=
            allocated_of_items_ne_zero_get hinv (fun hz => hitems0 (BitVec.eq_of_toNat_eq hz))
          have hb_cases : entries.length = 4 ∨ 8 ≤ entries.length := by
            rw [hlen]
            by_cases hk2_eq : k = 2
            · left; subst hk2_eq; rfl
            · right; have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega
          ipm have [pure hbmask, hBkt, hCtrl, hBackWand] by tableBackingOwn_allocated block h entries hlen
          rw [hbmask]
          let Post : List Val → SepProp := fun rets =>
            matchGprList 2 rets fun rs =>
              match rs with
              | [r0, r1] =>
                ⌜match cliMapLookup key m with
                 | some v => r0 = 1#64 ∧ r1 = v
                 | none => r0 = 0#64⌝ ∗
                U64MapOwn block mapPtr entries m
              | _ => ⌜False⌝
          let OuterFrame : SepProp :=
            ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
            ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
            ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
            ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
            (TableBucketsOwn h.ctrl entries -∗
             ptsTo h.ctrl .full (ctrlBytesOf k entries) -∗
             TableBackingOwn block h entries)
          have hclose :
              (TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ OuterFrame) ⊢
                U64MapOwn block mapPtr entries m := by
            ipm enter
            dsimp only [OuterFrame]
            ipm have [hc', hb', hg', hi', hBackWand'] from hyp H11
            rw [← hbmask]
            ipm have hBack' from hyp hBackWand' with [hyp H, hyp H1]
            ipm goal apply by u64MapOwn_close block mapPtr entries m h hp
            ipm frame
          have hret0 : cliMapLookup key m = none →
              (TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ OuterFrame) ⊢
                Post [.int .w64 0#64, .int .w64 key] := fun hnone => by
            dsimp only [Post, matchGprList]
            rw [hnone]
            ipm enter
            ipm goal split left []
            · ipm goal pure; rfl
            · ipm goal apply by hclose; ipm frame
          have hret1 : ∀ v' : BitVec 64, cliMapLookup key m = some v' →
              (TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full (ctrlBytesOf k entries) ∗ OuterFrame) ⊢
                Post [.int .w64 1#64, .int .w64 v'] := fun v' hsome => by
            dsimp only [Post, matchGprList]
            rw [hsome]
            ipm enter
            ipm goal split left []
            · ipm goal pure; exact ⟨rfl, rfl⟩
            · ipm goal apply by hclose; ipm frame
          ipm goal apply by hb_get_outer_loop (post := Post) (tailPost := Post) (Frame := OuterFrame)
            h.ctrl key k h.growthLeft.toNat h.items.toNat entries m hk2 hk30 hlen hb_cases
            hinv href hret0 hret1 (2 ^ k) 0 (fxHash key) (by omega)
            (fun _ _ hs => by omega) (fun _ hs => by omega)
            (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos
                rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero])
          dsimp only [OuterFrame]
          ipm frame)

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

end CaseStudies.Hashbrown.Proofs.V2

end
