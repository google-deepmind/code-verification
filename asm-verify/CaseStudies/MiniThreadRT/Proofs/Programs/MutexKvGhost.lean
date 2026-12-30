/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier

import Iris.BI.DerivedLaws
import Iris.BI.Instances
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Pure KV-Table Lemmas, Memory Predicates, & Ghost Protocol for `mutex_kv`

Provides:
1. Pure open-addressing KV-table lemmas complementing `Proofs.Pure.Models`
   (`kvHash_low15`, `kvInc_some_of_distinct_lt`, `kvInc_props`, `kvGet_mono`,
   `KvTableMatches`, prefix sums for `c_main`'s tally scan, and worker range partition).
2. Memory representation predicates & focusing lemmas (`ptsToKvSlot`, `ptsToKv`,
   `ptsToKv_of_zero_bytes`, `ptsToKv_focus`, `ptsToKv_focus_update`, `bigSepRange`,
   `bigSepRange_partition`, `ptsToBytes` splitting helpers).
3. Ghost-state protocol (`MutexKvExtra`, `KvGhostHandle`, `kvMutexInv`, `kvFinBody`,
   `kvFinInv`, `kvWgPost`) and the three atomic view-shifts (`kvGhost_alloc`,
   `kvGhost_step`, `kvGhost_extract`) that transfer `ptsToKv` out of the opaque
   `rt.Mutex` to `c_main` after `mt_wg_wait`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Pure KV-Table & Partition Lemmas -/

public theorem kvCap_pos : 0 < kvCap := by decide

public theorem kvHash_lt_kvCap (k : BitVec 64) : kvHash k < kvCap := by
  unfold kvHash kvCap
  have h1 : (32767#64 : BitVec 64).toNat = 2 ^ 15 - 1 := by decide
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem kvHash_mod_kvCap (k : BitVec 64) : kvHash k % kvCap = kvHash k :=
  Nat.mod_eq_of_lt (kvHash_lt_kvCap k)

/-- Compiler strength-reduction identity: `(k * 0x79b1) & 0x7fff = (k * 2654435761) & 0x7fff`. -/
public theorem kvHash_low15 (k : BitVec 64) :
    ((k * 0x79b1#64) &&& 0x7fff#64) = BitVec.ofNat 64 (kvHash k) := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 := by decide
  have h1 : ((k * 0x79b1#64) &&& 0x7fff#64).toNat = (k.toNat * 0x79b1) % 32768 := by
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_mul,
      show (0x79b1#64 : BitVec 64).toNat = 0x79b1 by decide,
      Nat.mod_mod_of_dvd _ (by decide : 32768 ∣ 2 ^ 64)]
  have h2 : kvHash k = (k.toNat * 2654435761) % 32768 := by
    unfold kvHash
    rw [BitVec.toNat_and, show (32767#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_mul,
      show (2654435761#64 : BitVec 64).toNat = 2654435761 by decide,
      Nat.mod_mod_of_dvd _ (by decide : 32768 ∣ 2 ^ 64)]
  have hlt : kvHash k < 2 ^ 64 := Nat.lt_trans (kvHash_lt_kvCap k) (by decide)
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h2]
  rw [Nat.mul_mod, Nat.mul_mod k.toNat 2654435761]

public theorem kvProbeIdx_succ_bv (base probe : Nat) :
    ((BitVec.ofNat 64 (kvProbeIdx kvCap_pos base probe).val + 1#64) &&& 0x7fff#64) =
      BitVec.ofNat 64 (kvProbeIdx kvCap_pos base (probe + 1)).val := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 := by decide
  have hlt1 : (kvProbeIdx kvCap_pos base probe).val < 32768 := (kvProbeIdx kvCap_pos base probe).isLt
  have hlt2 : (kvProbeIdx kvCap_pos base (probe + 1)).val < 32768 :=
    (kvProbeIdx kvCap_pos base (probe + 1)).isLt
  have hL : ((BitVec.ofNat 64 (kvProbeIdx kvCap_pos base probe).val + 1#64) &&& 0x7fff#64).toNat =
      ((kvProbeIdx kvCap_pos base probe).val + 1) % 32768 := by
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
      BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by omega : (kvProbeIdx kvCap_pos base probe).val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (kvProbeIdx kvCap_pos base probe).val + 1 < 2 ^ 64)]
  have hR : (BitVec.ofNat 64 (kvProbeIdx kvCap_pos base (probe + 1)).val).toNat =
      (kvProbeIdx kvCap_pos base (probe + 1)).val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hL, hR]
  dsimp only [kvProbeIdx, kvCap]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem listSum_zero {α β : Type} (zero : β) (add : β → β → β)
    (hzl : ∀ x, add zero x = x) (l : List α) :
    listSum zero add (fun _ => zero) l = zero := by
  induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih, hzl]

private theorem listSum_append {α β : Type} (zero : β) (add : β → β → β)
    (hzl : ∀ x, add zero x = x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (f : α → β) (l1 l2 : List α) :
    listSum zero add f (l1 ++ l2) = add (listSum zero add f l1) (listSum zero add f l2) := by
  induction l1 with
  | nil => simp [listSum, hzl]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, hassoc]

private theorem listSum_update_notin {α β : Type} [DecidableEq α] (zero : β) (add : β → β → β)
    (f : α → β) (a : α) (v : β) (l : List α) (hnotin : a ∉ l) :
    listSum zero add (fun x => if x = a then v else f x) l = listSum zero add f l := by
  induction l with
  | nil => rfl
  | cons y _ ih =>
    have hne : y ≠ a := fun h => hnotin (h ▸ List.mem_cons_self)
    simp only [listSum, hne, ↓reduceIte, ih (fun hm => hnotin (List.mem_cons_of_mem y hm))]

private theorem listSum_update {α β : Type} [DecidableEq α] (zero : β) (add : β → β → β)
    (hcomm : ∀ x y, add x y = add y x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (f : α → β) (a : α) (v : β) (l : List α) (hnd : l.Nodup) (hmem : a ∈ l) :
    add (listSum zero add (fun x => if x = a then v else f x) l) (f a) = add (listSum zero add f l) v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [listSum, ↓reduceIte, listSum_update_notin zero add f a v xs hnd.1]
      rw [hassoc, hcomm (listSum zero add f xs) (f a), ← hassoc, hcomm v (f a), hassoc,
        hcomm v (listSum zero add f xs), ← hassoc]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem')
      simp only [listSum, hne, ↓reduceIte]; rw [hassoc, ih hnd.2 hmem', ← hassoc]

private theorem listSum_nat_ge_len {α : Type} (f : α → Nat) (l : List α) (hge : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ listSum 0 (· + ·) f l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.length_cons, listSum]
    have h1 := hge x List.mem_cons_self
    have h2 := ih (fun y hy => hge y (List.mem_cons_of_mem x hy))
    omega

private theorem listSum_nat_le_elem {α : Type} (f : α → Nat) (l : List α) {a : α} (hmem : a ∈ l) :
    f a ≤ listSum 0 (· + ·) f l := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [listSum]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · omega
    · have := ih hmem'; omega

public theorem kvSlot_val_le_kvTotal (t : KvTable) (idx : Fin kvCap) {k : BitVec 64} {c : Nat}
    (hslot : t idx = some (k, c)) : c ≤ kvTotal t := by
  have h := listSum_nat_le_elem (fun i => (t i).elim 0 Prod.snd) (List.finRange kvCap)
    (List.mem_finRange idx)
  simpa [kvTotal, hslot] using h

private theorem kvProbeIdx_surj (base : Nat) (idx : Fin kvCap) :
    ∃ p < kvCap, kvProbeIdx kvCap_pos base p = idx := by
  refine ⟨(idx.val + kvCap - base % kvCap) % kvCap, Nat.mod_lt _ kvCap_pos, Fin.ext ?_⟩
  dsimp only [kvProbeIdx]
  have h1 : base % kvCap < kvCap := Nat.mod_lt _ kvCap_pos
  have h2 : (base + (idx.val + kvCap - base % kvCap) % kvCap) % kvCap =
      (base % kvCap + (idx.val + kvCap - base % kvCap)) % kvCap := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [h2, show base % kvCap + (idx.val + kvCap - base % kvCap) = idx.val + kvCap by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]

private theorem kvIncAux_some_of_none (t : KvTable) (k : BitVec 64) (base : Nat) :
    ∀ (fuel probe : Nat), (∃ p < fuel, t (kvProbeIdx kvCap_pos base (probe + p)) = none) →
      (kvIncAux kvCap_pos t k base probe fuel).isSome = true
  | 0, _, ⟨_, hp, _⟩ => absurd hp (Nat.not_lt_zero _)
  | fuel + 1, probe, ⟨p, hp, hnone⟩ => by
    simp only [kvIncAux]
    cases hslot : t (kvProbeIdx kvCap_pos base probe) with
    | none => simp
    | some _ =>
      simp only [Option.elim_some]; split
      · simp
      · cases p with
        | zero => simp only [Nat.add_zero] at hnone; rw [hnone] at hslot; cases hslot
        | succ p' =>
          exact kvIncAux_some_of_none t k base fuel (probe + 1)
            ⟨p', by omega, by simpa [show probe + 1 + p' = probe + (p' + 1) by omega] using hnone⟩

public theorem kvInc_some_of_distinct_lt (t : KvTable) (k : BitVec 64) (hlt : kvDistinct t < kvCap) :
    ∃ t', kvInc t k = some t' := by
  have hex : ∃ idx : Fin kvCap, t idx = none := Classical.byContradiction fun hall => by
    have hall' : ∀ idx ∈ List.finRange kvCap, 1 ≤ (t idx).elim 0 (fun _ => 1) := fun idx _ => by
      cases h : t idx with | none => exact absurd ⟨idx, h⟩ hall | some _ => simp
    have hge := listSum_nat_ge_len (fun i => (t i).elim 0 (fun _ => 1)) (List.finRange kvCap) hall'
    rw [List.length_finRange] at hge; exact absurd hge (by unfold kvDistinct at hlt; omega)
  obtain ⟨idx, hnone⟩ := hex
  obtain ⟨p, hp, hpEq⟩ := kvProbeIdx_surj (kvHash k % kvCap) idx
  exact Option.isSome_iff_exists.mp
    (kvIncAux_some_of_none t k (kvHash k % kvCap) kvCap 0 ⟨p, hp, by simpa [hpEq] using hnone⟩)

private theorem kvSet_stats (t : KvTable) (idx : Fin kvCap) (k : BitVec 64) (c : Nat) :
    kvTotal (kvSet t idx (some (k, c))) + (t idx).elim 0 Prod.snd = kvTotal t + c ∧
    kvDistinct (kvSet t idx (some (k, c))) + (t idx).elim 0 (fun _ => 1) = kvDistinct t + 1 ∧
    kvWeightedSum (kvSet t idx (some (k, c))) + (t idx).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2) =
      kvWeightedSum t + k * BitVec.ofNat 64 c := by
  have h1 := listSum_update 0 (· + ·) Nat.add_comm Nat.add_assoc
    (fun i => (t i).elim 0 Prod.snd) idx c (List.finRange kvCap) (List.nodup_finRange _) (List.mem_finRange _)
  have h2 := listSum_update 0 (· + ·) Nat.add_comm Nat.add_assoc
    (fun i => (t i).elim 0 (fun _ => 1)) idx 1 (List.finRange kvCap) (List.nodup_finRange _) (List.mem_finRange _)
  have h3 := listSum_update 0#64 (· + ·) BitVec.add_comm BitVec.add_assoc
    (fun i => (t i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) idx
    (k * BitVec.ofNat 64 c) (List.finRange kvCap) (List.nodup_finRange _) (List.mem_finRange _)
  have f1 : (fun i => (kvSet t idx (some (k, c)) i).elim 0 Prod.snd) =
      (fun i => if i = idx then c else (t i).elim 0 Prod.snd) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  have f2 : (fun i => (kvSet t idx (some (k, c)) i).elim 0 (fun _ => 1)) =
      (fun i => if i = idx then 1 else (t i).elim 0 (fun _ => 1)) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  have f3 : (fun i => (kvSet t idx (some (k, c)) i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) =
      (fun i => if i = idx then k * BitVec.ofNat 64 c else (t i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  exact ⟨by unfold kvTotal; rw [f1, h1], by unfold kvDistinct; rw [f2, h2], by unfold kvWeightedSum; rw [f3, h3]⟩

private theorem kvIncAux_props (t t' : KvTable) (k : BitVec 64) (base : Nat) :
    ∀ (probe fuel : Nat), KvPosCounts t → kvIncAux kvCap_pos t k base probe fuel = some t' →
      kvTotal t' = kvTotal t + 1 ∧ kvDistinct t' ≤ kvDistinct t + 1 ∧
      kvWeightedSum t' = kvWeightedSum t + k ∧ KvPosCounts t' ∧ KvExtends t t' ∧
      0 < kvGetAux kvCap_pos t' k base probe fuel
  | _, 0, _, h => by simp [kvIncAux] at h
  | probe, fuel + 1, hpos, h => by
    simp only [kvIncAux] at h
    cases hslot : t (kvProbeIdx kvCap_pos base probe) with
    | none =>
      simp only [hslot, Option.elim_none, Option.some.injEq] at h; subst h
      obtain ⟨htot, hdis, hwsum⟩ := kvSet_stats t (kvProbeIdx kvCap_pos base probe) k 1
      simp only [hslot, Option.elim_none, Nat.add_zero, BitVec.add_zero, BitVec.mul_one] at htot hdis hwsum
      refine ⟨htot, by omega, hwsum, ?_, ?_, by simp [kvGetAux, kvSet]⟩
      · intro i k' c hi; by_cases hEq : i = kvProbeIdx kvCap_pos base probe
        · subst hEq; simp only [kvSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi; omega
        · simp only [kvSet, hEq, ↓reduceIte] at hi; exact hpos i k' c hi
      · intro i k' c hi; by_cases hEq : i = kvProbeIdx kvCap_pos base probe
        · subst hEq; rw [hslot] at hi; cases hi
        · exact ⟨c, Nat.le_refl _, by simp [kvSet, hEq, hi]⟩
    | some p =>
      simp only [hslot, Option.elim_some] at h
      split at h
      · next heq =>
        simp only [Option.some.injEq] at h; subst h; have hpk : p.1 = k := beq_iff_eq.mp heq
        obtain ⟨htot, hdis, hwsum⟩ := kvSet_stats t (kvProbeIdx kvCap_pos base probe) p.1 (p.2 + 1)
        simp only [hslot, Option.elim_some] at htot hdis hwsum
        have hws_eq : kvWeightedSum (kvSet t (kvProbeIdx kvCap_pos base probe) (some (p.1, p.2 + 1))) =
            kvWeightedSum t + k := by
          have h1 : kvWeightedSum (kvSet t (kvProbeIdx kvCap_pos base probe) (some (p.1, p.2 + 1))) +
              p.1 * BitVec.ofNat 64 p.2 = (kvWeightedSum t + k) + p.1 * BitVec.ofNat 64 p.2 := by
            rw [hwsum, show p.1 * BitVec.ofNat 64 (p.2 + 1) = p.1 * BitVec.ofNat 64 p.2 + k by
                rw [hpk, BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one],
              BitVec.add_assoc, BitVec.add_comm (p.1 * BitVec.ofNat 64 p.2) k, ← BitVec.add_assoc]
          simpa [BitVec.add_sub_cancel] using congrArg (· - p.1 * BitVec.ofNat 64 p.2) h1
        refine ⟨by omega, by omega, hws_eq, ?_, ?_, by simp [kvGetAux, kvSet, hpk]⟩
        · intro i k' c hi; by_cases hEq : i = kvProbeIdx kvCap_pos base probe
          · subst hEq; simp only [kvSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi; omega
          · simp only [kvSet, hEq, ↓reduceIte] at hi; exact hpos i k' c hi
        · intro i k' c hi; by_cases hEq : i = kvProbeIdx kvCap_pos base probe
          · subst hEq; rw [hslot] at hi; injection hi with hp'; cases hp'
            exact ⟨c + 1, Nat.le_succ _, by simp [kvSet]⟩
          · exact ⟨c, Nat.le_refl _, by simp [kvSet, hEq, hi]⟩
      · next hne =>
        obtain ⟨htot, hdis, hws, hpos', hext, hget⟩ := kvIncAux_props t t' k base (probe + 1) fuel hpos h
        obtain ⟨_, _, hslot'⟩ := hext (kvProbeIdx kvCap_pos base probe) p.1 p.2 hslot
        refine ⟨htot, hdis, hws, hpos', hext, ?_⟩
        simp only [kvGetAux, hslot', Option.elim_some, hne, Bool.false_eq_true, ↓reduceIte]; exact hget

public theorem kvInc_props (t t' : KvTable) (k : BitVec 64)
    (hpos : KvPosCounts t) (hinc : kvInc t k = some t') :
    kvTotal t' = kvTotal t + 1 ∧ kvDistinct t' ≤ kvDistinct t + 1 ∧
    kvWeightedSum t' = kvWeightedSum t + k ∧ KvPosCounts t' ∧ KvExtends t t' ∧ 0 < kvGet t' k :=
  kvIncAux_props t t' k (kvHash k % kvCap) 0 kvCap hpos hinc

private theorem kvGetAux_mono (t t' : KvTable) (k : BitVec 64) (base : Nat) :
    ∀ (probe fuel : Nat), KvExtends t t' →
      0 < kvGetAux kvCap_pos t k base probe fuel → 0 < kvGetAux kvCap_pos t' k base probe fuel
  | _, 0, _, h => by simp [kvGetAux] at h
  | probe, fuel + 1, hext, h => by
    simp only [kvGetAux] at h ⊢
    cases hslot : t (kvProbeIdx kvCap_pos base probe) with
    | none => simp [hslot] at h
    | some p =>
      obtain ⟨_, hle, hslot'⟩ := hext (kvProbeIdx kvCap_pos base probe) p.1 p.2 hslot
      simp only [hslot, Option.elim_some] at h; simp only [hslot', Option.elim_some]
      split at h <;> rename_i heq
      · simp only [heq, ↓reduceIte]; omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact kvGetAux_mono t t' k base (probe + 1) fuel hext h

public theorem kvGet_mono (t t' : KvTable) (k : BitVec 64)
    (hext : KvExtends t t') (h : 0 < kvGet t k) : 0 < kvGet t' k :=
  kvGetAux_mono t t' k (kvHash k % kvCap) 0 kvCap hext h

/-- Sum of `keys[i]` over a list of indices `rem`. -/
@[expose] public def sumIdxKeys (keys : List (BitVec 64)) (rem : List Nat) : BitVec 64 :=
  listSum 0#64 (· + ·) (fun i => keys.getD i 0#64) rem

public theorem sumIdxKeys_nil (keys : List (BitVec 64)) : sumIdxKeys keys [] = 0#64 := rfl

public theorem sumIdxKeys_range (keys : List (BitVec 64)) :
    sumIdxKeys keys (List.range keys.length) = sumU64 keys := by
  have haux : ∀ (off : Nat) (ks : List (BitVec 64)),
      (∀ i < ks.length, keys.getD (off + i) 0#64 = ks.getD i 0#64) →
      listSum 0#64 (· + ·) (fun i => keys.getD i 0#64) ((List.range ks.length).map (off + ·)) =
        sumU64 ks := by
    intro off ks
    induction ks generalizing off with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hget
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, listSum]
      have h0 := hget 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      simp only [Nat.add_zero]
      rw [h0, sumU64_cons]
      congr 1
      have hmap : ((List.range xs.length).map ((off + ·) ∘ Nat.succ)) =
          (List.range xs.length).map ((off + 1) + ·) := by
        apply List.map_congr_left; intro a _; simp only [Function.comp_apply]; omega
      rw [hmap]
      exact ih (off + 1) fun i hi => by
        have h := hget (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
  have h := haux 0 keys (fun i _ => by simp)
  unfold sumIdxKeys
  simpa using h

public theorem sumIdxKeys_erase (keys : List (BitVec 64)) (rem : List Nat) (i : Nat)
    (hmem : i ∈ rem) :
    sumIdxKeys keys rem = keys.getD i 0#64 + sumIdxKeys keys (rem.erase i) := by
  induction rem with
  | nil => cases hmem
  | cons x xs ih =>
    unfold sumIdxKeys; simp only [listSum]
    by_cases hxi : x = i
    · subst hxi; simp [List.erase_cons_head]
    · have hne : (x == i) = false := beq_eq_false_iff_ne.mpr hxi
      have hmem' : i ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxi)
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, listSum]
      have hrec := ih hmem'
      unfold sumIdxKeys at hrec
      rw [hrec, ← BitVec.add_assoc, BitVec.add_comm (keys.getD x 0#64) (keys.getD i 0#64), BitVec.add_assoc]

/-- Concurrent KV-table invariant connecting `t : KvTable` to the not-yet-inserted indices `rem`. -/
@[expose] public def KvTableMatches (keys : List (BitVec 64)) (n : Nat) (rem : List Nat) (t : KvTable) : Prop :=
  kvTotal t + rem.length = n ∧
  kvDistinct t ≤ kvTotal t ∧
  kvWeightedSum t + sumIdxKeys keys rem = sumU64 keys ∧
  KvPosCounts t ∧
  (∀ j < n, j ∉ rem → 0 < kvGet t (keys.getD j 0#64))

public theorem kvTableMatches_init (keys : List (BitVec 64)) :
    KvTableMatches keys keys.length (List.range keys.length) kvEmpty := by
  have h0 : kvTotal kvEmpty = 0 := listSum_zero 0 (· + ·) Nat.zero_add _
  have hd0 : kvDistinct kvEmpty = 0 := listSum_zero 0 (· + ·) Nat.zero_add _
  have hw0 : kvWeightedSum kvEmpty = 0#64 := listSum_zero 0#64 (· + ·) BitVec.zero_add _
  refine ⟨(by rw [h0, List.length_range]; omega), (by rw [h0, hd0]),
    (by rw [hw0, BitVec.zero_add, sumIdxKeys_range]),
    (fun _ _ _ h => by cases h),
    (fun j hj hnotin => absurd (List.mem_range.mpr hj) hnotin)⟩

public theorem kvTableMatches_step {keys : List (BitVec 64)} {n : Nat} {rem : List Nat}
    {t t' : KvTable} {i : Nat}
    (_hnd : rem.Nodup) (hmem : i ∈ rem)
    (hm : KvTableMatches keys n rem t)
    (hinc : kvInc t (keys.getD i 0#64) = some t') :
    KvTableMatches keys n (rem.erase i) t' ∧ 0 < kvGet t' (keys.getD i 0#64) := by
  obtain ⟨htot, hdis, hws, hpos, hget⟩ := hm
  obtain ⟨htot', hdis', hws', hpos', hext', hget_i⟩ := kvInc_props t t' (keys.getD i 0#64) hpos hinc
  have hlen_er : (rem.erase i).length + 1 = rem.length := by
    have := List.length_erase_of_mem hmem
    have hpos_len : 0 < rem.length := List.length_pos_of_mem hmem
    omega
  have hsum_er := sumIdxKeys_erase keys rem i hmem
  refine ⟨⟨by omega, by omega, ?_, hpos', ?_⟩, hget_i⟩
  · rw [hws', BitVec.add_assoc, ← hsum_er]; exact hws
  · intro j hj hnotin
    by_cases hji : j = i
    · subst hji; exact hget_i
    · have hj_notin : j ∉ rem := fun hjm => hnotin ((List.mem_erase_of_ne hji).mpr hjm)
      exact kvGet_mono t t' (keys.getD j 0#64) hext' (hget j hj hj_notin)

/-! ### Prefix sums for `c_main`'s linear tally scan over `g_kv[0..32768)` -/

@[expose] public def kvTotalPrefix (t : KvTable) (i : Nat) : Nat :=
  listSum 0 (· + ·) (fun j => (t j).elim 0 Prod.snd) ((List.finRange kvCap).take i)

@[expose] public def kvDistinctPrefix (t : KvTable) (i : Nat) : Nat :=
  listSum 0 (· + ·) (fun j => (t j).elim 0 (fun _ => 1)) ((List.finRange kvCap).take i)

@[expose] public def kvWeightedSumPrefix (t : KvTable) (i : Nat) : BitVec 64 :=
  listSum 0#64 (· + ·) (fun j => (t j).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) ((List.finRange kvCap).take i)

public theorem kvTotalPrefix_zero (t : KvTable) : kvTotalPrefix t 0 = 0 := rfl
public theorem kvDistinctPrefix_zero (t : KvTable) : kvDistinctPrefix t 0 = 0 := rfl
public theorem kvWeightedSumPrefix_zero (t : KvTable) : kvWeightedSumPrefix t 0 = 0#64 := rfl

public theorem kvTotalPrefix_full (t : KvTable) : kvTotalPrefix t kvCap = kvTotal t := by
  simp [kvTotalPrefix, kvTotal, List.take_of_length_le (by simp : (List.finRange kvCap).length ≤ kvCap)]

public theorem kvDistinctPrefix_full (t : KvTable) : kvDistinctPrefix t kvCap = kvDistinct t := by
  simp [kvDistinctPrefix, kvDistinct, List.take_of_length_le (by simp : (List.finRange kvCap).length ≤ kvCap)]

public theorem kvWeightedSumPrefix_full (t : KvTable) : kvWeightedSumPrefix t kvCap = kvWeightedSum t := by
  simp [kvWeightedSumPrefix, kvWeightedSum, List.take_of_length_le (by simp : (List.finRange kvCap).length ≤ kvCap)]

private theorem finRange_take_succ {m i : Nat} (hi : i < m) :
    (List.finRange m).take (i + 1) = (List.finRange m).take i ++ [⟨i, hi⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
  simp [List.getElem_finRange]

public theorem kvTotalPrefix_succ (t : KvTable) {i : Nat} (hi : i < kvCap) :
    kvTotalPrefix t (i + 1) = kvTotalPrefix t i + (t ⟨i, hi⟩).elim 0 Prod.snd := by
  unfold kvTotalPrefix
  rw [finRange_take_succ hi, listSum_append 0 (· + ·) Nat.zero_add Nat.add_assoc]
  simp [listSum]

public theorem kvDistinctPrefix_succ (t : KvTable) {i : Nat} (hi : i < kvCap) :
    kvDistinctPrefix t (i + 1) = kvDistinctPrefix t i + (t ⟨i, hi⟩).elim 0 (fun _ => 1) := by
  unfold kvDistinctPrefix
  rw [finRange_take_succ hi, listSum_append 0 (· + ·) Nat.zero_add Nat.add_assoc]
  simp [listSum]

public theorem kvWeightedSumPrefix_succ (t : KvTable) {i : Nat} (hi : i < kvCap) :
    kvWeightedSumPrefix t (i + 1) =
      kvWeightedSumPrefix t i + (t ⟨i, hi⟩).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2) := by
  unfold kvWeightedSumPrefix
  rw [finRange_take_succ hi, listSum_append 0#64 (· + ·) BitVec.zero_add BitVec.add_assoc]
  simp [listSum, BitVec.add_zero]

/-! ### Worker Partition Arithmetic (`start w = w*n/workers`, `stop w = (w+1)*n/workers`) -/

@[expose] public def kvWorkers (n : Nat) : Nat := if n < 4 then n else 4
@[expose] public def kvStart (n workers w : Nat) : Nat := (w * n) / workers
@[expose] public def kvStop (n workers w : Nat) : Nat := ((w + 1) * n) / workers

public theorem kvStart_le_kvStop (n workers w : Nat) :
    kvStart n workers w ≤ kvStop n workers w := by
  unfold kvStart kvStop
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ w))

public theorem kvStop_le_n (n workers w : Nat) (hw : w < workers) :
    kvStop n workers w ≤ n := by
  unfold kvStop
  have h1 : (w + 1) * n ≤ workers * n := Nat.mul_le_mul_right n hw
  have hpos : 0 < workers := by omega
  calc ((w + 1) * n) / workers ≤ (workers * n) / workers := Nat.div_le_div_right h1
    _ = n := Nat.mul_div_right n hpos

public theorem kvStart_lt_kvStop (n workers w : Nat) (hw_pos : 0 < workers) (hw_le : workers ≤ n) :
    kvStart n workers w < kvStop n workers w := by
  unfold kvStart kvStop
  have hmul : (w + 1) * n = w * n + n := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul]
  have hstep : w * n / workers + 1 = (w * n + workers) / workers := by
    rw [Nat.add_div_right _ hw_pos]
  have hle : (w * n + workers) / workers ≤ (w * n + n) / workers :=
    Nat.div_le_div_right (Nat.add_le_add_left hw_le _)
  omega

/-! ## 2. Memory Representation Predicates (`ptsToKv`, `bigSepRange`, Byte Helpers) -/

section MemPreds

variable {Extra : Nat → Iris.GFunctor}

public theorem ptsToBytes_split_at (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (k : Nat) (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs ⊣⊢
      iprop(ptsToBytes addr dq (bs.take k) ∗ ptsToBytes (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen_sum : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    rw [List.length_take, List.length_drop]; omega
  have h1 := ptsToBytes_append (Extra := Extra) addr dq (bs.take k) (bs.drop k) hlen_sum
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h1
  rw [h1]; exact .rfl

public theorem ptsToBytes4_to_ptsTo32 (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (h4 : bs.length = 4) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ ptsTo32 addr dq (Arm64.word32OfBytesLE bs 0) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h4
  have hle : leBytes32 (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] := by
    have hget : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := rfl
    rw [hget]; unfold leBytes32
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
        decide_true, Bool.true_and, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : ¬ (8 + i < 8) := by omega
      have h3 : 8 + i - 8 = i := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h3,
        decide_true, Bool.true_and, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : ¬ (16 + i < 8) := by omega
      have h2 : ¬ (16 + i - 8 < 8) := by omega
      have h4 : 16 + i - 8 - 8 = i := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h4,
        decide_true, Bool.true_and, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : ¬ (24 + i < 8) := by omega
      have h2 : ¬ (24 + i - 8 < 8) := by omega
      have h3 : ¬ (24 + i - 8 - 8 < 8) := by omega
      have h4 : 24 + i - 8 - 8 - 8 = i := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4,
        decide_true, Bool.true_and, ↓reduceIte]
  rw [ptsTo32_eq, ptsToBytes_eq, hle]

/-- Separating conjunction over a contiguous index range `[lo, lo + len)`. -/
@[expose] public def bigSepRange (lo len : Nat) (P : Nat → MtIPropFor Extra) : MtIPropFor Extra :=
  match len with
  | 0 => iprop(emp)
  | m + 1 => iprop(P lo ∗ bigSepRange (lo + 1) m P)

@[simp] public theorem bigSepRange_zero (lo : Nat) (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo 0 P = iprop(emp) := rfl

@[simp] public theorem bigSepRange_succ (lo m : Nat) (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo (m + 1) P = iprop(P lo ∗ bigSepRange (lo + 1) m P) := rfl

public theorem bigSepRange_append (lo a b : Nat) (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo (a + b) P ⊣⊢
      iprop(bigSepRange lo a P ∗ bigSepRange (lo + a) b P) := by
  induction a generalizing lo with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, bigSepRange_zero]
    exact BI.emp_sep.symm
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, bigSepRange_succ, bigSepRange_succ]
    refine BiEntails.trans (BI.sep_congr .rfl (ih (lo + 1))) ?_
    rw [show lo + 1 + a = lo + (a + 1) by omega]
    exact BI.sep_assoc.symm

public theorem bigSepRange_snoc (lo a : Nat) (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo (a + 1) P ⊣⊢
      iprop(bigSepRange lo a P ∗ P (lo + a)) := by
  refine (bigSepRange_append lo a 1 P).trans ?_
  simp only [bigSepRange_succ, bigSepRange_zero]
  exact BI.sep_congr .rfl BI.sep_emp

public theorem bigSepRange_sep (lo len : Nat) (P Q : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo len (fun i => iprop(P i ∗ Q i)) ⊣⊢
      iprop(bigSepRange lo len P ∗ bigSepRange lo len Q) := by
  induction len generalizing lo with
  | zero => simp only [bigSepRange_zero]; exact BI.emp_sep.symm
  | succ m ih =>
    simp only [bigSepRange_succ]
    refine (BI.sep_congr .rfl (ih (lo + 1))).trans ?_
    constructor
    · mt_start as ⟨⟨hP, hQ⟩, ⟨hPs, hQs⟩⟩; mt_frame
    · mt_start as ⟨⟨hP, hPs⟩, ⟨hQ, hQs⟩⟩; mt_frame

public theorem bigSepRange_extract (lo len k : Nat) (hk : k < len) (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) lo len P ⊣⊢
      iprop(P (lo + k) ∗ bigSepRange lo k P ∗ bigSepRange (lo + k + 1) (len - k - 1) P) := by
  have hlen : len = k + (1 + (len - k - 1)) := by omega
  have h1 := bigSepRange_append (Extra := Extra) lo k (1 + (len - k - 1)) P
  rw [← hlen] at h1
  refine h1.trans ?_
  rw [show 1 + (len - k - 1) = (len - k - 1) + 1 by omega, bigSepRange_succ]
  constructor
  · mt_start as ⟨hPre, ⟨hK, hPost⟩⟩; mt_frame
  · mt_start as ⟨hK, ⟨hPre, hPost⟩⟩; mt_frame

public theorem bigSepRange_partition (n workers : Nat) (hw : 0 < workers)
    (P : Nat → MtIPropFor Extra) :
    bigSepRange (Extra := Extra) 0 n P ⊣⊢
      bigSepFin workers (fun w => bigSepRange (kvStart n workers w.val)
        (kvStop n workers w.val - kvStart n workers w.val) P) := by
  have haux : ∀ (m : Nat) (hm : m ≤ workers),
      bigSepRange (Extra := Extra) 0 ((m * n) / workers) P ⊣⊢
        bigSepFin m (fun w => bigSepRange (kvStart n workers w.val)
          (kvStop n workers w.val - kvStart n workers w.val) P) := by
    intro m
    induction m with
    | zero => intro _; simp [bigSepRange_zero, bigSepFin_zero]
    | succ m ih =>
      intro hm
      have hle : (m * n) / workers ≤ ((m + 1) * n) / workers :=
        kvStart_le_kvStop n workers m
      have hsum : ((m + 1) * n) / workers = (m * n) / workers + (((m + 1) * n) / workers - (m * n) / workers) := by
        omega
      have h1 : bigSepRange (Extra := Extra) 0 (((m + 1) * n) / workers) P ⊣⊢
          iprop(bigSepRange 0 ((m * n) / workers) P ∗
                bigSepRange ((m * n) / workers) (((m + 1) * n) / workers - (m * n) / workers) P) := by
        have ha := bigSepRange_append (Extra := Extra) 0 ((m * n) / workers)
          (((m + 1) * n) / workers - (m * n) / workers) P
        rw [← hsum, Nat.zero_add] at ha; exact ha
      have hfin_snoc : ∀ (k : Nat) (f : Fin (k + 1) → MtIPropFor Extra),
          bigSepFin (k + 1) f ⊣⊢ iprop(bigSepFin k (fun i => f i.castSucc) ∗ f ⟨k, Nat.lt_succ_self k⟩) := by
        intro k
        induction k with
        | zero =>
          intro f; simp only [bigSepFin_succ, bigSepFin_zero]
          exact BI.sep_emp.trans BI.emp_sep.symm
        | succ k ihk =>
          intro f
          have hL := bigSepFin_succ (Extra := Extra) (n := k + 1) f
          have hR := bigSepFin_succ (Extra := Extra) (n := k) (fun i => f i.castSucc)
          rw [hL, hR]
          refine (BI.sep_congr .rfl (ihk (fun i => f i.succ))).trans ?_
          exact BI.sep_assoc.symm
      refine h1.trans ((BI.sep_congr (ih (by omega)) .rfl).trans ?_)
      exact (hfin_snoc m (fun w => bigSepRange (kvStart n workers w.val)
        (kvStop n workers w.val - kvStart n workers w.val) P)).symm
  have hfull := haux workers (Nat.le_refl workers)
  rwa [Nat.mul_div_right n hw] at hfull

/-- One 24-byte `kv_slot_t` (`{ uint64_t key, val, used; }`) in memory. -/
public def ptsToKvSlot (addr : BitVec 64) (dq : DFrac)
    (slot : Option (BitVec 64 × Nat)) : MtIPropFor Extra :=
  match slot with
  | none =>
      iprop(∃ k v : BitVec 64,
        ptsTo64 addr dq k ∗ ptsTo64 (addr + 8#64) dq v ∗ ptsTo64 (addr + 16#64) dq 0#64)
  | some (k, c) =>
      iprop(ptsTo64 addr dq k ∗ ptsTo64 (addr + 8#64) dq (BitVec.ofNat 64 c) ∗
            ptsTo64 (addr + 16#64) dq 1#64)

public theorem ptsToKvSlot_none (addr : BitVec 64) (dq : DFrac) :
    ptsToKvSlot (Extra := Extra) addr dq none =
      iprop(∃ k v : BitVec 64,
        ptsTo64 addr dq k ∗ ptsTo64 (addr + 8#64) dq v ∗ ptsTo64 (addr + 16#64) dq 0#64) := by rfl

public theorem ptsToKvSlot_some (addr : BitVec 64) (dq : DFrac) (k : BitVec 64) (c : Nat) :
    ptsToKvSlot (Extra := Extra) addr dq (some (k, c)) =
      iprop(ptsTo64 addr dq k ∗ ptsTo64 (addr + 8#64) dq (BitVec.ofNat 64 c) ∗
            ptsTo64 (addr + 16#64) dq 1#64) := by rfl

public instance instTimelessPtsToKvSlot (addr : BitVec 64) (dq : DFrac)
    (slot : Option (BitVec 64 × Nat)) : Timeless (ptsToKvSlot (Extra := Extra) addr dq slot) := by
  cases slot with
  | none =>
    unfold ptsToKvSlot
    refine @Iris.BI.exists_timeless _ _ _ _ fun _ =>
      @Iris.BI.exists_timeless _ _ _ _ fun _ =>
        @Iris.BI.sep_timeless _ _ _ _ (instTimelessPtsTo64 _ _ _)
          (@Iris.BI.sep_timeless _ _ _ _ (instTimelessPtsTo64 _ _ _) (instTimelessPtsTo64 _ _ _))
  | some p =>
    unfold ptsToKvSlot
    exact @Iris.BI.sep_timeless _ _ _ _ (instTimelessPtsTo64 _ _ _)
      (@Iris.BI.sep_timeless _ _ _ _ (instTimelessPtsTo64 _ _ _) (instTimelessPtsTo64 _ _ _))

public instance instTimelessBigSepRange (lo len : Nat) (P : Nat → MtIPropFor Extra)
    [inst : ∀ i, Timeless (P i)] : Timeless (bigSepRange (Extra := Extra) lo len P) := by
  induction len generalizing lo with
  | zero => simp only [bigSepRange_zero]; infer_instance
  | succ m ih =>
    simp only [bigSepRange_succ]
    haveI : Timeless (bigSepRange (Extra := Extra) (lo + 1) m P) := ih (lo + 1)
    exact @Iris.BI.sep_timeless _ _ _ _ (inst lo) ‹_›

/-- Full 32768-slot open-addressing KV table `g_kv` in memory. -/
public def ptsToKv (base : BitVec 64) (dq : DFrac) (t : KvTable) : MtIPropFor Extra :=
  bigSepRange 0 kvCap (fun i =>
    if h : i < kvCap then ptsToKvSlot (base + BitVec.ofNat 64 (24 * i)) dq (t ⟨i, h⟩) else iprop(emp))

public instance instTimelessPtsToKv (base : BitVec 64) (dq : DFrac) (t : KvTable) :
    Timeless (ptsToKv (Extra := Extra) base dq t) := by
  unfold ptsToKv
  haveI : ∀ i : Nat, Timeless (if h : i < kvCap then
      ptsToKvSlot (Extra := Extra) (base + BitVec.ofNat 64 (24 * i)) dq (t ⟨i, h⟩) else iprop(emp)) := by
    intro i; split <;> infer_instance
  exact instTimelessBigSepRange 0 kvCap _

private theorem ptsToBytes_rep24_to_kvSlot (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate 24 0#8) ⊢
      ptsToKvSlot addr (.own 1) none := by
  have h1 := (ptsToBytes_split_at (Extra := Extra) addr (.own 1) (List.replicate 24 0#8) 8
    (by simp) (by simp)).1
  have h2 := (ptsToBytes_split_at (Extra := Extra) (addr + 8#64) (.own 1) (List.replicate 16 0#8) 8
    (by simp) (by simp)).1
  have ht1 : (List.replicate 24 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
  have hd1 : (List.replicate 24 (0#8 : BitVec 8)).drop 8 = List.replicate 16 0#8 := by decide
  have ht2 : (List.replicate 16 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
  have hd2 : (List.replicate 16 (0#8 : BitVec 8)).drop 8 = List.replicate 8 0#8 := by decide
  rw [ht1, hd1] at h1; rw [ht2, hd2] at h2
  rw [show addr + 8#64 + 8#64 = addr + 16#64 by bv_omega] at h2
  mt_start as hB
  mt_apply (entails_cut h1); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨h0, hRem⟩
  mt_apply (entails_cut h2); mt_splitl [hRem]; (focus mt_exact hRem); mt_intro ⟨h8, h16⟩
  unfold ptsToKvSlot; dsimp only
  mt_exists 0#64, 0#64
  mt_splitl [h0]
  · mt_apply (entails_of_eq (ptsTo64_zero_of_ptsToBytes_replicate8 addr (.own 1))); mt_exact h0
  · mt_splitl [h8]
    · mt_apply (entails_of_eq (ptsTo64_zero_of_ptsToBytes_replicate8 (addr + 8#64) (.own 1))); mt_exact h8
    · mt_apply (entails_of_eq (ptsTo64_zero_of_ptsToBytes_replicate8 (addr + 16#64) (.own 1))); mt_exact h16

private theorem bigSepRange_congr {lo len : Nat} {A B : Nat → MtIPropFor Extra}
    (h : ∀ j, lo ≤ j → j < lo + len → A j = B j) :
    bigSepRange (Extra := Extra) lo len A ⊢ bigSepRange lo len B := by
  induction len generalizing lo with
  | zero => simp [bigSepRange_zero]
  | succ r ih =>
    simp only [bigSepRange_succ]
    rw [h lo (Nat.le_refl _) (by omega)]
    exact BI.sep_mono .rfl (ih fun j h1 h2 => h j (by omega) (by omega))

public theorem ptsToKv_of_zero_bytes (base : BitVec 64) :
    ptsToBytes (Extra := Extra) base (.own 1) (List.replicate (24 * kvCap) 0#8) ⊢
      ptsToKv base (.own 1) kvEmpty := by
  have haux : ∀ (m lo : Nat) (addr : BitVec 64), 24 * m ≤ 2 ^ 64 →
      ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate (24 * m) 0#8) ⊢
        bigSepRange lo m (fun i => ptsToKvSlot (addr + BitVec.ofNat 64 (24 * (i - lo))) (.own 1) none) := by
    intro m
    induction m with
    | zero =>
      intro lo addr _
      simp only [Nat.mul_zero, List.replicate_zero, bigSepRange_zero]
      mt_start as _; mt_frame
    | succ m ih =>
      intro lo addr hcap
      have hlen : (List.replicate (24 * (m + 1)) (0#8 : BitVec 8)).length = 24 * (m + 1) := by simp
      have hsp := (ptsToBytes_split_at (Extra := Extra) addr (.own 1)
        (List.replicate (24 * (m + 1)) 0#8) 24 (by rw [hlen]; omega) (by rw [hlen]; omega)).1
      have htk : (List.replicate (24 * (m + 1)) (0#8 : BitVec 8)).take 24 = List.replicate 24 0#8 := by
        rw [List.take_replicate, Nat.min_eq_left (by omega)]
      have hdr : (List.replicate (24 * (m + 1)) (0#8 : BitVec 8)).drop 24 = List.replicate (24 * m) 0#8 := by
        rw [List.drop_replicate, show 24 * (m + 1) - 24 = 24 * m by omega]
      rw [htk, hdr] at hsp
      simp only [bigSepRange_succ]
      mt_start as hB
      mt_apply (entails_cut hsp); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨hHead, hTail⟩
      mt_splitl [hHead]
      · rw [show addr + BitVec.ofNat 64 (24 * (lo - lo)) = addr by simp]
        mt_apply (ptsToBytes_rep24_to_kvSlot addr); mt_exact hHead
      · mt_apply (entails_cut (ih (lo + 1) (addr + 24#64) (by omega)))
        mt_splitl [hTail]; (focus mt_exact hTail); mt_intro hRest
        mt_apply (bigSepRange_congr
          (A := fun i => ptsToKvSlot (addr + 24#64 + BitVec.ofNat 64 (24 * (i - (lo + 1)))) (.own 1) none)
          (B := fun i => ptsToKvSlot (addr + BitVec.ofNat 64 (24 * (i - lo))) (.own 1) none)
          fun j hj _ => by
            have hsub : 24 * (j - lo) = 24 + 24 * (j - (lo + 1)) := by omega
            have haddr : addr + 24#64 + BitVec.ofNat 64 (24 * (j - (lo + 1))) =
                addr + BitVec.ofNat 64 (24 * (j - lo)) := by
              rw [hsub, BitVec.ofNat_add, BitVec.add_assoc]
            rw [haddr])
        mt_exact hRest
  unfold ptsToKv kvEmpty kvEmptyN
  refine (haux kvCap 0 base (by decide)).trans ?_
  exact bigSepRange_congr fun j _ hj => by
    have hj' : j < kvCap := by omega
    simp [hj']

/-- Focus and optionally update slot `idx` of `ptsToKv base dq t`. -/
public theorem ptsToKv_focus_update (base : BitVec 64) (dq : DFrac) (t : KvTable)
    (idx : Fin kvCap) :
    ptsToKv (Extra := Extra) base dq t ⊢
      iprop(ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq (t idx) ∗
            (∀ newSlot : Option (BitVec 64 × Nat),
              ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq newSlot -∗
              ptsToKv base dq (kvSet t idx newSlot))) := by
  unfold ptsToKv
  let P (tbl : KvTable) (i : Nat) : MtIPropFor Extra :=
    if h : i < kvCap then ptsToKvSlot (base + BitVec.ofNat 64 (24 * i)) dq (tbl ⟨i, h⟩) else iprop(emp)
  have h1 := (bigSepRange_extract (Extra := Extra) 0 kvCap idx.val idx.isLt (P t)).1
  mt_start as hAll
  mt_apply (entails_cut h1); mt_splitl [hAll]; (focus mt_exact hAll); mt_intro ⟨hSlot, ⟨hPre, hPost⟩⟩
  have hSlotEq : P t (0 + idx.val) = ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq (t idx) := by
    simp [P, idx.isLt]
  rw [hSlotEq] at *
  mt_splitl [hSlot]; · mt_exact hSlot
  mt_intro %newSlot hNew
  mt_apply (bigSepRange_extract (Extra := Extra) 0 kvCap idx.val idx.isLt (P (kvSet t idx newSlot))).2
  mt_splitl [hNew]
  · have hNewEq : P (kvSet t idx newSlot) (0 + idx.val) =
        ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq newSlot := by
      simp [P, idx.isLt, kvSet]
    rw [hNewEq]; mt_exact hNew
  · mt_splitl [hPre]
    · mt_apply (bigSepRange_congr (lo := 0) (len := idx.val) (A := P t) (B := P (kvSet t idx newSlot)) fun j _ hj => by
        have hlt : j < kvCap := by have := idx.isLt; omega
        have hne : (⟨j, hlt⟩ : Fin kvCap) ≠ idx := fun h => by
          have hv : j = idx.val := congrArg Fin.val h; omega
        simp [P, hlt, kvSet, hne])
      mt_exact hPre
    · mt_apply (bigSepRange_congr (lo := 0 + idx.val + 1) (len := kvCap - idx.val - 1) (A := P t) (B := P (kvSet t idx newSlot)) fun j hj1 hj2 => by
        have hlt : j < kvCap := by have := idx.isLt; omega
        have hne : (⟨j, hlt⟩ : Fin kvCap) ≠ idx := fun h => by
          have hv : j = idx.val := congrArg Fin.val h; omega
        simp [P, hlt, kvSet, hne])
      mt_exact hPost

/-- Read-only focus of slot `idx` of `ptsToKv base dq t`. -/
public theorem ptsToKv_focus (base : BitVec 64) (dq : DFrac) (t : KvTable) (idx : Fin kvCap) :
    ptsToKv (Extra := Extra) base dq t ⊢
      iprop(ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq (t idx) ∗
            (ptsToKvSlot (base + BitVec.ofNat 64 (24 * idx.val)) dq (t idx) -∗
              ptsToKv base dq t)) := by
  mt_start as hKv
  mt_apply (entails_cut (ptsToKv_focus_update base dq t idx))
  mt_splitl [hKv]; (focus mt_exact hKv); mt_intro ⟨hSlot, hPut⟩
  mt_splitl [hSlot]; · mt_exact hSlot
  mt_intro hSlot'
  mt_specialize hPut with %(t idx) hSlot'
  have hEq : kvSet t idx (t idx) = t := funext fun j => by
    by_cases h : j = idx <;> simp [kvSet, h]
  rw [hEq] at *
  mt_exact hPut

/-- Split `g_keys` (`16384 * 8` zero bytes) into `bigSepRange 0 n (fun i => ptsTo64 (base + 8*i) (.own 1) 0#64)`
    plus the unused tail. -/
public theorem ptsToBytes_rep8_to_bigSepRange (base : BitVec 64) (m : Nat) (hcap : 8 * m ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) base (.own 1) (List.replicate (8 * m) 0#8) ⊢
      bigSepRange 0 m (fun i => ptsTo64 (base + BitVec.ofNat 64 (8 * i)) (.own 1) 0#64) := by
  have haux : ∀ (k lo : Nat) (addr : BitVec 64), 8 * k ≤ 2 ^ 64 →
      ptsToBytes (Extra := Extra) addr (.own 1) (List.replicate (8 * k) 0#8) ⊢
        bigSepRange lo k (fun i => ptsTo64 (addr + BitVec.ofNat 64 (8 * (i - lo))) (.own 1) 0#64) := by
    intro k
    induction k with
    | zero =>
      intro lo addr _
      simp only [Nat.mul_zero, List.replicate_zero, bigSepRange_zero]
      mt_start as _; mt_frame
    | succ k ih =>
      intro lo addr hcap
      have hlen : (List.replicate (8 * (k + 1)) (0#8 : BitVec 8)).length = 8 * (k + 1) := by simp
      have hsp := (ptsToBytes_split_at (Extra := Extra) addr (.own 1)
        (List.replicate (8 * (k + 1)) 0#8) 8 (by rw [hlen]; omega) (by rw [hlen]; omega)).1
      have htk : (List.replicate (8 * (k + 1)) (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by
        rw [List.take_replicate, Nat.min_eq_left (by omega)]
      have hdr : (List.replicate (8 * (k + 1)) (0#8 : BitVec 8)).drop 8 = List.replicate (8 * k) 0#8 := by
        rw [List.drop_replicate, show 8 * (k + 1) - 8 = 8 * k by omega]
      rw [htk, hdr] at hsp
      simp only [bigSepRange_succ]
      mt_start as hB
      mt_apply (entails_cut hsp); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨hHead, hTail⟩
      mt_splitl [hHead]
      · rw [show addr + BitVec.ofNat 64 (8 * (lo - lo)) = addr by simp]
        mt_apply (entails_of_eq (ptsTo64_zero_of_ptsToBytes_replicate8 addr (.own 1))); mt_exact hHead
      · mt_apply (entails_cut (ih (lo + 1) (addr + 8#64) (by omega)))
        mt_splitl [hTail]; (focus mt_exact hTail); mt_intro hRest
        have hCongr : ∀ (r lo' : Nat) (A B : Nat → MtIPropFor Extra),
            (∀ j, lo' ≤ j → j < lo' + r → A j = B j) →
            bigSepRange lo' r A ⊢ bigSepRange lo' r B := by
          intro r
          induction r with
          | zero => intro _ _ _ _; simp [bigSepRange_zero]
          | succ r ihr =>
            intro lo' A B h
            simp only [bigSepRange_succ]
            rw [h lo' (Nat.le_refl _) (by omega)]
            exact BI.sep_mono .rfl (ihr (lo' + 1) A B fun j h1 h2 => h j (by omega) (by omega))
        mt_apply (hCongr k (lo + 1)
          (fun i => ptsTo64 (addr + 8#64 + BitVec.ofNat 64 (8 * (i - (lo + 1)))) (.own 1) 0#64)
          (fun i => ptsTo64 (addr + BitVec.ofNat 64 (8 * (i - lo))) (.own 1) 0#64)
          fun j hj _ => by
            have haddr : addr + 8#64 + BitVec.ofNat 64 (8 * (j - (lo + 1))) =
                addr + BitVec.ofNat 64 (8 * (j - lo)) := by
              have hsub : 8 * (j - lo) = 8 + 8 * (j - (lo + 1)) := by omega
              rw [hsub, BitVec.ofNat_add, BitVec.add_assoc]
            rw [haddr])
        mt_exact hRest
  simpa using haux m 0 base hcap

/-- Split `g_args` (`64` zero bytes = 4 pairs of `uint64_t`) into `bigSepRange 0 4`. -/
public theorem ptsToBytes_gArgs_split (base : BitVec 64) :
    ptsToBytes (Extra := Extra) base (.own 1) (List.replicate 64 0#8) ⊢
      bigSepRange 0 4 (fun w =>
        iprop(ptsTo64 (base + BitVec.ofNat 64 (16 * w)) (.own 1) 0#64 ∗
              ptsTo64 (base + BitVec.ofNat 64 (16 * w) + 8#64) (.own 1) 0#64)) := by
  have h8 := ptsToBytes_rep8_to_bigSepRange (Extra := Extra) base 8 (by decide)
  simp only [bigSepRange_succ, bigSepRange_zero] at h8 ⊢
  refine h8.trans ?_
  mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, ⟨h6, ⟨h7, _⟩⟩⟩⟩⟩⟩⟩⟩
  rw [show base + BitVec.ofNat 64 (16 * 0) = base + BitVec.ofNat 64 (8 * 0) by bv_omega,
      show base + BitVec.ofNat 64 (8 * 0) + 8#64 = base + BitVec.ofNat 64 (8 * 1) by bv_omega,
      show base + BitVec.ofNat 64 (16 * 1) = base + BitVec.ofNat 64 (8 * 2) by bv_omega,
      show base + BitVec.ofNat 64 (8 * 2) + 8#64 = base + BitVec.ofNat 64 (8 * 3) by bv_omega,
      show base + BitVec.ofNat 64 (16 * 2) = base + BitVec.ofNat 64 (8 * 4) by bv_omega,
      show base + BitVec.ofNat 64 (8 * 4) + 8#64 = base + BitVec.ofNat 64 (8 * 5) by bv_omega,
      show base + BitVec.ofNat 64 (16 * 3) = base + BitVec.ofNat 64 (8 * 6) by bv_omega,
      show base + BitVec.ofNat 64 (8 * 6) + 8#64 = base + BitVec.ofNat 64 (8 * 7) by bv_omega]
  mt_frame

/-- Split `g_stacks` (`32768` zero bytes = 4 × 8192-byte worker stacks) into `bigSepRange 0 4`. -/
public theorem ptsToBytes_gStacks_split (base : BitVec 64) :
    ptsToBytes (Extra := Extra) base (.own 1) (List.replicate 32768 0#8) ⊢
      bigSepRange 0 4 (fun w =>
        ptsToBytes (base + BitVec.ofNat 64 (8192 * w)) (.own 1) (List.replicate 8192 0#8)) := by
  have h1 := (ptsToBytes_split_at (Extra := Extra) base (.own 1) (List.replicate 32768 0#8) 8192
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)).1
  have h2 := (ptsToBytes_split_at (Extra := Extra) (base + 8192#64) (.own 1) (List.replicate 24576 0#8) 8192
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)).1
  have h3 := (ptsToBytes_split_at (Extra := Extra) (base + 16384#64) (.own 1) (List.replicate 16384 0#8) 8192
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)).1
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega), show 32768 - 8192 = 24576 by omega] at h1
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega), show 24576 - 8192 = 16384 by omega] at h2
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega), show 16384 - 8192 = 8192 by omega] at h3
  rw [show base + 8192#64 + 8192#64 = base + 16384#64 by bv_omega] at h2
  rw [show base + 16384#64 + 8192#64 = base + 24576#64 by bv_omega] at h3
  have ha0 : base + BitVec.ofNat 64 (8192 * 0) = base := by bv_omega
  have ha1 : base + BitVec.ofNat 64 (8192 * 1) = base + 8192#64 := by bv_omega
  have ha2 : base + BitVec.ofNat 64 (8192 * 2) = base + 16384#64 := by bv_omega
  have ha3 : base + BitVec.ofNat 64 (8192 * 3) = base + 24576#64 := by bv_omega
  mt_start as hB
  mt_apply (entails_cut h1); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨hS0, hR1⟩
  mt_apply (entails_cut h2); mt_splitl [hR1]; (focus mt_exact hR1); mt_intro ⟨hS1, hR2⟩
  mt_apply (entails_cut h3); mt_splitl [hR2]; (focus mt_exact hR2); mt_intro ⟨hS2, hS3⟩
  simp only [bigSepRange_succ, bigSepRange_zero]
  rw [ha0, ha1, ha2, ha3]
  mt_splitl [hS0]; · mt_exact hS0
  mt_splitl [hS1]; · mt_exact hS1
  mt_splitl [hS2]; · mt_exact hS2
  mt_splitl [hS3]; · mt_exact hS3
  mt_frame

/-- Split `80`-byte main stack frame into 10 `ptsTo64` slots (`[sp1 + 0 .. sp1 + 72]`). -/
public theorem ptsToBytes80_to_slots (sp1 : BitVec 64) (bs : List (BitVec 8)) (h80 : bs.length = 80) :
    ptsToBytes (Extra := Extra) sp1 (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64,
        ptsTo64 sp1 (.own 1) v0 ∗ ptsTo64 (sp1 + 8#64) (.own 1) v1 ∗
        ptsTo64 (sp1 + 16#64) (.own 1) v2 ∗ ptsTo64 (sp1 + 24#64) (.own 1) v3 ∗
        ptsTo64 (sp1 + 32#64) (.own 1) v4 ∗ ptsTo64 (sp1 + 40#64) (.own 1) v5 ∗
        ptsTo64 (sp1 + 48#64) (.own 1) v6 ∗ ptsTo64 (sp1 + 56#64) (.own 1) v7 ∗
        ptsTo64 (sp1 + 64#64) (.own 1) v8 ∗ ptsTo64 (sp1 + 72#64) (.own 1) v9) := by
  have h1 := ptsToBytes_split_ptsTo64 (Extra := Extra) sp1 (.own 1) bs (by omega) (by omega)
  have h2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 8#64) (.own 1) (bs.drop 8) (by simp; omega) (by simp; omega)
  have h3 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 16#64) (.own 1) (bs.drop 16) (by simp; omega) (by simp; omega)
  have h4 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 24#64) (.own 1) (bs.drop 24) (by simp; omega) (by simp; omega)
  have h5 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 32#64) (.own 1) (bs.drop 32) (by simp; omega) (by simp; omega)
  have h6 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 40#64) (.own 1) (bs.drop 40) (by simp; omega) (by simp; omega)
  have h7 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 48#64) (.own 1) (bs.drop 48) (by simp; omega) (by simp; omega)
  have h8 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 56#64) (.own 1) (bs.drop 56) (by simp; omega) (by simp; omega)
  have h9 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 64#64) (.own 1) (bs.drop 64) (by simp; omega) (by simp; omega)
  have h10 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 72#64) (.own 1) (bs.drop 72) (by simp; omega) (by simp; omega)
  simp only [List.drop_drop] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [show sp1 + 8#64 + 8#64 = sp1 + 16#64 by bv_omega] at h2
  rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega] at h3
  rw [show sp1 + 24#64 + 8#64 = sp1 + 32#64 by bv_omega] at h4
  rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega] at h5
  rw [show sp1 + 40#64 + 8#64 = sp1 + 48#64 by bv_omega] at h6
  rw [show sp1 + 48#64 + 8#64 = sp1 + 56#64 by bv_omega] at h7
  rw [show sp1 + 56#64 + 8#64 = sp1 + 64#64 by bv_omega] at h8
  rw [show sp1 + 64#64 + 8#64 = sp1 + 72#64 by bv_omega] at h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  mt_start as ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, ⟨p6, ⟨p7, ⟨p8, ⟨p9, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0), (Arm64.word64OfBytesLE (bs.drop 8) 0),
    (Arm64.word64OfBytesLE (bs.drop 16) 0), (Arm64.word64OfBytesLE (bs.drop 24) 0),
    (Arm64.word64OfBytesLE (bs.drop 32) 0), (Arm64.word64OfBytesLE (bs.drop 40) 0),
    (Arm64.word64OfBytesLE (bs.drop 48) 0), (Arm64.word64OfBytesLE (bs.drop 56) 0),
    (Arm64.word64OfBytesLE (bs.drop 64) 0), (Arm64.word64OfBytesLE (bs.drop 72) 0)
  mt_frame

/-- Carve `48`-byte worker stack frame (`[sp0 - 0x30 .. sp0)`) from an 8192-byte worker stack. -/
public theorem workerStack_carve48 (stackTop : BitVec 64) (bs : List (BitVec 8))
    (h8192 : bs.length = 8192) :
    ptsToBytes (Extra := Extra) (stackTop - 8192#64) (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 : BitVec 64,
        ptsTo64 (stackTop - 0x30#64) (.own 1) v0 ∗ ptsTo64 (stackTop - 0x30#64 + 8#64) (.own 1) v1 ∗
        ptsTo64 (stackTop - 0x30#64 + 16#64) (.own 1) v2 ∗ ptsTo64 (stackTop - 0x30#64 + 24#64) (.own 1) v3 ∗
        ptsTo64 (stackTop - 0x30#64 + 32#64) (.own 1) v4 ∗ ptsTo64 (stackTop - 0x30#64 + 40#64) (.own 1) v5) := by
  let sp1 := stackTop - 0x30#64
  have hsp := (ptsToBytes_split_at (Extra := Extra) (stackTop - 8192#64) (.own 1) bs 8144
    (by omega) (by omega)).1
  have haddr : stackTop - 8192#64 + BitVec.ofNat 64 8144 = sp1 := by dsimp only [sp1]; bv_omega
  rw [haddr] at hsp
  let topBs := bs.drop 8144
  have htopLen : topBs.length = 48 := by simp [topBs, h8192]
  have h1 := ptsToBytes_split_ptsTo64 (Extra := Extra) sp1 (.own 1) topBs (by omega) (by omega)
  have h2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 8#64) (.own 1) (topBs.drop 8) (by simp [htopLen]) (by simp [htopLen])
  have h3 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 16#64) (.own 1) (topBs.drop 16) (by simp [htopLen]) (by simp [htopLen])
  have h4 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 24#64) (.own 1) (topBs.drop 24) (by simp [htopLen]) (by simp [htopLen])
  have h5 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 32#64) (.own 1) (topBs.drop 32) (by simp [htopLen]) (by simp [htopLen])
  have h6 := ptsToBytes_split_ptsTo64 (Extra := Extra) (sp1 + 40#64) (.own 1) (topBs.drop 40) (by simp [htopLen]) (by simp [htopLen])
  simp only [List.drop_drop] at h2 h3 h4 h5 h6
  rw [show sp1 + 8#64 + 8#64 = sp1 + 16#64 by bv_omega] at h2
  rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega] at h3
  rw [show sp1 + 24#64 + 8#64 = sp1 + 32#64 by bv_omega] at h4
  rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega] at h5
  refine hsp.trans ?_
  change iprop(ptsToBytes _ _ _ ∗ ptsToBytes sp1 (.own 1) topBs) ⊢ _
  rw [h1, h2, h3, h4, h5, h6]
  mt_start as ⟨_, ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, _⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE topBs 0), (Arm64.word64OfBytesLE (topBs.drop 8) 0),
    (Arm64.word64OfBytesLE (topBs.drop 16) 0), (Arm64.word64OfBytesLE (topBs.drop 24) 0),
    (Arm64.word64OfBytesLE (topBs.drop 32) 0), (Arm64.word64OfBytesLE (topBs.drop 40) 0)
  mt_frame

end MemPreds

/-! ## 3. Ghost-State Protocol (`MutexKvExtra`, `kvMutexInv`, `kvFinInv`) -/

/-- Camera stack for `mutex_kv`: standard `MtStdExtra` cameras (`GhostVarUR Nat`,
    `AuthSetUR Nat`, `ExclTokUR`) plus `GhostVarUR (List Nat)` coupling the mutex
    and quiescence invariants on the exact remaining-index list `rem`. -/
public abbrev MutexKvExtra : Nat → Iris.GFunctor :=
  consExtra (GhostVarUR Nat)
    (consExtra (AuthSetUR Nat)
      (consExtra ExclTokUR
        (consExtra (GhostVarUR (List Nat)) emptyExtra)))

@[ext] public structure KvGhostHandle where
  remList : GName  -- GhostVarUR (List Nat): exact list of not-yet-inserted indices
  remSet  : GName  -- AuthSetUR Nat: exclusive token per not-yet-inserted index
  doneSet : GName  -- AuthSetUR Nat: exclusive token per inserted index (returned via WaitGroup)
  claim   : GName  -- ExclTokUR: one-shot claim token held by `c_main`

/-- Lock-protected invariant owned by `g_kv_mu` (`rt.Mutex N_kv_mu gKvMuAddr ...`). -/
public def kvMutexInv (γ : KvGhostHandle) (keys : List (BitVec 64)) (n : Nat) :
    MtIPropFor MutexKvExtra :=
  iprop(∃ rem : List Nat,
    ⌜rem.Nodup ∧ (∀ x ∈ rem, x < n)⌝ ∗
    ghostVar γ.remList (.own (Qp.half 1)) rem ∗
    setAuth γ.remSet (fun x => x ∈ rem) ∗
    (if rem = [] then emp
     else ∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n rem t⌝))

/-- Timeless quiescence invariant body enabling `c_main` to reclaim exclusive `ptsToKv`
    after `mt_wg_wait(&g_wg)` without re-locking the opaque `rt.Mutex`. -/
public def kvFinBody (γ : KvGhostHandle) (keys : List (BitVec 64)) (n : Nat) :
    MtIPropFor MutexKvExtra :=
  iprop(∃ rem : List Nat,
    ⌜∀ x ∈ rem, x < n⌝ ∗
    ghostVar γ.remList (.own (Qp.half 1)) rem ∗
    setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem) ∗
    (if rem = [] then
       (∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
       exclTok γ.claim
     else emp))

public instance instTimelessKvFinBody (γ : KvGhostHandle) (keys : List (BitVec 64)) (n : Nat) :
    Timeless (kvFinBody γ keys n) := by
  unfold kvFinBody
  refine @Iris.BI.exists_timeless _ _ _ _ fun rem => ?_
  haveI : Timeless (iprop(⌜∀ x ∈ rem, x < n⌝) : MtIPropFor MutexKvExtra) := Iris.BI.pure_timeless _
  haveI : Timeless (ghostVar (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) rem) :=
    instTimelessGhostVar _ _ _
  haveI : Timeless (setAuth (Extra := MutexKvExtra) γ.doneSet (fun x => x < n ∧ x ∉ rem)) :=
    instTimelessSetAuth _ _
  haveI : Timeless (if rem = [] then
      (iprop((∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
        exclTok γ.claim) : MtIPropFor MutexKvExtra)
    else iprop(emp)) := by
    split
    · haveI : Timeless (iprop(∃ t : KvTable, ptsToKv (Extra := MutexKvExtra) gKvAddr (.own 1) t ∗
          ⌜KvTableMatches keys n [] t⌝) : MtIPropFor MutexKvExtra) :=
        @Iris.BI.exists_timeless _ _ _ _ fun t =>
          @Iris.BI.sep_timeless _ _ _ _ (instTimelessPtsToKv _ _ _) (Iris.BI.pure_timeless _)
      haveI : Timeless (exclTok (Extra := MutexKvExtra) γ.claim) := instTimelessExclTok _
      exact @Iris.BI.or_timeless _ _ _ _ ‹_› ‹_›
    · infer_instance
  exact @Iris.BI.sep_timeless _ _ _ _ ‹_›
    (@Iris.BI.sep_timeless _ _ _ _ ‹_› (@Iris.BI.sep_timeless _ _ _ _ ‹_› ‹_›))

public def kvFinInv (N : AtomSep.MtIris.Namespace) (γ : KvGhostHandle) (keys : List (BitVec 64)) (n : Nat) :
    MtIPropFor MutexKvExtra :=
  AtomSep.MtIris.inv N.mask (kvFinBody γ keys n)

public instance instPersistentKvFinInv (N : AtomSep.MtIris.Namespace) (γ : KvGhostHandle)
    (keys : List (BitVec 64)) (n : Nat) : Persistent (kvFinInv N γ keys n) := by
  unfold kvFinInv; infer_instance

/-- Per-worker WaitGroup postcondition returning its `g_keys` slice + `doneSet` tokens. -/
public def kvWgPost (γ : KvGhostHandle) (keys : List (BitVec 64)) (n workers : Nat)
    (w : Fin workers) : MtIPropFor MutexKvExtra :=
  bigSepRange (kvStart n workers w.val) (kvStop n workers w.val - kvStart n workers w.val)
    (fun i => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) (keys.getD i 0#64) ∗
                    setElem γ.doneSet i))

public theorem kvWgPost_def (γ : KvGhostHandle) (keys : List (BitVec 64)) (n workers : Nat)
    (w : Fin workers) :
    kvWgPost γ keys n workers w =
      bigSepRange (kvStart n workers w.val) (kvStop n workers w.val - kvStart n workers w.val)
        (fun i => iprop(ptsTo64 (gKeysAddr + BitVec.ofNat 64 (8 * i)) (.own 1) (keys.getD i 0#64) ∗
                        setElem γ.doneSet i)) := by rfl

private theorem setAuth_insert_range (γ : GName) (n : Nat) :
    setAuth (Extra := MutexKvExtra) (α := Nat) γ (fun _ => False) ⊢
      |==> iprop(setAuth γ (fun x => x < n) ∗ bigSepRange 0 n (setElem γ)) := by
  induction n with
  | zero =>
    have hEq : (fun _ : Nat => False) = (fun x : Nat => x < 0) := funext fun x => propext (by simp)
    rw [hEq, bigSepRange_zero]
    mt_start as hA; mt_modintro; mt_frame
  | succ m ih =>
    mt_start as hA
    mt_apply (entails_cut ih); mt_splitl [hA]; (focus mt_exact hA); mt_intro hU
    mt_mod hU as hU'; mt_cases hU' as ⟨hAuth, hRng⟩
    mt_apply (entails_cut (setAuth_insert (Extra := MutexKvExtra) (α := Nat) γ (S := fun x => x < m) (k := m) (by omega)))
    mt_splitl [hAuth]; (focus mt_exact hAuth); mt_intro hU2
    mt_mod hU2 as hU2'; mt_cases hU2' as ⟨hAuth', hElem⟩
    have hEq : (fun x : Nat => x < m ∨ x = m) = (fun x : Nat => x < m + 1) :=
      funext fun x => propext (by omega)
    rw [hEq] at *
    mt_modintro
    mt_splitl [hAuth']; · mt_exact hAuth'
    mt_apply (bigSepRange_snoc (Extra := MutexKvExtra) 0 m (setElem γ)).2
    simp only [Nat.zero_add]; mt_frame

private theorem ghostVar_split_half (γ : GName) (v : List Nat) :
    ghostVar (Extra := MutexKvExtra) γ (.own 1) v ⊢
      iprop(ghostVar γ (.own (Qp.half 1)) v ∗ ghostVar γ (.own (Qp.half 1)) v) := by
  have h1 : (DFrac.own 1 : DFrac) = DFrac.own (Qp.half 1) • DFrac.own (Qp.half 1) := by
    simp [Iris.ORA.op, DFrac.op, Qp.half_add_half]
  rw [h1]
  exact ghostVar_split γ (.own (Qp.half 1)) (.own (Qp.half 1)) v

/-- Allocate the `mutex_kv` ghost protocol from empty `g_kv` memory (when `0 < keys.length`). -/
public theorem kvGhost_alloc (N_fin : AtomSep.MtIris.Namespace) (E : CoPset)
    (keys : List (BitVec 64)) (hn : 0 < keys.length) :
    ptsToKv (Extra := MutexKvExtra) gKvAddr (.own 1) kvEmpty ⊢
      |={E}=> iprop(∃ γ : KvGhostHandle,
        kvFinInv N_fin γ keys keys.length ∗
        kvMutexInv γ keys keys.length ∗
        exclTok γ.claim ∗
        bigSepRange 0 keys.length (setElem γ.remSet)) := by
  let n := keys.length
  mt_start as hKv
  -- Allocate remList = List.range n
  mt_apply (entails_cut ((ghostVar_alloc (Extra := MutexKvExtra) (List.range n)).trans (bupd_to_fupd (E := E))))
  mt_splitl []; (focus mt_frame); mt_intro hU1; mt_mod hU1 as hU1'; mt_cases hU1' as ⟨%γL, hL⟩
  mt_apply (entails_cut (ghostVar_split_half γL (List.range n)))
  mt_splitl [hL]; (focus mt_exact hL)
  mt_intro ⟨hL1, hL2⟩
  -- Allocate remSet with 0..n-1
  mt_apply (entails_cut ((setAuth_alloc (Extra := MutexKvExtra) (α := Nat) (fun _ => False)).trans (bupd_to_fupd (E := E))))
  mt_splitl []; (focus mt_frame); mt_intro hU2; mt_mod hU2 as hU2'; mt_cases hU2' as ⟨%γR, hR0⟩
  mt_apply (entails_cut ((setAuth_insert_range γR n).trans (bupd_to_fupd (E := E))))
  mt_splitl [hR0]; (focus mt_exact hR0); mt_intro hU3; mt_mod hU3 as hU3'; mt_cases hU3' as ⟨hRAuth, hRElems⟩
  -- Allocate doneSet = ∅
  mt_apply (entails_cut ((setAuth_alloc (Extra := MutexKvExtra) (α := Nat) (fun _ => False)).trans (bupd_to_fupd (E := E))))
  mt_splitl []; (focus mt_frame); mt_intro hU4; mt_mod hU4 as hU4'; mt_cases hU4' as ⟨%γD, hDAuth⟩
  -- Allocate claim token
  mt_apply (entails_cut ((exclTok_alloc (Extra := MutexKvExtra)).trans (bupd_to_fupd (E := E))))
  mt_splitl []; (focus mt_frame); mt_intro hU5; mt_mod hU5 as hU5'; mt_cases hU5' as ⟨%γC, hClaim⟩
  let γ : KvGhostHandle := ⟨γL, γR, γD, γC⟩
  have hne : List.range n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hRAuthEq : setAuth (Extra := MutexKvExtra) γR (fun x => x < n) =
      setAuth γR (fun x => x ∈ List.range n) :=
    setAuth_congr γR fun x => by simp
  have hDAuthEq : setAuth (Extra := MutexKvExtra) γD (fun _ => False) =
      setAuth γD (fun x => x < n ∧ x ∉ List.range n) :=
    setAuth_congr γD fun x => by simp
  rw [hRAuthEq] at *
  rw [hDAuthEq] at *
  -- Allocate `kvFinInv`
  mt_apply (entails_cut (inv_alloc_ns_fupd (Extra := MutexKvExtra) N_fin E (kvFinBody γ keys n)))
  mt_splitl [hL2, hDAuth]
  · mt_modintro
    unfold kvFinBody
    mt_exists (List.range n)
    simp only [hne, ↓reduceIte]
    mt_splitl []; · mt_pure; intro x hx; exact List.mem_range.mp hx
    mt_frame
  mt_intro hU6; mt_mod hU6 as hFin0; mt_cases hFin0 as #hFin
  mt_modintro
  mt_exists γ
  mt_splitl []; · mt_exact hFin
  mt_splitl [hKv, hL1, hRAuth]
  · unfold kvMutexInv
    mt_exists (List.range n)
    simp only [hne, ↓reduceIte]
    mt_splitl []; · mt_pure; exact ⟨List.nodup_range, fun x hx => List.mem_range.mp hx⟩
    mt_splitl [hL1]; · mt_exact hL1
    mt_splitl [hRAuth]; · mt_exact hRAuth
    mt_exists kvEmpty
    mt_splitl [hKv]; · mt_exact hKv
    mt_pure; exact kvTableMatches_init keys
  · mt_frame

/-- Worker step ghost transition: given `kvMutexInv` + `setElem γ.remSet i` + `kvFinInv`,
    extracts `t` (with `kvDistinct t < kvCap` and `i ∈ rem`), and returns a view-shift
    that takes `t'` (from `kvInc t (keys[i]) = some t'`) to re-establish `kvMutexInv`
    (depositing `ptsToKv` into `kvFinInv` if `rem.erase i = []`) and mint `setElem γ.doneSet i`. -/
public theorem kvGhost_step_prepare {γ : KvGhostHandle} {keys : List (BitVec 64)} {n i : Nat} :
    iprop(kvMutexInv γ keys n ∗ setElem γ.remSet i) ⊢
      iprop(∃ (rem : List Nat) (t : KvTable),
        ⌜rem.Nodup ∧ (∀ x ∈ rem, x < n) ∧ i ∈ rem ∧ KvTableMatches keys n rem t⌝ ∗
        ghostVar γ.remList (.own (Qp.half 1)) rem ∗
        setAuth γ.remSet (fun x => x ∈ rem) ∗
        setElem γ.remSet i ∗
        ptsToKv gKvAddr (.own 1) t) := by
  unfold kvMutexInv
  mt_start as ⟨⟨%rem, ⟨%hPure, ⟨hL1, ⟨hRAuth, hBody⟩⟩⟩⟩, hRElem⟩
  obtain ⟨hnd, hlt⟩ := hPure
  mt_apply (pure_observe (setAuth_elem_mem (Extra := MutexKvExtra) γ.remSet (fun x => x ∈ rem) i))
  mt_splitl [hRAuth, hRElem]; (focus mt_frame); mt_intro %hmem ⟨hRAuth, hRElem⟩
  have hne : rem ≠ [] := fun h => by subst h; cases hmem
  have hBodyEq : (if rem = [] then (iprop(emp) : MtIPropFor MutexKvExtra)
      else iprop(∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n rem t⌝)) =
      iprop(∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n rem t⌝) :=
    ite_eq_right_iff.mpr fun h => absurd h hne
  mt_apply (entails_cut (entails_of_eq hBodyEq))
  mt_splitl [hBody]; (focus mt_exact hBody)
  mt_intro ⟨%t, ⟨hKv, %hm⟩⟩
  mt_exists rem, t
  mt_splitl []; · mt_pure; exact ⟨hnd, hlt, hmem, hm⟩
  mt_frame

public theorem kvGhost_step_commit {N_fin : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : KvGhostHandle} {keys : List (BitVec 64)} {n i : Nat} {rem : List Nat} {t t' : KvTable}
    (hsub : N_fin.mask ⊆ E) (hnd : rem.Nodup) (hlt : ∀ x ∈ rem, x < n) (hmem : i ∈ rem)
    (hm : KvTableMatches keys n rem t) (hinc : kvInc t (keys.getD i 0#64) = some t') :
    iprop(kvFinInv N_fin γ keys n ∗
          ghostVar γ.remList (.own (Qp.half 1)) rem ∗
          setAuth γ.remSet (fun x => x ∈ rem) ∗
          setElem γ.remSet i ∗
          ptsToKv gKvAddr (.own 1) t') ⊢
      |={E}=> iprop(kvMutexInv γ keys n ∗ setElem γ.doneSet i) := by
  have hi_lt : i < n := hlt i hmem
  obtain ⟨hm', _⟩ := kvTableMatches_step hnd hmem hm hinc
  let rem' := rem.erase i
  have hnd' : rem'.Nodup := hnd.erase i
  have hlt' : ∀ x ∈ rem', x < n := fun x hx => hlt x (List.mem_of_mem_erase hx)
  unfold kvFinInv
  mt_start as ⟨#hFin, ⟨hL1, ⟨hRAuth, ⟨hRElem, hKv'⟩⟩⟩⟩
  mt_inv hFin as hBody, hClose
  have hBodyDef : kvFinBody γ keys n ⊢
      iprop(∃ rem : List Nat,
        ⌜∀ x ∈ rem, x < n⌝ ∗
        ghostVar γ.remList (.own (Qp.half 1)) rem ∗
        setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem) ∗
        (if rem = [] then
           (∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
           exclTok γ.claim
         else emp)) := by unfold kvFinBody; exact .rfl
  mt_apply (entails_cut hBodyDef); mt_splitl [hBody]; (focus mt_exact hBody)
  mt_intro ⟨%rem2, ⟨%hlt2, ⟨hL2, ⟨hDAuth, hFinTail⟩⟩⟩⟩
  -- Agree `rem2 = rem`
  mt_apply (pure_observe (ghostVar_agree (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) (.own (Qp.half 1)) rem rem2))
  mt_splitl [hL1, hL2]; (focus mt_frame); mt_intro %heq ⟨hL1, hL2⟩
  subst heq
  -- Update `γ.remList` to `rem'`
  have hComb : iprop(ghostVar (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) rem ∗
      ghostVar γ.remList (.own (Qp.half 1)) rem) ⊢ ghostVar γ.remList (.own 1) rem := by
    rw [← ghostVar_op]; simp [Iris.ORA.op, DFrac.op, Qp.half_add_half]
  mt_apply (entails_cut hComb); mt_splitl [hL1, hL2]; (focus mt_frame); mt_intro hLFull
  mt_apply (entails_cut ((ghostVar_update (Extra := MutexKvExtra) γ.remList rem rem').trans (bupd_to_fupd (E := E \ N_fin.mask))))
  mt_splitl [hLFull]; (focus mt_exact hLFull); mt_intro hU1; mt_mod hU1 as hLFull'
  mt_apply (entails_cut (ghostVar_split_half γ.remList rem'))
  mt_splitl [hLFull']; (focus mt_exact hLFull')
  mt_intro ⟨hL1', hL2'⟩
  -- Delete `i` from `γ.remSet`
  mt_apply (entails_cut ((setAuth_delete (Extra := MutexKvExtra) γ.remSet (fun x => x ∈ rem) i).trans
    (bupd_to_fupd (E := E \ N_fin.mask))))
  mt_splitl [hRAuth, hRElem]; (focus mt_frame); mt_intro hU2; mt_mod hU2 as hRAuth'
  have hREq : setAuth (Extra := MutexKvExtra) γ.remSet (fun x => x ∈ rem ∧ x ≠ i) =
      setAuth γ.remSet (fun x => x ∈ rem') :=
    setAuth_congr γ.remSet fun x => by
      dsimp only [rem']
      by_cases hxi : x = i
      · subst hxi
        have hnot : x ∉ rem.erase x := hnd.not_mem_erase
        simp [hnot]
      · simp [List.mem_erase_of_ne hxi, hxi]
  rw [hREq] at *
  -- Insert `i` into `γ.doneSet`
  mt_apply (entails_cut ((setAuth_insert (Extra := MutexKvExtra) (α := Nat) γ.doneSet
    (S := fun x => x < n ∧ x ∉ rem) (k := i) (fun h => h.2 hmem)).trans
    (bupd_to_fupd (E := E \ N_fin.mask))))
  mt_splitl [hDAuth]; (focus mt_exact hDAuth); mt_intro hU3; mt_mod hU3 as hU3'; mt_cases hU3' as ⟨hDAuth', hDElem⟩
  have hDEq : setAuth (Extra := MutexKvExtra) γ.doneSet (fun x => (x < n ∧ x ∉ rem) ∨ x = i) =
      setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem') :=
    setAuth_congr γ.doneSet fun x => by
      dsimp only [rem']
      by_cases hxi : x = i
      · subst hxi
        have hnot : x ∉ rem.erase x := hnd.not_mem_erase
        simp [hi_lt, hnot]
      · simp [List.mem_erase_of_ne hxi, hxi]
  rw [hDEq] at *
  -- Close `kvFinInv` (depositing `ptsToKv` iff `rem' = []`) and re-pack `kvMutexInv`
  by_cases hrem' : rem' = []
  · have hPackFin : iprop(ghostVar (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) rem' ∗
        setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem') ∗ ptsToKv gKvAddr (.own 1) t') ⊢ kvFinBody γ keys n := by
      unfold kvFinBody
      mt_start as ⟨hL, ⟨hD, hKv⟩⟩
      mt_exists rem'
      simp only [hrem', ↓reduceIte]
      mt_splitl []; · mt_pure; exact hrem' ▸ hlt'
      mt_splitl [hL]; · mt_exact hL
      mt_splitl [hD]; · mt_exact hD
      mt_apply BI.or_intro_l
      mt_exists t'
      mt_splitl [hKv]; · mt_exact hKv
      mt_pure; exact hrem' ▸ hm'
    mt_apply (entails_cut hPackFin); mt_splitl [hL2', hDAuth', hKv']; (focus mt_frame); mt_intro hBody'
    mt_specialize hClose with hBody'
    mt_mod hClose as hCl'
    mt_modintro
    mt_splitl [hL1', hRAuth']
    · unfold kvMutexInv
      mt_exists rem'
      simp only [hrem', ↓reduceIte]
      mt_splitl []; · mt_pure; exact ⟨hrem' ▸ hnd', hrem' ▸ hlt'⟩
      mt_frame
    · mt_exact hDElem
  · have hPackFin : iprop(ghostVar (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) rem' ∗
        setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem')) ⊢ kvFinBody γ keys n := by
      unfold kvFinBody
      mt_start as ⟨hL, hD⟩
      mt_exists rem'
      simp only [hrem', ↓reduceIte]
      mt_splitl []; · mt_pure; exact hlt'
      mt_frame
    mt_apply (entails_cut hPackFin); mt_splitl [hL2', hDAuth']; (focus mt_frame); mt_intro hBody'
    mt_specialize hClose with hBody'
    mt_mod hClose as hCl'
    mt_modintro
    mt_splitl [hL1', hRAuth', hKv']
    · unfold kvMutexInv
      mt_exists rem'
      simp only [hrem', ↓reduceIte]
      mt_splitl []; · mt_pure; exact ⟨hnd', hlt'⟩
      mt_splitl [hL1']; · mt_exact hL1'
      mt_splitl [hRAuth']; · mt_exact hRAuth'
      mt_exists t'
      mt_splitl [hKv']; · mt_exact hKv'
      mt_pure; exact hm'
    · mt_exact hDElem

/-- After `mt_wg_wait(&g_wg)`, `c_main` combines `bigSepRange 0 n (setElem γ.doneSet)`
    and `exclTok γ.claim` to reclaim exclusive `ptsToKv gKvAddr (.own 1) t` with full
    post-insertion properties from `kvFinInv`. -/
public theorem kvGhost_extract {N_fin : AtomSep.MtIris.Namespace} {E : CoPset}
    {γ : KvGhostHandle} {keys : List (BitVec 64)} {n : Nat}
    (hsub : N_fin.mask ⊆ E) :
    iprop(kvFinInv N_fin γ keys n ∗ exclTok γ.claim ∗ bigSepRange 0 n (setElem γ.doneSet)) ⊢
      |={E}=> iprop(∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) := by
  unfold kvFinInv
  mt_start as ⟨#hFin, ⟨hClaim, hDone⟩⟩
  mt_inv hFin as hBody, hClose
  have hBodyDef : kvFinBody γ keys n ⊢
      iprop(∃ rem : List Nat,
        ⌜∀ x ∈ rem, x < n⌝ ∗
        ghostVar γ.remList (.own (Qp.half 1)) rem ∗
        setAuth γ.doneSet (fun x => x < n ∧ x ∉ rem) ∗
        (if rem = [] then
           (∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
           exclTok γ.claim
         else emp)) := by unfold kvFinBody; exact .rfl
  mt_apply (entails_cut hBodyDef); mt_splitl [hBody]; (focus mt_exact hBody)
  mt_intro ⟨%rem, ⟨%hlt, ⟨hL2, ⟨hDAuth, hTail⟩⟩⟩⟩
  cases rem with
  | cons j js =>
    have hj_lt : j < n := hlt j List.mem_cons_self
    have hZero : (0 : Nat) + j = j := Nat.zero_add j
    have hExt := (bigSepRange_extract (Extra := MutexKvExtra) 0 n j hj_lt (setElem γ.doneSet)).1
    rw [hZero] at hExt
    mt_apply (entails_cut hExt)
    mt_splitl [hDone]; (focus mt_exact hDone)
    mt_intro ⟨hElemJ, _⟩
    mt_apply (pure_observe (setAuth_elem_mem (Extra := MutexKvExtra) γ.doneSet (fun x => x < n ∧ x ∉ j :: js) j))
    mt_splitl [hDAuth, hElemJ]; (focus mt_frame)
    mt_intro %hcontra _
    exact False.elim (hcontra.2 List.mem_cons_self)
  | nil =>
    have hTailEq : (if ([] : List Nat) = [] then
          (iprop((∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
            exclTok γ.claim) : MtIPropFor MutexKvExtra)
        else iprop(emp)) =
        iprop((∃ t : KvTable, ptsToKv gKvAddr (.own 1) t ∗ ⌜KvTableMatches keys n [] t⌝) ∨
          exclTok γ.claim) := rfl
    mt_apply (entails_cut (entails_of_eq hTailEq))
    mt_splitl [hTail]; (focus mt_exact hTail)
    mt_intro hTail'
    mt_cases hTail' as (hLeft | hClaim2)
    · mt_cases hLeft as ⟨%t, ⟨hKv, %hm⟩⟩
      have hPackFin : iprop(ghostVar (Extra := MutexKvExtra) γ.remList (.own (Qp.half 1)) ([] : List Nat) ∗
          setAuth γ.doneSet (fun x => x < n ∧ x ∉ ([] : List Nat)) ∗ exclTok γ.claim) ⊢ kvFinBody γ keys n := by
        unfold kvFinBody
        mt_start as ⟨hL, ⟨hD, hCl⟩⟩
        mt_exists ([] : List Nat)
        simp only [↓reduceIte]
        mt_splitl []; · mt_pure; exact hlt
        mt_splitl [hL]; · mt_exact hL
        mt_splitl [hD]; · mt_exact hD
        mt_apply BI.or_intro_r; mt_exact hCl
      mt_apply (entails_cut hPackFin); mt_splitl [hL2, hDAuth, hClaim]; (focus mt_frame); mt_intro hBody'
      mt_specialize hClose with hBody'
      mt_mod hClose as hCl'
      mt_modintro
      mt_exists t
      mt_splitl [hKv]; · mt_exact hKv
      mt_pure; exact hm
    · mt_apply (pure_observe (exclTok_exclusive (Extra := MutexKvExtra) γ.claim))
      mt_splitl [hClaim, hClaim2]; (focus mt_frame)
      mt_intro %hFalse _
      exact False.elim hFalse

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
