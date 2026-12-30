/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16

import CaseStudies.Hashbrown.Generated.X86.HbInsertCerts
import CaseStudies.Hashbrown.Proofs.X86.Probe16
import CaseStudies.Hashbrown.Proofs.X86.Simd
import CaseStudies.Hashbrown.Proofs.X86.Erase16
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Machine-Code Proof of `hashbrown_insert` (x86-64 SSE2 16-Byte Groups)

Proves `hbInsert_fnSpecAt` directly over the kernel-verified `hashbrown_insertCert`
(`HbInsertCerts`):
- Block 0 / Block 17: computes `fxHash k`, checks `growthLeft == 0`, and invokes
  `RawTable::reserve_rehash(mapPtr, 1, _, 1)` when `growthLeft == 0` so the table is guaranteed
  non-empty with `0 < growthLeft`.
- Blocks 1..12: runs the 16-byte SSE2 quadratic probe loop (`h2Tag` match + 16-bit `tzcnt`/`blsr`
  inner loop + first empty/deleted slot tracking via `pmovmskb`).
- Block 13: overwrites an existing key's value in place and returns `(1, oldVal)`.
- Blocks 14, 18, 15: inserts a new key-value pair into the recorded empty/deleted slot (or, for
  small tables `buckets ∈ {4, 8}` where a padding lane wrapped onto a full slot, rescans group `0`
  in Block 18), decrements `growthLeft` iff the slot was `.empty`, writes primary and mirror control
  bytes, increments `items`, stores `(k, v)`, and returns `(0, _)`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbInsertCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Pure List, `SwissTableInv16`, & Budget Helpers -/

private theorem wpOps_pure_step {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {op : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P : Prop_}
    (h : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest
      (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) op (envGetList env args) :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.pure op args :: rest) env k) := by
  rw [wpOps, wpOp_pure_erased_eq]; exact h

private theorem evalRmwVal_add_w64 (a b : BitVec 64) :
    evalRmwVal .add .w64 (.int .w64 a) (.int .w64 b) = .int .w64 (a + b) := rfl

private theorem evalRmwVal_sub_w64 (a b : BitVec 64) :
    evalRmwVal .sub .w64 (.int .w64 a) (.int .w64 b) = .int .w64 (a - b) := rfl

private theorem sepExists3_dep {α β γ : Type} {P : X86.SepProp} {Q : α → β → γ → Prop}
    {R : α → β → γ → X86.SepProp} (a : α) (b : β) (c : γ)
    (hQ : Q a b c) (hR : P ⊢ R a b c) :
    P ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ⌜Q x y z⌝ ∗ R x y z := by
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ a)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ c)
  exact X86.pure_sepConj_intro_left hQ hR

private theorem u64_add_one_toNat {x : BitVec 64} (hLt : x.toNat + 1 < 2 ^ 30) :
    (x + 1#64).toNat = x.toNat + 1 := by
  have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem u64_sub_nat_toNat {x : BitVec 64} {d : Nat} (hd : d ≤ x.toNat) (hd64 : d < 2 ^ 64) :
    (x - BitVec.ofNat 64 d).toNat = x.toNat - d := by
  have hLt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hEq : 2 ^ 64 - d + x.toNat = (x.toNat - d) + 2 ^ 64 := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem countP_set_replace {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length) (x : α),
      (xs.set i x).countP p + (if p xs[i] then 1 else 0) =
      xs.countP p + (if p x then 1 else 0)
  | [], _, hi, _ => by simp at hi
  | a :: rest, 0, _, x => by simp [List.countP_cons]; omega
  | a :: rest, i + 1, hi, x => by
    have ih := countP_set_replace p rest i (by simp at hi; omega) x
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
    omega

private theorem assocLookup_cliMapErase_ne (k k' : BitVec 64) (hne : k' ≠ k) :
    ∀ (m : CliMap), assocLookup k' (cliMapErase k m) = assocLookup k' m
  | [] => rfl
  | (a, b) :: rest => by
    simp only [cliMapErase]
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte, assocLookup,
        beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      exact assocLookup_cliMapErase_ne a k' hne rest
    · simp only [beq_eq_false_iff_ne.mpr hak, Bool.false_eq_true, ↓reduceIte, assocLookup]
      by_cases hak' : a = k'
      · subst hak'; simp
      · simp only [beq_eq_false_iff_ne.mpr hak', Bool.false_eq_true, ↓reduceIte]
        exact assocLookup_cliMapErase_ne k k' hne rest

private theorem assocLookup_cliMapErase_eq (k : BitVec 64) :
    ∀ (m : CliMap), assocLookup k (cliMapErase k m) = none
  | [] => rfl
  | (a, b) :: rest => by
    simp only [cliMapErase]
    by_cases hak : a = k
    · subst hak; simp [assocLookup_cliMapErase_eq a rest]
    · simp only [beq_eq_false_iff_ne.mpr hak, Bool.false_eq_true, ↓reduceIte, assocLookup]
      exact assocLookup_cliMapErase_eq k rest

private theorem nodup_cliMapErase (k : BitVec 64) :
    ∀ {m : CliMap}, (m.map Prod.fst).Nodup → ((cliMapErase k m).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (a, b) :: rest, hNd => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [cliMapErase]
    by_cases hak : a = k
    · subst hak; simp only [beq_self_eq_true, ↓reduceIte]; exact nodup_cliMapErase a hNd.2
    · simp only [beq_eq_false_iff_ne.mpr hak, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_cliMapErase k hNd.2⟩
      intro hMem
      rw [List.mem_map] at hMem
      obtain ⟨⟨k', v'⟩, hIn, hEq⟩ := hMem
      dsimp only at hEq; subst k'
      have hSub : ∀ (l : CliMap), (a, v') ∈ cliMapErase k l → a ∈ l.map Prod.fst := by
        intro l
        induction l with
        | nil => simp [cliMapErase]
        | cons hd tl ih =>
          rcases hd with ⟨x, y⟩
          simp only [cliMapErase]
          split
          · intro hm; exact List.mem_cons_of_mem _ (ih hm)
          · intro hm
            rcases List.mem_cons.mp hm with heq | htl
            · cases heq; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih htl)
      exact hNd.1 (hSub rest hIn)

private theorem cliMapErase_length_of_lookup_some {k v : BitVec 64} :
    ∀ {m : CliMap}, (m.map Prod.fst).Nodup → assocLookup k m = some v →
      (cliMapErase k m).length + 1 = m.length
  | [], _, h => by simp [assocLookup] at h
  | (a, b) :: rest, hNd, h => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    simp only [assocLookup] at h
    by_cases hak : a = k
    · subst hak
      simp only [cliMapErase, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hSame : ∀ (l : CliMap), a ∉ l.map Prod.fst → cliMapErase a l = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons hd tl ih =>
          rcases hd with ⟨x, y⟩
          simp only [List.map_cons, List.mem_cons, not_or]
          rintro ⟨hne, htl⟩
          simp [cliMapErase, beq_eq_false_iff_ne.mpr (Ne.symm hne), ih htl]
      rw [hSame rest hNd.1]
    · simp only [beq_eq_false_iff_ne.mpr hak, Bool.false_eq_true, ↓reduceIte] at h
      simp only [cliMapErase, beq_eq_false_iff_ne.mpr hak, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have ih := cliMapErase_length_of_lookup_some hNd.2 h
      omega

private theorem assocLookup_cliMapInsert (k v k' : BitVec 64) (m : CliMap) :
    assocLookup k' (cliMapInsert k v m) = if k' = k then some v else assocLookup k' m := by
  simp only [cliMapInsert, assocLookup]
  by_cases h : k' = k
  · subst h; simp
  · simp only [beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_eq_true, ↓reduceIte, h]
    exact assocLookup_cliMapErase_ne k k' h m

private theorem nodup_cliMapInsert (k v : BitVec 64) {m : CliMap}
    (hNd : (m.map Prod.fst).Nodup) : ((cliMapInsert k v m).map Prod.fst).Nodup := by
  simp only [cliMapInsert, List.map_cons, List.nodup_cons]
  refine ⟨?_, nodup_cliMapErase k hNd⟩
  intro hMem
  rw [List.mem_map] at hMem
  obtain ⟨⟨k', v'⟩, hIn, hEq⟩ := hMem
  dsimp only at hEq; subst k'
  have hNotIn : ∀ (l : CliMap), (k, v') ∉ cliMapErase k l := by
    intro l
    induction l with
    | nil => simp [cliMapErase]
    | cons hd tl ih =>
      rcases hd with ⟨x, y⟩
      simp only [cliMapErase]
      by_cases hxk : x = k
      · subst hxk; simp [ih]
      · simp only [beq_eq_false_iff_ne.mpr hxk, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Prod.mk.injEq, not_or]
        exact ⟨fun h => hxk h.1.symm, ih⟩
  exact hNotIn m hIn

private theorem SwissTableInv16_overwrite {entries : List Pure.BucketEntry}
    {gr it idx : Nat} {k oldV v : BitVec 64}
    (hInv : SwissTableInv16 entries gr it) (hIdx : idx < entries.length)
    (hAt : entries[idx] = .full k oldV) :
    SwissTableInv16 (entries.set idx (.full k v)) gr it := by
  rcases hInv with ⟨rfl, _, _⟩ | ⟨kPow, hk2, hk30, hLen, hIt, hCap, hNd, hProbe⟩
  · simp at hIdx
  have hMapCtrl : (entries.set idx (.full k v)).map Pure.BucketEntry.ctrlByte =
      entries.map Pure.BucketEntry.ctrlByte := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map]
    by_cases hEq : i = idx
    · subst hEq; rw [List.getElem_set_self, hAt]; rfl
    · rw [List.getElem_set_ne (Ne.symm hEq)]
  have hGL : ∀ p l, groupLaneByte16 (entries.set idx (.full k v)) p l =
      groupLaneByte16 entries p l := by
    intro p l
    unfold groupLaneByte16
    simp only [List.length_set]
    split
    · rfl
    · by_cases hEq : (p + l) % entries.length = idx
      · rw [hEq, List.getElem?_set_self hIdx, List.getElem?_eq_getElem hIdx, hAt]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hEq)]
  have hCntFull : (entries.set idx (.full k v)).countP Pure.BucketEntry.isFull =
      entries.countP Pure.BucketEntry.isFull := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries idx hIdx (.full k v)
    simp only [hAt, Pure.BucketEntry.isFull, ↓reduceIte] at h; omega
  have hCntDel : (entries.set idx (.full k v)).countP Pure.BucketEntry.isDeleted =
      entries.countP Pure.BucketEntry.isDeleted := by
    have h := countP_set_replace Pure.BucketEntry.isDeleted entries idx hIdx (.full k v)
    simp only [hAt, Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at h; omega
  have hFmEq : (entries.set idx (.full k v)).filterMap Pure.BucketEntry.key? =
      entries.filterMap Pure.BucketEntry.key? := by
    have hGen : ∀ (xs : List Pure.BucketEntry) (i : Nat) (hi : i < xs.length),
        xs[i] = .full k oldV →
        (xs.set i (.full k v)).filterMap Pure.BucketEntry.key? =
        xs.filterMap Pure.BucketEntry.key? := by
      intro xs; induction xs with
      | nil => intro _ hi; simp at hi
      | cons a rest ih =>
        intro i hi ha
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at ha; subst ha
          simp [Pure.BucketEntry.key?]
        | succ i' =>
          simp only [List.getElem_cons_succ] at ha
          simp only [List.set_cons_succ, List.filterMap_cons, ih i' (by simp at hi; omega) ha]
    exact hGen entries idx hIdx hAt
  refine Or.inr ⟨kPow, hk2, hk30, by simp [hLen], by omega, by omega, by rw [hFmEq]; exact hNd, ?_⟩
  intro j key' val' hGet
  by_cases hji : j = idx
  · subst j
    rw [List.getElem?_set_self hIdx] at hGet
    injection hGet with hEq; injection hEq with hkEq hvEq
    subst hkEq; subst hvEq
    obtain ⟨st, hSt, ln, hLn, hNoPad, hHit, hNoEmp⟩ :=
      hProbe idx k oldV (by rw [List.getElem?_eq_getElem hIdx, hAt])
    exact ⟨st, by simpa using hSt, ln, hLn, by simpa using hNoPad, by simpa using hHit,
      fun s hs l hl hE => hNoEmp s hs l hl (by rw [← hGL]; simpa using hE)⟩
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hGet
    obtain ⟨st, hSt, ln, hLn, hNoPad, hHit, hNoEmp⟩ := hProbe j key' val' hGet
    exact ⟨st, by simpa using hSt, ln, hLn, by simpa using hNoPad, by simpa using hHit,
      fun s hs l hl hE => hNoEmp s hs l hl (by rw [← hGL]; simpa using hE)⟩

private theorem RefinesAssocMap_overwrite {entries : List Pure.BucketEntry} {m : CliMap}
    {idx : Nat} {k oldV v : BitVec 64}
    (hNdEnt : (entries.filterMap Pure.BucketEntry.key?).Nodup)
    (hRef : Pure.RefinesAssocMap entries m)
    (hIdx : idx < entries.length) (hAt : entries[idx] = .full k oldV) :
    Pure.RefinesAssocMap (entries.set idx (.full k v)) (cliMapInsert k v m) := by
  have hLookupOld : assocLookup k m = some oldV :=
    lookup16_hit_sound hRef (by rw [List.getElem?_eq_getElem hIdx, hAt])
  have hCntFull : (entries.set idx (.full k v)).countP Pure.BucketEntry.isFull =
      entries.countP Pure.BucketEntry.isFull := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries idx hIdx (.full k v)
    simp only [hAt, Pure.BucketEntry.isFull, ↓reduceIte] at h; omega
  have hLenIns : (cliMapInsert k v m).length = m.length := by
    simp only [cliMapInsert, List.length_cons]
    exact cliMapErase_length_of_lookup_some hRef.1 hLookupOld
  refine ⟨nodup_cliMapInsert k v hRef.1, by rw [hCntFull, hLenIns]; exact hRef.2.1, ?_⟩
  intro k' v'
  rw [assocLookup_cliMapInsert]
  by_cases hkEq : k' = k
  · subst hkEq
    simp only [↓reduceIte, Option.some.injEq]
    constructor
    · intro hv; subst hv
      exact ⟨idx, by rw [List.getElem?_set_self hIdx]⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem?_set_self hIdx] at hj
        injection hj with hEq; cases hEq; rfl
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
        have hEqIdx := unique_full_idx_of_nodup hNdEnt hj
          (by rw [List.getElem?_eq_getElem hIdx, hAt])
        exact False.elim (hji hEqIdx)
  · simp only [hkEq, ↓reduceIte]
    rw [hRef.2.2 k' v']
    constructor
    · rintro ⟨j, hj⟩
      have hji : j ≠ idx := by
        intro hEq; subst hEq
        rw [List.getElem?_eq_getElem hIdx, hAt] at hj
        injection hj with hEq'; injection hEq' with hkk _; exact hkEq hkk.symm
      exact ⟨j, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem?_set_self hIdx] at hj
        injection hj with hEq'; injection hEq' with hkk _; exact False.elim (hkEq hkk.symm)
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
        exact ⟨j, hj⟩

private theorem SwissTableInv16_insert_slot {entries : List Pure.BucketEntry}
    {gr it newIdx step lane : Nat} {k v : BitVec 64}
    (hInv : SwissTableInv16 entries gr it)
    (hGrPos : 0 < gr)
    (hFresh : ∀ (j : Nat) v', entries[j]? ≠ some (.full k v'))
    (hIdxLt : newIdx < entries.length)
    (hSlot : entries[newIdx] = .empty ∨ entries[newIdx] = .deleted)
    (hProbeNew : entries.length < 16 ∨
      (step < entries.length ∧ lane < 16 ∧
        (probeGroupPos16 (Pure.fxHash k) entries.length step + lane) % entries.length = newIdx ∧
        ∀ s < step, ∀ l < 16,
          groupLaneByte16 entries (probeGroupPos16 (Pure.fxHash k) entries.length s) l ≠ Pure.TAG_EMPTY)) :
    let gr' := if entries[newIdx] = .empty then gr - 1 else gr
    SwissTableInv16 (entries.set newIdx (.full k v)) gr' (it + 1) := by
  rcases hInv with ⟨rfl, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hIt, hCap, hNodup, hProbe⟩
  · simp at hIdxLt
  have hCntFull : (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isFull =
      entries.countP Pure.BucketEntry.isFull + 1 := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries newIdx hIdxLt (.full k v)
    rcases hSlot with hE | hD
    · simp only [hE, Pure.BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at h; omega
    · simp only [hD, Pure.BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at h; omega
  have hCntDel : (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isDeleted +
      (if entries[newIdx] = .deleted then 1 else 0) =
      entries.countP Pure.BucketEntry.isDeleted := by
    have h := countP_set_replace Pure.BucketEntry.isDeleted entries newIdx hIdxLt (.full k v)
    rcases hSlot with hE | hD
    · simp only [hE, Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hne : (Pure.BucketEntry.empty = Pure.BucketEntry.deleted) = False := by simp
      simp only [hne, ↓reduceIte]; omega
    · simp only [hD, Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
  have hDelPosOfDel : entries[newIdx] = .deleted → 1 ≤ entries.countP Pure.BucketEntry.isDeleted := by
    intro hD
    have h := countP_set_replace Pure.BucketEntry.isDeleted entries newIdx hIdxLt (.full k v)
    simp only [hD, Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hKeyFresh : k ∉ entries.filterMap Pure.BucketEntry.key? := by
    intro hMem
    rw [List.mem_filterMap] at hMem
    obtain ⟨e, heMem, heKey⟩ := hMem
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
    cases hE : entries[j] with
    | empty => simp [hE, Pure.BucketEntry.key?] at heKey
    | deleted => simp [hE, Pure.BucketEntry.key?] at heKey
    | full k' v' =>
      simp only [hE, Pure.BucketEntry.key?, Option.some.injEq] at heKey
      subst heKey
      exact hFresh j v' (by rw [List.getElem?_eq_getElem hjLt, hE])
  have hNodupNew : ((entries.set newIdx (.full k v)).filterMap Pure.BucketEntry.key?).Nodup := by
    have hGen : ∀ (xs : List Pure.BucketEntry) (i : Nat) (hi : i < xs.length),
        xs[i].key? = none → (xs.filterMap Pure.BucketEntry.key?).Nodup →
        k ∉ xs.filterMap Pure.BucketEntry.key? →
        ((xs.set i (.full k v)).filterMap Pure.BucketEntry.key?).Nodup := by
      intro xs; induction xs with
      | nil => intro _ hi; simp at hi
      | cons a rest ih =>
        intro i hi hNone hNd hFr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hNone
          simp only [List.filterMap_cons, hNone] at hNd hFr
          simp only [List.set_cons_zero, List.filterMap_cons, Pure.BucketEntry.key?]
          exact List.nodup_cons.mpr ⟨hFr, hNd⟩
        | succ i' =>
          simp only [List.getElem_cons_succ] at hNone
          simp only [List.set_cons_succ, List.filterMap_cons]
          simp only [List.filterMap_cons] at hNd hFr
          cases hka : Pure.BucketEntry.key? a with
          | none =>
            simp only [hka] at hNd hFr ⊢
            exact ih i' (by simp at hi; omega) hNone hNd hFr
          | some k0 =>
            simp only [hka, List.nodup_cons, List.mem_cons, not_or] at hNd hFr ⊢
            refine ⟨?_, ih i' (by simp at hi; omega) hNone hNd.2 hFr.2⟩
            intro hMem
            rw [List.mem_filterMap] at hMem
            obtain ⟨e, heMem, heKey⟩ := hMem
            obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
            by_cases hji : j = i'
            · subst hji
              rw [List.getElem_set_self (by simp at hi; omega)] at heKey
              simp only [Pure.BucketEntry.key?, Option.some.injEq] at heKey
              exact hFr.1 heKey
            · rw [List.getElem_set_ne (Ne.symm hji)] at heKey
              apply hNd.1
              rw [List.mem_filterMap]
              exact ⟨rest[j]'(by simp at hjLt; exact hjLt), List.getElem_mem _, heKey⟩
    refine hGen entries newIdx hIdxLt ?_ hNodup hKeyFresh
    rcases hSlot with hE | hD
    · simp [hE, Pure.BucketEntry.key?]
    · simp [hD, Pure.BucketEntry.key?]
  have hNoNewEmpty : ∀ p l,
      groupLaneByte16 (entries.set newIdx (.full k v)) p l = Pure.TAG_EMPTY →
      groupLaneByte16 entries p l = Pure.TAG_EMPTY := by
    intro p l hEmp'
    unfold groupLaneByte16 at hEmp' ⊢
    simp only [List.length_set] at hEmp'
    split at hEmp'
    · rename_i hPad; simp [hPad]
    · rename_i hNotPad
      simp only [hNotPad, ↓reduceIte]
      by_cases hEq : (p + l) % entries.length = newIdx
      · rw [hEq, List.getElem?_set_self hIdxLt] at hEmp'
        simp only [Option.map_some, Option.getD_some, Pure.BucketEntry.ctrlByte] at hEmp'
        exact False.elim (h2Tag_ne_empty k hEmp')
      · rwa [List.getElem?_set_ne (Ne.symm hEq)] at hEmp'
  have hCapNew : (it + 1) + (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isDeleted +
      (if entries[newIdx] = .empty then gr - 1 else gr) = fullCapacity (2 ^ kPow) := by
    rcases hSlot with hE | hD
    · have hne : (entries[newIdx] = .deleted) = False := by rw [hE]; simp
      simp only [hE, ↓reduceIte]
      simp only [hne, ↓reduceIte] at hCntDel
      omega
    · have hne : (entries[newIdx] = .empty) = False := by rw [hD]; simp
      have hDelPos := hDelPosOfDel hD
      simp only [hne, ↓reduceIte]
      simp only [hD, ↓reduceIte] at hCntDel
      omega
  refine Or.inr ⟨kPow, hk2, hk30, by simp [hLenK], by omega, hCapNew, hNodupNew, ?_⟩
  intro j k' v' hGet'
  by_cases hji : j = newIdx
  · subst j
    rw [List.getElem?_set_self hIdxLt] at hGet'
    injection hGet' with hEq; injection hEq with hkEq hvEq
    subst hkEq; subst hvEq
    by_cases hSmall : entries.length < 16
    · have hPosB : 0 < entries.length := by omega
      let g0 := probeGroupPos16 (Pure.fxHash k) entries.length 0
      have hg0Lt : g0 < entries.length := probeGroupPos16_lt (Pure.fxHash k) hPosB 0
      have hDiv16 : entries.length ∣ 16 := by
        have hCases := pow2_ge_four_cases hk2
        rw [← hLenK] at hCases
        rcases hCases with h4 | h8 | h16
        · rw [h4]; decide
        · rw [h8]; decide
        · omega
      by_cases hLe : g0 ≤ newIdx
      · refine ⟨0, by simp [hPosB], newIdx - g0, by omega, ?_, ?_, fun _ hs => by omega⟩
        · simp only [List.length_set, isPadLane16]; omega
        · simp only [List.length_set]
          rw [show g0 + (newIdx - g0) = newIdx by omega, Nat.mod_eq_of_lt hIdxLt]
      · refine ⟨0, by simp [hPosB], 16 + newIdx - g0, by omega, ?_, ?_, fun _ hs => by omega⟩
        · simp only [List.length_set, isPadLane16]; omega
        · simp only [List.length_set]
          rw [show g0 + (16 + newIdx - g0) = newIdx + 16 by omega]
          obtain ⟨q, hq⟩ := hDiv16
          rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIdxLt]
    · rcases hProbeNew with hSm | ⟨hStLt, hLn16, hHit, hNoEmp⟩
      · exact False.elim (hSmall hSm)
      · refine ⟨step, by simpa using hStLt, lane, hLn16, ?_, by simpa using hHit,
          fun s hs l hl hE => hNoEmp s hs l hl (hNoNewEmpty _ _ (by simpa using hE))⟩
        simp only [List.length_set, isPadLane16]; omega
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hGet'
    obtain ⟨st, hStLt, ln, hLn16, hNoPad, hHit, hNoEmp⟩ := hProbe j k' v' hGet'
    exact ⟨st, by simpa using hStLt, ln, hLn16, by simpa using hNoPad, by simpa using hHit,
      fun s hs l hl hE => hNoEmp s hs l hl (hNoNewEmpty _ _ (by simpa using hE))⟩

private theorem RefinesAssocMap_insert_fresh {entries : List Pure.BucketEntry} {m : CliMap}
    {newIdx : Nat} {k v : BitVec 64}
    (hRef : Pure.RefinesAssocMap entries m)
    (hMiss : assocLookup k m = none)
    (hIdx : newIdx < entries.length)
    (hSlot : entries[newIdx] = .empty ∨ entries[newIdx] = .deleted) :
    Pure.RefinesAssocMap (entries.set newIdx (.full k v)) (cliMapInsert k v m) := by
  have hCntFull : (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isFull =
      entries.countP Pure.BucketEntry.isFull + 1 := by
    have h := countP_set_replace Pure.BucketEntry.isFull entries newIdx hIdx (.full k v)
    rcases hSlot with hE | hD
    · simp only [hE, Pure.BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at h; omega
    · simp only [hD, Pure.BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at h; omega
  have hEraseEq : cliMapErase k m = m := cliMapErase_of_lookup_none hMiss
  have hLenIns : (cliMapInsert k v m).length = m.length + 1 := by
    simp [cliMapInsert, hEraseEq]
  refine ⟨nodup_cliMapInsert k v hRef.1, by rw [hCntFull, hLenIns, hRef.2.1], ?_⟩
  intro k' v'
  rw [assocLookup_cliMapInsert]
  by_cases hkEq : k' = k
  · subst hkEq
    simp only [↓reduceIte, Option.some.injEq]
    constructor
    · intro hv; subst hv
      exact ⟨newIdx, by rw [List.getElem?_set_self hIdx]⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = newIdx
      · subst hji
        rw [List.getElem?_set_self hIdx] at hj
        injection hj with hEq; cases hEq; rfl
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
        have hSome := (hRef.2.2 k' v').mpr ⟨j, hj⟩
        rw [hMiss] at hSome; cases hSome
  · simp only [hkEq, ↓reduceIte]
    rw [hRef.2.2 k' v']
    constructor
    · rintro ⟨j, hj⟩
      have hji : j ≠ newIdx := by
        intro hEq; subst hEq
        rw [List.getElem?_eq_getElem hIdx] at hj
        rcases hSlot with hE | hD
        · simp [hE] at hj
        · simp [hD] at hj
      exact ⟨j, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hj⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = newIdx
      · subst hji
        rw [List.getElem?_set_self hIdx] at hj
        injection hj with hEq'; injection hEq' with hkk _; exact False.elim (hkEq hkk.symm)
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
        exact ⟨j, hj⟩

private theorem reserveRehashNextBuckets_eq_double {entries : List Pure.BucketEntry}
    {gr it : Nat} (hInv : SwissTableInv16 entries gr it) (hNe : entries ≠ [])
    (hLenLe29 : entries.length ≤ 2 ^ 29)
    (hResize : reserveRehashWillResize entries = true) :
    Pure.fullCapacity entries.length / 2 < entries.countP Pure.BucketEntry.isFull + 1 ∧
      reserveRehashNextBuckets entries = 2 * entries.length := by
  rcases hInv with ⟨rfl, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hIt, hCap, _, _⟩
  · exact False.elim (hNe rfl)
  have hEmptyF : entries.isEmpty = false := by
    cases entries with
    | nil => exact False.elim (hNe rfl)
    | cons _ _ => rfl
  simp only [reserveRehashWillResize, hEmptyF, Bool.false_or, decide_eq_true_eq] at hResize
  refine ⟨hResize, ?_⟩
  simp only [reserveRehashNextBuckets, hEmptyF, Bool.false_eq_true, ↓reduceIte,
    show ¬(entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2) by omega]
  have hMaxEq : max (fullCapacity entries.length + 1) (entries.countP Pure.BucketEntry.isFull + 1) =
      fullCapacity entries.length + 1 := by
    rw [hLenK]; omega
  rw [hMaxEq, hLenK, fullCapacity_pow2_eq hk2]
  by_cases h2 : kPow = 2
  · subst h2; decide
  · by_cases h3 : kPow = 3
    · subst h3; decide
    · have h4 : 4 ≤ kPow := by omega
      simp only [h2, ↓reduceIte]
      have hkLe29 : kPow ≤ 29 := Classical.byContradiction fun hGt => by
        have h30 : kPow = 30 := by omega
        subst h30
        rw [hLenK] at hLenLe29
        have h29lt30 : 2 ^ 29 < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hGe15 : 15 ≤ 7 * 2 ^ (kPow - 3) + 1 := by
        have : 2 ≤ 2 ^ (kPow - 3) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hLe7_27 : 7 * 2 ^ (kPow - 3) + 1 ≤ 7 * 2 ^ 27 := by
        have : 2 ^ (kPow - 3) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
        have h26 : 2 ^ 26 < 2 ^ 27 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h27 : 2 ^ 27 = 2 * 2 ^ 26 := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hPowSplit : 2 ^ kPow = 8 * 2 ^ (kPow - 3) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hDiv7 : (8 * (7 * 2 ^ (kPow - 3) + 1)) / 7 = 8 * 2 ^ (kPow - 3) + 1 := by
        have : 8 * (7 * 2 ^ (kPow - 3) + 1) = 7 * (8 * 2 ^ (kPow - 3) + 1) + 1 := by omega
        omega
      obtain ⟨kNew, _, _, hCapEq, _, hLo, hHi⟩ := capacityToBuckets_large_pow2 hGe15 hLe7_27
      rw [hDiv7, ← hPowSplit, Nat.add_sub_cancel] at hLo hHi
      have hKNew : kNew = kPow + 1 := Classical.byContradiction fun hNeK => by
        by_cases hLt : kNew ≤ kPow
        · have : 2 ^ kNew ≤ 2 ^ kPow := Nat.pow_le_pow_right (by omega) hLt
          omega
        · have hGe : kPow + 1 ≤ kNew - 1 := by omega
          have : 2 ^ (kPow + 1) ≤ 2 ^ (kNew - 1) := Nat.pow_le_pow_right (by omega) hGe
          have hP : 2 ^ (kPow + 1) = 2 * 2 ^ kPow := by rw [Nat.pow_succ, Nat.mul_comm]
          have hPos : 0 < 2 ^ kPow := Nat.pow_pos (by omega)
          omega
      rw [hCapEq, hKNew, Nat.pow_succ, Nat.mul_comm]

private theorem reserveRehashPostLiveUsed_eq (M : HbAllocModel)
    {entries entries₁ : List Pure.BucketEntry} {netBudget liveUsed : Nat}
    (hLen : entries₁.length = reserveRehashNextBuckets entries)
    (hNe₁ : entries₁ ≠ [])
    (hLiveLe : M.liveCost entries ≤ liveUsed)
    (hUsedLe : liveUsed ≤ netBudget)
    (hBud : reserveRehashWillResize entries = true →
      liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets entries)) ≤ netBudget) :
    reserveRehashPostLiveUsed M entries liveUsed =
      liveUsed - M.liveCost entries + M.liveCost entries₁ ∧
    liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget := by
  have hEmpty₁ : entries₁.isEmpty = false := by
    cases entries₁ with
    | nil => exact False.elim (hNe₁ rfl)
    | cons _ _ => rfl
  simp only [reserveRehashPostLiveUsed, HbAllocModel.liveCost, hEmpty₁, Bool.false_eq_true, ↓reduceIte, hLen]
  by_cases hR : reserveRehashWillResize entries = true
  · simp only [hR, ↓reduceIte]
    have hLe := hBud hR
    have : M.liveCost entries =
        if entries.isEmpty then 0 else M.cost (tableAllocBytes16 entries.length) := rfl
    constructor <;> omega
  · have hRF : reserveRehashWillResize entries = false := by
      cases h : reserveRehashWillResize entries
      · rfl
      · exact False.elim (hR h)
    have hNotEmpty : entries.isEmpty = false := by
      cases h : entries.isEmpty
      · rfl
      · simp [reserveRehashWillResize, h] at hRF
    have hEqLen : reserveRehashNextBuckets entries = entries.length := by
      simp only [reserveRehashWillResize, hNotEmpty, Bool.false_or, decide_eq_false_iff_not,
        Nat.not_lt] at hRF
      simp only [reserveRehashNextBuckets, hNotEmpty, Bool.false_eq_true, ↓reduceIte, hRF]
    simp only [hRF, Bool.false_eq_true, ↓reduceIte, hNotEmpty, hEqLen]
    have hLc : M.liveCost entries = M.cost (tableAllocBytes16 entries.length) := by
      simp [HbAllocModel.liveCost, hNotEmpty]
    constructor <;> omega

/-! ## 2. `hashbrown_insert` Machine-Code Proof -/

private abbrev hbInsertFn : V4Fn := hashbrown_insertCert.toMidFn.fn

private def hbInsertEnvCtx (pl : LinkPlacement) (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : ProofLib.X86.V4.X86EnvCtx :=
  { symAddr := fun sid => if sid = 1 then pl.symAddr reserveRehashSym else 0#64
    calls := fun sid ccId spec =>
      sid = 1 ∧ ccId = ccSysv6 ∧ spec = reserveRehashOneV4Spec M mapPtr entries m netBudget liveUsed sc
    callsInd := fun _ _ _ => False }

private theorem insert_envCtx_ext_ok
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pl : LinkPlacement} {M : HbAllocModel} {mapPtr : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CliMap} {netBudget liveUsed : Nat} {sc : Bool}
    {tls : Option (BitVec 64)}
    (hCode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRRDef : pl.isUndefWeakTarget (.sym reserveRehashSym false) = false)
    (hRRSpec : FnSpecAt runCfg (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneFnSpec M mapPtr entries m netBudget liveUsed sc 2560 tls)) :
    X86AtomEnvExtOk runCfg .erased tls ctx pl
      (hbInsertEnvCtx pl M mapPtr entries m netBudget liveUsed sc)
      (fun sid => if sid = 1 then 2560 else 0)
      hashbrown_insertCert := by
  refine
    { codeLoaded := hCode
      noExtern := hNoExt
      calleeAddrs := fun c hc => by
        simp only [hashbrown_insertCert, List.mem_singleton] at hc
        subst hc
        refine ⟨hRRDef, ?_⟩
        have hZ : BitVec.ofInt 64 ((-4 : Int) + (((346 : Nat) : Int) - ((342 : Nat) : Int))) = 0#64 := by decide
        change pl.symAddr reserveRehashSym =
          pl.targetBase (.sym reserveRehashSym false) + BitVec.ofInt 64 ((-4 : Int) + (((346 : Nat) : Int) - ((342 : Nat) : Int)))
        rw [hZ, BitVec.add_zero]; rfl
      calleeSound := fun c hc cc' spec hLk hCall => by
        simp only [hashbrown_insertCert, List.mem_singleton] at hc
        subst hc
        rcases hCall with ⟨_, _, rfl⟩
        rw [lookup_cert_sysv6Cc] at hLk; cases hLk
        exact hRRSpec
      calleeGotSlots := fun c hc hGot => by
        simp only [hashbrown_insertCert, List.mem_singleton] at hc
        subst hc; simp at hGot
      calleeStacks := fun c hc => by
        simp only [hashbrown_insertCert, List.mem_singleton] at hc
        subst hc; decide
      dataRefAddrs := fun d hd => by simp [hashbrown_insertCert] at hd
      dataRefGotSlots := fun d hd => by simp [hashbrown_insertCert] at hd
      callIndSound := fun h => by simp [hashbrown_insertCert] at h
      switchTables := fun sw hsw => by simp [hashbrown_insertCert] at hsw }

private theorem bucketSlotAddr_insert_key (ctrl : BitVec 64) {idx : Nat} (hIdx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx :=
  bucketSlotAddr_x86_key ctrl hIdx

private theorem bucketSlotAddr_insert_val (ctrl : BitVec 64) {idx : Nat} (hIdx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 = bucketSlotAddr ctrl idx + 8#64 :=
  bucketSlotAddr_x86_val ctrl hIdx

private theorem bucketSlotAddr_neg_key (ctrl : BitVec 64) {idx : Nat} (hIdx : idx < 2 ^ 30) :
    (ctrl + (0#64 - (BitVec.ofNat 64 idx <<< 4))) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  rw [← bucketSlotAddr_x86_key ctrl hIdx]
  bv_omega

private theorem bucketSlotAddr_neg_val (ctrl : BitVec 64) {idx : Nat} (hIdx : idx < 2 ^ 30) :
    (ctrl + (0#64 - (BitVec.ofNat 64 idx <<< 4))) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  rw [← bucketSlotAddr_x86_val ctrl hIdx]
  bv_omega

private theorem ctrl_mirror_write_addr (ctrl : BitVec 64) {kPow idx : Nat}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30) (hIdx : idx < 2 ^ kPow) :
    ctrl + (((BitVec.ofNat 64 idx + 0xfffffffffffffff0#64) &&& BitVec.ofNat 64 (2 ^ kPow - 1)) + 16#64) =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset16 (2 ^ kPow) idx) := by
  rw [prevGroupPos16_eq hk2 hk30 hIdx]
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  rw [h16, ← BitVec.ofNat_add]
  rfl

private theorem special_byte_and_one (e : Pure.BucketEntry)
    (hSlot : e = .empty ∨ e = .deleted) :
    (e.ctrlByte.zeroExtend 64 &&& 1#64).truncate 8 =
      if e = .empty then 1#8 else 0#8 := by
  rcases hSlot with rfl | rfl <;>
    simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY, Pure.TAG_DELETED]

private theorem evalCmpPred_sge_zero_w8 (b : BitVec 8) :
    evalCmpPred (L2.cmpPredInvert .slt) .w8 b 0#8 = !b.getLsbD 7 := by
  revert b; decide

local macro "norm_env" : tactic =>
  `(tactic| (dsimp only [envGet, Val.as64, Val.encodeLE, Val.asInt];
             simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD_some, ↓reduceDIte, W.bits]))

private theorem align16_eq_self {x : BitVec 64} (h : x.toNat % 16 = 0) :
    (x + 0#64) &&& 0xfffffffffffffff0#64 = x := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hi4 : i < 4
  · have hLow : ∀ j < 4, x.getLsbD j = false := by
      intro j hj
      have hDiv : (x.toNat / 2 ^ j) % 2 = 0 := by
        have hPow : 16 = 2 ^ j * 2 ^ (4 - j) := by revert j hj; decide
        have hQ : x.toNat = 16 * (x.toNat / 16) := by omega
        rw [hQ, hPow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
        have hEven : 2 ∣ 2 ^ (4 - j) := by revert j hj; decide
        obtain ⟨c, hc⟩ := hEven
        rw [hc, Nat.mul_assoc]; omega
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hDiv]; rfl
    rw [hLow i hi4, Bool.false_and]
  · have hMask : (0xfffffffffffffff0#64 : BitVec 64).getLsbD i = true := by
      revert i hi hi4; decide
    rw [hMask, Bool.and_true]

private theorem liveCost_set (M : HbAllocModel) {entries : List Pure.BucketEntry}
    (hNe : entries ≠ []) (idx : Nat) (e : Pure.BucketEntry) :
    M.liveCost (entries.set idx e) = M.liveCost entries := by
  have h1 : entries.isEmpty = false := by
    cases entries with
    | nil => exact False.elim (hNe rfl)
    | cons _ _ => rfl
  have h2 : (entries.set idx e).isEmpty = false := by
    cases entries with
    | nil => exact False.elim (hNe rfl)
    | cons _ _ => cases idx <;> rfl
  simp [HbAllocModel.liveCost, h1, h2]

private theorem trunc8_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  revert b; decide

private def hbInsertPost (M : HbAllocModel) (p key val : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : List Val → X86.SepProp := fun rets =>
  ∃ₛ tag prev : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry,
    ⌜rets = [.int .w64 tag, .int .w64 prev] ∧
      entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted ∧
      liveUsed - M.liveCost entries + M.liveCost entries' ≤ netBudget ∧
      match assocLookup key m with
      | none => tag = 0#64
      | some oldV => tag = 1#64 ∧ prev = oldV⌝ ∗
    U64MapOwn M.Block p entries' (cliMapInsert key val m) ∗
    M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries')
      (liveTableCount entries') sc

private def hbInsertPostB (M : HbAllocModel) (p key val : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (ab : AllocaId → BitVec 64) : List Val → X86.SepProp :=
  fun rets =>
    |==> (midAllocaRes x86V4Arch.logic hbInsertFn.allocas ab ∗
      hbInsertPost M p key val entries m netBudget liveUsed sc rets)

private def HbMapTableFacts (p : BitVec 64) (h₁ : RawMapHdr) (buckets : Nat) : Prop :=
  p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
  h₁.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
  h₁.ctrl - BitVec.ofNat 64 (16 * buckets) ≠ 0#64 ∧
  (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)).toNat % 16 = 0 ∧
  h₁.ctrl.toNat = (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)).toNat + 16 * buckets ∧
  (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)).toNat + tableAllocBytes16 buckets ≤ X86.X86_USER_VA_LIMIT.toNat ∧
  (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)).toNat + tableAllocBytes16 buckets ≤ 2 ^ 64

private def hbInsertProbeWitness (entries₁ : List Pure.BucketEntry) (hash : BitVec 64)
    (idx sIns lIns sBound : Nat) : Prop :=
  entries₁.length < 16 ∨
    (∃ (hIdx : idx < entries₁.length),
      (entries₁[idx]'hIdx = .empty ∨ entries₁[idx]'hIdx = .deleted) ∧
      sIns < sBound ∧ lIns < 16 ∧
      (probeGroupPos16 hash entries₁.length sIns + lIns) % entries₁.length = idx ∧
      ∀ s < sIns, ∀ l < 16,
        groupLaneByte16 entries₁ (probeGroupPos16 hash entries₁.length s) l ≠ Pure.TAG_EMPTY)

private def hbInsertSlotInv (entries₁ : List Pure.BucketEntry) (hash : BitVec 64)
    (step : Nat) (hasSlot : Bool) (firstSlot : Val) : Prop :=
  if hasSlot then
    ∃ (idx sIns lIns : Nat), idx < entries₁.length ∧
      firstSlot = .int .w64 (BitVec.ofNat 64 idx) ∧
      hbInsertProbeWitness entries₁ hash idx sIns lIns step
  else True

private theorem hbInsertSlotInv_init (entries₁ : List Pure.BucketEntry) (hash : BitVec 64)
    (step : Nat) (firstSlot : Val) :
    hbInsertSlotInv entries₁ hash step false firstSlot :=
  trivial

private theorem hbInsert_packAny
    {M : HbAllocModel} {p key val : BitVec 64} {m : CliMap}
    {h₁ : RawMapHdr} {buckets : Nat} {pool₁ : X86.SepProp}
    (hPosB : 0 < buckets)
    (hFacts : HbMapTableFacts p h₁ buckets)
    (gr' it' : BitVec 64) (entries' : List Pure.BucketEntry)
    (hLen' : entries'.length = buckets)
    (hInv' : SwissTableInv16 entries' gr'.toNat it'.toNat)
    (hRef' : Pure.RefinesAssocMap entries' (cliMapInsert key val m)) :
    M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)) (tableAllocBytes16 buckets) ∗ pool₁ ∗
      rawMapHdrOwn p .full { bucketMask := h₁.bucketMask, ctrl := h₁.ctrl, growthLeft := gr', items := it' } ∗
      TableBucketsOwn h₁.ctrl entries' ∗
      X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 buckets (entries'.map Pure.BucketEntry.ctrlByte)) ⊢
    U64MapOwn M.Block p entries' (cliMapInsert key val m) ∗ pool₁ := by
  rcases hFacts with ⟨hMapNe, hMapAlign, hMapBound, hMaskEq, hAlNe, hAlAlign, hCtrlNat, hAlVa, hAl64⟩
  have hNe' : entries'.isEmpty = false := by
    cases entries' with
    | nil => simp at hLen'; omega
    | cons _ _ => rfl
  let h' : RawMapHdr := { bucketMask := h₁.bucketMask, ctrl := h₁.ctrl, growthLeft := gr', items := it' }
  refine X86.Entails.trans ?_ (X86.sepConj_mono (X86.sepExists_intro _ h') X86.Entails.rfl)
  refine X86.Entails.trans ?_ (X86.sepConj_mono
    (X86.pure_sepConj_intro_left ⟨hMapNe, hMapAlign, hMapBound, hInv', hRef'⟩ X86.Entails.rfl)
    X86.Entails.rfl)
  simp only [TableBackingOwn, hNe', Bool.false_eq_true, ↓reduceIte, hLen']
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (rawMapHdrOwn p .full h' ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * buckets)) (tableAllocBytes16 buckets) ∗
        TableBucketsOwn h₁.ctrl entries' ∗
        X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 buckets (entries'.map Pure.BucketEntry.ctrlByte)))) ∗
    pool₁) ?_
  refine X86.sepConj_mono (X86.sepConj_mono X86.Entails.rfl ?_) X86.Entails.rfl
  exact X86.pure_sepConj_intro_left ⟨hMaskEq, hAlNe, hAlAlign, hCtrlNat, hAlVa, hAl64⟩ X86.Entails.rfl

private theorem hbInsert_blk13_step
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl key oldV val : BitVec 64} {entries₁ : List Pure.BucketEntry} {idx : Nat}
    {F : X86.SepProp}
    (hIdxLt : idx < entries₁.length)
    (hIdx30 : idx < 2 ^ 30)
    (hAt : entries₁[idx] = .full key oldV)
    (hRet : TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗ F ⊢
      retK [.int .w64 1#64, .int .w64 oldV]) :
    TableBucketsOwn ctrl entries₁ ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 13
        [.int .w64 val, .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4))] := by
  have hFocus := tableBucketsOwn_focus ctrl entries₁ hIdxLt
  rw [hAt] at hFocus
  have hSlotEq : BucketSlotOwn (bucketSlotAddr ctrl idx) (.full key oldV) =
      X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 key ++ AsmCore.leBytes64 oldV) := rfl
  rw [hSlotEq] at hFocus
  have hFocusK := X86.ptsTo_append (addr := bucketSlotAddr ctrl idx) (q := .full)
    (bs1 := AsmCore.leBytes64 key) (bs2 := AsmCore.leBytes64 oldV)
    (by simp [AsmCore.leBytes64])
  have hAddrVal : bucketSlotAddr ctrl idx + BitVec.ofNat 64 (AsmCore.leBytes64 key).length =
      bucketSlotAddr ctrl idx + 8#64 := by
    simp [AsmCore.leBytes64]
  rw [hAddrVal] at hFocusK
  refine X86.Entails.trans (X86.sepConj_mono hFocus X86.Entails.rfl) ?_
  rw [hFocusK, ← bucketSlotAddr_insert_val ctrl hIdx30]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo ((ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64) .full (AsmCore.leBytes64 oldV) ∗
    (X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 key) ∗
      (∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl idx) e' -∗ TableBucketsOwn ctrl (entries₁.set idx e')) ∗
      F)) ?_
  prog_steps_block
  prog_steps_block
  have hJoinK := (X86.ptsTo_append (addr := bucketSlotAddr ctrl idx) (q := .full)
    (bs1 := AsmCore.leBytes64 key) (bs2 := AsmCore.leBytes64 val)
    (by simp [AsmCore.leBytes64])).symm
  rw [hAddrVal, ← bucketSlotAddr_insert_val ctrl hIdx30] at hJoinK
  have hWand := X86.sepForall_elim (fun e' => BucketSlotOwn (bucketSlotAddr ctrl idx) e' -∗
    TableBucketsOwn ctrl (entries₁.set idx e')) (.full key val)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl idx) e' -∗ TableBucketsOwn ctrl (entries₁.set idx e')) ∗
      (X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 key) ∗
       X86.ptsTo ((ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64) .full (AsmCore.leBytes64 val))) ∗
    F) ?_
  refine X86.Entails.trans (X86.sepConj_mono
    (X86.Entails.trans (X86.sepConj_mono hWand (X86.Entails.of_eq hJoinK))
      (X86.sepImp_elim X86.Entails.rfl))
    X86.Entails.rfl) ?_
  exact hRet

private theorem hbInsert_blk13_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {p key val : BitVec 64}
    {entries entries₁ : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    {h₁ : RawMapHdr} {idx : Nat} {oldV : BitVec 64}
    (hNe₁ : entries₁ ≠ [])
    (hBLe30 : entries₁.length ≤ 2 ^ 30)
    (hFacts : HbMapTableFacts p h₁ entries₁.length)
    (hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (hNdEnt : (entries₁.filterMap Pure.BucketEntry.key?).Nodup)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hDelLe₁ : entries₁.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted)
    (hUsedLe₁ : liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget)
    (hIdxLt : idx < entries₁.length)
    (hAtKey : entries₁[idx]? = some (.full key oldV)) :
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        (hbInsertPostB M p key val entries m netBudget liveUsed sc ab) excK onExit 13
        [.int .w64 val, .int .w64 (h₁.ctrl - (BitVec.ofNat 64 idx <<< 4))] := by
  have hAt : entries₁[idx] = .full key oldV := by
    rw [List.getElem?_eq_getElem hIdxLt] at hAtKey; exact Option.some.inj hAtKey
  have hIdx30 : idx < 2 ^ 30 := Nat.lt_of_lt_of_le hIdxLt hBLe30
  have hHit : assocLookup key m = some oldV := lookup16_hit_sound hRef₁ hAtKey
  have hNonEmpty₁ : entries₁.isEmpty = false := by
    cases entries₁ with
    | nil => exact False.elim (hNe₁ rfl)
    | cons _ _ => rfl
  have hPosB : 0 < entries₁.length := by omega
  refine X86.Entails.trans (by sep_perm : _ ⊢
    TableBucketsOwn h₁.ctrl entries₁ ∗
      (X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁)) ?_
  refine hbInsert_blk13_step hIdxLt hIdx30 hAt ?_
  dsimp only [hbInsertPostB, hbInsertPost]
  have hNoAl : midAllocaRes x86V4Arch.logic hbInsertFn.allocas ab = X86.emp := rfl
  rw [hNoAl, X86.emp_sepConj]
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine sepExists3_dep 1#64 oldV (entries₁.set idx (.full key val))
    ⟨rfl, by
        have hCnt := countP_set_replace Pure.BucketEntry.isDeleted entries₁ idx hIdxLt (.full key val)
        simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hCnt
        omega,
      by rw [liveCost_set M hNe₁]; exact hUsedLe₁,
      by simp [hHit]⟩ ?_
  rw [liveCost_set M hNe₁,
    show liveTableCount (entries₁.set idx (.full key val)) = 1 by
      rw [liveTableCount_of_length_eq (List.length_set), liveTableCount, hNonEmpty₁]; rfl]
  have hMapCtrlEq : (entries₁.set idx (.full key val)).map Pure.BucketEntry.ctrlByte =
      entries₁.map Pure.BucketEntry.ctrlByte := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map]
    by_cases hEq : i = idx
    · subst hEq; rw [List.getElem_set_self, hAt]; rfl
    · rw [List.getElem_set_ne (Ne.symm hEq)]
  rw [← hMapCtrlEq]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
    M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
    rawMapHdrOwn p .full h₁ ∗
    TableBucketsOwn h₁.ctrl (entries₁.set idx (.full key val)) ∗
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length ((entries₁.set idx (.full key val)).map Pure.BucketEntry.ctrlByte))) ?_
  exact hbInsert_packAny hPosB hFacts h₁.growthLeft h₁.items (entries₁.set idx (.full key val))
    (by simp) (SwissTableInv16_overwrite hInv₁ hIdxLt hAt)
    (RefinesAssocMap_overwrite hNdEnt hRef₁ hIdxLt hAt)

private theorem hbInsert_blk15_step
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {p ctrl bucketMask key val h2 gr it : BitVec 64}
    {entries₁ : List Pure.BucketEntry} {kPow insIdx : Nat} {oldCtrl : BitVec 8}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hMaskEq : bucketMask = BitVec.ofNat 64 (entries₁.length - 1))
    (hH2Trunc : h2.truncate 8 = Pure.h2Tag key)
    (hInsLt : insIdx < entries₁.length)
    (hSlot : entries₁[insIdx] = .empty ∨ entries₁[insIdx] = .deleted)
    (hOldCtrl : oldCtrl = entries₁[insIdx].ctrlByte)
    (hRet : ∀ (prev : BitVec 64),
      let grNew : BitVec 64 := gr - BitVec.ofNat 64 (if entries₁[insIdx] = .empty then 1 else 0)
      let itNew : BitVec 64 := it + 1#64
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
      X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn ctrl (entries₁.set insIdx (.full key val)) ∗ F ⊢
        retK [.int .w64 0#64, .int .w64 prev]) :
    X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr) ∗
    X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 it) ∗
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
    TableBucketsOwn ctrl entries₁ ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 15
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (oldCtrl.zeroExtend 64), .int .w64 h2] := by
  let buckets := entries₁.length
  have hbEntries : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets := by
    simpa [buckets, hLenK] using pow2_ge_four_cases hk2
  have hPosB : 0 < buckets := by omega
  have hBLe30 : buckets ≤ 2 ^ 30 := by
    rw [show buckets = 2 ^ kPow from hLenK]
    exact Nat.pow_le_pow_right (by omega) hk30
  have hIns30 : insIdx < 2 ^ 30 := Nat.lt_of_lt_of_le hInsLt hBLe30
  let mbs := mirrorCtrlBytes16 buckets (entries₁.map Pure.BucketEntry.ctrlByte)
  have hmbsLen : mbs.length = buckets + 16 :=
    mirrorCtrlBytes16_length (List.length_map _) hbEntries
  prog_steps_block
  have hSubAmt : BitVec.zeroExtend 64 (oldCtrl &&& 1#8) =
      BitVec.ofNat 64 (if entries₁[insIdx] = .empty then 1 else 0) := by
    rw [hOldCtrl]
    rcases hSlot with hE | hD
    · simp [hE, Pure.BucketEntry.ctrlByte]; decide
    · simp [hD, Pure.BucketEntry.ctrlByte]; decide
  -- RMW sub on `p + 16` (`growthLeft`)
  let grNew : BitVec 64 := gr - BitVec.ofNat 64 (if entries₁[insIdx] = .empty then 1 else 0)
  refine wpOps_rmwAtm_u64_erased (A := x86V4Arch) (rop := .sub) (ord := .seqCst)
    (a := p + 16#64) (oldVal := gr)
    (argVal := BitVec.ofNat 64 (if entries₁[insIdx] = .empty then 1 else 0)) (newVal := grNew)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
    (by simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          ↓reduceDIte, W.bits, trunc8_zext64, hSubAmt])
    (evalRmwVal_sub_w64 _ _) ?_
  change (X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗ _) ⊢ _
  wp_erased_pure
  -- Store 1: primary ctrl byte at `ctrl + insIdx`
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo ctrl .full mbs ∗
    (X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
      X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 it) ∗
      TableBucketsOwn ctrl entries₁ ∗ F)) ?_
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs) (off := insIdx) (b := Pure.h2Tag key)
    (by norm_env)
    (by norm_env; rw [hH2Trunc])
    (by rw [hmbsLen]; omega) ?_
  change (X86.ptsTo ctrl .full (mbs.set insIdx (Pure.h2Tag key)) ∗ _) ⊢ _
  wp_erased_pure
  -- Store 2: mirror ctrl byte at `ctrl + mirrorWriteOffset16 buckets insIdx`
  let mbs1 := mbs.set insIdx (Pure.h2Tag key)
  let mOff := mirrorWriteOffset16 buckets insIdx
  have hmOffLt : mOff < mbs1.length := by
    simp only [mbs1, List.length_set, hmbsLen, mOff, mirrorWriteOffset16]
    have : (insIdx + buckets - 16 % buckets) % buckets < buckets := Nat.mod_lt _ hPosB
    omega
  have hMirrorAddr : ctrl + (((BitVec.ofNat 64 insIdx + 0xfffffffffffffff0#64) &&& bucketMask) + 16#64) =
      ctrl + BitVec.ofNat 64 mOff := by
    have hInsK : insIdx < 2 ^ kPow := by omega
    have hC := ctrl_mirror_write_addr ctrl hk2 hk30 hInsK
    simpa [mOff, hMaskEq, buckets, hLenK] using hC
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs1) (off := mOff) (b := Pure.h2Tag key)
    (by norm_env; rw [BitVec.add_assoc, hMirrorAddr])
    (by norm_env; rw [hH2Trunc])
    hmOffLt ?_
  change (X86.ptsTo ctrl .full (mbs1.set mOff (Pure.h2Tag key)) ∗ _) ⊢ _
  have hMbs2Eq : mbs1.set mOff (Pure.h2Tag key) =
      mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte) := by
    simpa [mbs1, mbs, mOff, Pure.BucketEntry.ctrlByte] using
      (mirrorCtrlBytes16_set_ctrl (entries := entries₁) (idx := insIdx)
        (e' := .full key val) hbEntries hInsLt)
  rw [hMbs2Eq]
  prog_steps_block
  -- RMW add 1 on `p + 24` (`items`)
  let itNew : BitVec 64 := it + 1#64
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 it) ∗
    (X86.ptsTo ctrl .full (mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
      TableBucketsOwn ctrl entries₁ ∗ F)) ?_
  refine wpOps_rmwAtm_u64_erased (A := x86V4Arch) (rop := .add) (ord := .seqCst)
    (a := p + 24#64) (oldVal := it) (argVal := 1#64) (newVal := itNew)
    (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Val.as64])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some])
    (evalRmwVal_add_w64 _ _) ?_
  change (X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗ _) ⊢ _
  -- Focus uninit 16B bucket slot at `insIdx`, split into 8B key + 8B val
  have hFocus := tableBucketsOwn_focus ctrl entries₁ hInsLt
  have hUninit16 : BucketSlotOwn (bucketSlotAddr ctrl insIdx) entries₁[insIdx] ⊢
      X86.ptsToUninit (bucketSlotAddr ctrl insIdx) 8 ∗
      X86.ptsToUninit (bucketSlotAddr ctrl insIdx + 8#64) 8 := by
    have hEqU : BucketSlotOwn (bucketSlotAddr ctrl insIdx) entries₁[insIdx] =
        X86.ptsToUninit (bucketSlotAddr ctrl insIdx) 16 := by
      rcases hSlot with hE | hD
      · simp [BucketSlotOwn, hE]
      · simp [BucketSlotOwn, hD]
    rw [hEqU]
    have hU := X86.ptsToUninit_add (addr := bucketSlotAddr ctrl insIdx) (m := 8) (n := 8) (by decide)
    exact X86.Entails.of_eq hU
  have hAddrKeyEq : bucketSlotAddr ctrl insIdx =
      (ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64 :=
    (bucketSlotAddr_neg_key ctrl hIns30).symm
  have hAddrValEq : bucketSlotAddr ctrl insIdx + 8#64 =
      (ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64 :=
    (bucketSlotAddr_neg_val ctrl hIns30).symm
  have hUninit16' : BucketSlotOwn (bucketSlotAddr ctrl insIdx) entries₁[insIdx] ⊢
      X86.ptsToUninit ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64) 8 ∗
      X86.ptsToUninit ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64) 8 := by
    rw [← hAddrKeyEq, ← hAddrValEq]; exact hUninit16
  refine X86.Entails.trans (by sep_perm : _ ⊢
    TableBucketsOwn ctrl entries₁ ∗
    (X86.ptsTo ctrl .full (mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
      X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
      X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗ F)) ?_
  refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans hFocus
    (X86.sepConj_mono hUninit16' X86.Entails.rfl)) X86.Entails.rfl) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsToUninit ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64) 8 ∗
    (X86.ptsToUninit ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64) 8 ∗
     (∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl insIdx) e' -∗
        TableBucketsOwn ctrl (entries₁.set insIdx e')) ∗
     X86.ptsTo ctrl .full (mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
     X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
     X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗ F)) ?_
  wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := (ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64)
    (by norm_env; rw [BitVec.zero_sub]) ?_
  change (X86.ptsTo _ .full (Val.encodeLE .w64 _) ∗ _) ⊢ _
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  wp_erased_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsToUninit ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64) 8 ∗
    (X86.ptsTo ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64) .full (Val.encodeLE .w64 (.int .w64 key)) ∗
     (∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl insIdx) e' -∗
        TableBucketsOwn ctrl (entries₁.set insIdx e')) ∗
     X86.ptsTo ctrl .full (mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
     X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
     X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗ F)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := (ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64)
    (by norm_env; rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]) ?_
  change (X86.ptsTo _ .full (Val.encodeLE .w64 _) ∗ _) ⊢ _
  prog_steps_block; prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  have hJoinSlot :
      X86.ptsTo ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64) .full (AsmCore.leBytes64 key) ∗
      X86.ptsTo ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64) .full (AsmCore.leBytes64 val) =
      BucketSlotOwn (bucketSlotAddr ctrl insIdx) (.full key val) := by
    rw [← hAddrKeyEq, ← hAddrValEq]
    have hApp := (X86.ptsTo_append (addr := bucketSlotAddr ctrl insIdx) (q := .full)
      (bs1 := AsmCore.leBytes64 key) (bs2 := AsmCore.leBytes64 val)
      (by simp [AsmCore.leBytes64])).symm
    have hAddrVal : bucketSlotAddr ctrl insIdx + BitVec.ofNat 64 (AsmCore.leBytes64 key).length =
        bucketSlotAddr ctrl insIdx + 8#64 := by simp [AsmCore.leBytes64]
    rw [hAddrVal] at hApp
    exact hApp
  have hWand := X86.sepForall_elim (fun e' => BucketSlotOwn (bucketSlotAddr ctrl insIdx) e' -∗
    TableBucketsOwn ctrl (entries₁.set insIdx e')) (.full key val)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 grNew) ∗
    X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 itNew) ∗
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 buckets ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte)) ∗
    ((∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl insIdx) e' -∗ TableBucketsOwn ctrl (entries₁.set insIdx e')) ∗
     (X86.ptsTo ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff0#64) .full (AsmCore.leBytes64 key) ∗
      X86.ptsTo ((ctrl + (0#64 - (BitVec.ofNat 64 insIdx <<< 4))) + 0xfffffffffffffff8#64) .full (AsmCore.leBytes64 val))) ∗
    F) ?_
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono
      (X86.Entails.trans (X86.sepConj_mono hWand (X86.Entails.of_eq hJoinSlot))
        (X86.sepImp_elim X86.Entails.rfl))
      X86.Entails.rfl)))) ?_
  exact hRet _

private theorem hbInsert_blk15_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {p key val h2 : BitVec 64}
    {entries entries₁ : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    {h₁ : RawMapHdr} {kPow insIdx sIns lIns : Nat} {oldCtrl : BitVec 8}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ [])
    (hGrPos : 0 < h₁.growthLeft.toNat)
    (hH2Trunc : h2.truncate 8 = Pure.h2Tag key)
    (hFacts : HbMapTableFacts p h₁ entries₁.length)
    (hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (hItEq : h₁.items.toNat = entries₁.countP Pure.BucketEntry.isFull)
    (hCapEq : h₁.items.toNat + entries₁.countP Pure.BucketEntry.isDeleted +
      h₁.growthLeft.toNat = Pure.fullCapacity (2 ^ kPow))
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hDelLe₁ : entries₁.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted)
    (hUsedLe₁ : liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget)
    (hInsLt : insIdx < entries₁.length)
    (hSlot : entries₁[insIdx] = .empty ∨ entries₁[insIdx] = .deleted)
    (hOldCtrl : oldCtrl = entries₁[insIdx].ctrlByte)
    (hMiss : assocLookup key m = none)
    (hFresh : ∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v'))
    (hProbeNew : entries₁.length < 16 ∨
      (sIns < entries₁.length ∧ lIns < 16 ∧
        (probeGroupPos16 (Pure.fxHash key) entries₁.length sIns + lIns) % entries₁.length = insIdx ∧
        ∀ s < sIns, ∀ l < 16,
          groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l ≠ Pure.TAG_EMPTY)) :
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        (hbInsertPostB M p key val entries m netBudget liveUsed sc ab) excK onExit 15
        [.int .w64 h₁.ctrl, .int .w64 h₁.bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (oldCtrl.zeroExtend 64), .int .w64 h2] := by
  have hNonEmpty₁ : entries₁.isEmpty = false := by
    cases entries₁ with
    | nil => exact False.elim (hNe₁ rfl)
    | cons _ _ => rfl
  have hPosB : 0 < entries₁.length := by omega
  have hItemsLt : h₁.items.toNat + 1 < 2 ^ 30 := by
    have hFC := fullCapacity_lt_pow2_16 hk2
    have : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    omega
  let RoHdr : X86.SepProp :=
    X86.ptsTo p .full (AsmCore.leBytes64 h₁.ctrl) ∗
    X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h₁.bucketMask)
  let F_rest : X86.SepProp :=
    M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
    M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗ RoHdr
  refine X86.Entails.trans (by dsimp only [F_rest, RoHdr, rawMapHdrOwn, X86.ptsToU64]; sep_perm :
    _ ⊢ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h₁.growthLeft) ∗
      X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h₁.items) ∗
      X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗ F_rest) ?_
  refine hbInsert_blk15_step hk2 hk30 hLenK hFacts.2.2.2.1 hH2Trunc hInsLt hSlot hOldCtrl (fun prev => ?_)
  dsimp only
  let grNew : BitVec 64 := h₁.growthLeft - BitVec.ofNat 64 (if entries₁[insIdx] = .empty then 1 else 0)
  let itNew : BitVec 64 := h₁.items + 1#64
  have hGrNewToNat : grNew.toNat = if entries₁[insIdx] = .empty then h₁.growthLeft.toNat - 1 else h₁.growthLeft.toNat := by
    dsimp only [grNew]
    split
    · exact u64_sub_nat_toNat (by omega) (by decide)
    · exact u64_sub_nat_toNat (by omega) (by decide)
  have hItNewToNat : itNew.toNat = h₁.items.toNat + 1 := u64_add_one_toNat hItemsLt
  have hInvNew : SwissTableInv16 (entries₁.set insIdx (.full key val)) grNew.toNat itNew.toNat := by
    rw [hGrNewToNat, hItNewToNat]
    exact SwissTableInv16_insert_slot hInv₁ hGrPos hFresh hInsLt hSlot hProbeNew
  have hRefNew : Pure.RefinesAssocMap (entries₁.set insIdx (.full key val)) (cliMapInsert key val m) :=
    RefinesAssocMap_insert_fresh hRef₁ hMiss hInsLt hSlot
  dsimp only [hbInsertPostB, hbInsertPost]
  have hNoAl : midAllocaRes x86V4Arch.logic hbInsertFn.allocas ab = X86.emp := rfl
  rw [hNoAl, X86.emp_sepConj]
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine sepExists3_dep 0#64 prev (entries₁.set insIdx (.full key val))
    ⟨rfl, by
        have hCnt := countP_set_replace Pure.BucketEntry.isDeleted entries₁ insIdx hInsLt (.full key val)
        simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hCnt
        omega,
      by rw [liveCost_set M hNe₁]; exact hUsedLe₁,
      by simp [hMiss]⟩ ?_
  rw [liveCost_set M hNe₁,
    show liveTableCount (entries₁.set insIdx (.full key val)) = 1 by
      rw [liveTableCount_of_length_eq (List.length_set), liveTableCount, hNonEmpty₁]; rfl]
  let hNew : RawMapHdr := { bucketMask := h₁.bucketMask, ctrl := h₁.ctrl, growthLeft := grNew, items := itNew }
  refine X86.Entails.trans (by dsimp only [F_rest, RoHdr, hNew, rawMapHdrOwn, X86.ptsToU64]; sep_perm :
    _ ⊢ M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
      M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
      rawMapHdrOwn p .full hNew ∗
      TableBucketsOwn h₁.ctrl (entries₁.set insIdx (.full key val)) ∗
      X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length ((entries₁.set insIdx (.full key val)).map Pure.BucketEntry.ctrlByte))) ?_
  exact hbInsert_packAny hPosB hFacts grNew itNew (entries₁.set insIdx (.full key val))
    (by simp) hInvNew hRefNew

private theorem hbInsert_blk18_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {p ctrl bucketMask key val h2 : BitVec 64}
    {entries₁ : List Pure.BucketEntry} {kPow gr it : Nat}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hLenK : entries₁.length = 2 ^ kPow)
    (hSmall : entries₁.length < 16)
    (hGrPos : 0 < gr)
    (hItEq : it = entries₁.countP Pure.BucketEntry.isFull)
    (hCapEq : it + entries₁.countP Pure.BucketEntry.isDeleted +
      gr = Pure.fullCapacity (2 ^ kPow))
    (hCtrlAlign : ctrl.toNat % 16 = 0)
    (hBlk15 : ∀ (insIdx : Nat) (oldCtrl : BitVec 8) (hInsLt : insIdx < entries₁.length),
      (entries₁[insIdx] = .empty ∨ entries₁[insIdx] = .deleted) →
      oldCtrl = entries₁[insIdx].ctrlByte →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 15
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 (BitVec.ofNat 64 insIdx),
           .int .w64 (oldCtrl.zeroExtend 64), .int .w64 h2]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 18
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 h2] := by
  let buckets := entries₁.length
  have hbEntries : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets := by
    simpa [buckets, hLenK] using pow2_ge_four_cases hk2
  have hPosB : 0 < buckets := by omega
  let mbs := mirrorCtrlBytes16 buckets (entries₁.map Pure.BucketEntry.ctrlByte)
  have hmbsLen : mbs.length = buckets + 16 :=
    mirrorCtrlBytes16_length (List.length_map _) hbEntries
  let grp0 := mbs.take 16
  have hGrp0Len : grp0.length = 16 := by
    simp only [grp0, List.length_take, hmbsLen]; omega
  have hGrp0Byte : ∀ (l : Nat) (hl : l < 16), grp0[l]'(by omega) = groupLaneByte16 entries₁ 0 l := by
    intro l hl
    have hM := mirrorCtrlBytes16_slice16_getElem hbEntries hPosB hl
    simpa [grp0, mbs] using hM
  have hHasEmp : ∃ j0, ∃ (hJ : j0 < buckets), entries₁[j0]'hJ = .empty :=
    Classical.byContradiction fun hNo => by
      have hPart := countP_bucketEntry_partition16 entries₁
      have hFC := fullCapacity_lt_pow2_16 hk2
      have hEmpPos : 0 < entries₁.countP Pure.BucketEntry.isEmpty := by omega
      have h0 : entries₁.countP Pure.BucketEntry.isEmpty = 0 := by
        rw [List.countP_eq_zero]
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        cases hE : entries₁[j] with
        | empty => exact False.elim (hNo ⟨j, hj, hE⟩)
        | deleted => simp [Pure.BucketEntry.isEmpty]
        | full _ _ => simp [Pure.BucketEntry.isEmpty]
      omega
  obtain ⟨j0, hj0Lt, hj0Emp⟩ := hHasEmp
  let m0 : BitVec 64 := _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE grp0 0) 16 0#64
  have hm0Lt : m0.toNat < 2 ^ 16 := pmovmskb_lt_65536 _
  have hm0BitJ0 : m0.getLsbD j0 = true := by
    dsimp only [m0]
    rw [matchEmptyOrDeletedMask16_getLsbD hGrp0Len (by omega)]
    simp only [show j0 < 16 by omega, ↓reduceDIte, hGrp0Byte j0 (by omega)]
    unfold groupLaneByte16
    have hNotPad : ¬(entries₁.length < 16 ∧ entries₁.length ≤ 0 + j0 ∧ 0 + j0 < 16) := by
      dsimp only [buckets] at hj0Lt; omega
    have hMod : (0 + j0) % entries₁.length = j0 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hj0Lt
    rw [ite_eq_right hNotPad, hMod, List.getElem?_eq_getElem hj0Lt, hj0Emp]
    decide
  have hm0Ne : m0 ≠ 0#64 := by
    intro h0; rw [h0] at hm0BitJ0; simp at hm0BitJ0
  obtain ⟨hTzLt16, hTzBit, hTzMin⟩ := bvCtz_mask16_spec hm0Ne hm0Lt
  let ins0 := bvCtz (m0.truncate 32)
  have hIns0Lt16 : ins0 < 16 := hTzLt16
  have hIns0Le : ins0 ≤ j0 := Classical.byContradiction fun hGt => by
    have hLt : j0 < ins0 := by omega
    have hF := hTzMin j0 hLt
    rw [hF] at hm0BitJ0; cases hm0BitJ0
  have hIns0Lt : ins0 < buckets := by omega
  have hIns0Byte : mbs[ins0]'(by omega) = entries₁[ins0].ctrlByte := by
    have hG := hGrp0Byte ins0 hIns0Lt16
    have hEqG : grp0[ins0]'(by omega) = mbs[ins0]'(by omega) := by simp [grp0]
    rw [hEqG] at hG; rw [hG]
    unfold groupLaneByte16
    have hNotPad : ¬(entries₁.length < 16 ∧ entries₁.length ≤ 0 + ins0 ∧ 0 + ins0 < 16) := by
      dsimp only [buckets] at hIns0Lt; omega
    have hMod : (0 + ins0) % entries₁.length = ins0 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hIns0Lt
    rw [ite_eq_right hNotPad, hMod, List.getElem?_eq_getElem hIns0Lt]; rfl
  have hIns0Slot : entries₁[ins0] = .empty ∨ entries₁[ins0] = .deleted := by
    have hIns0Lt64 : ins0 < 64 := by omega
    dsimp only [m0] at hTzBit
    rw [matchEmptyOrDeletedMask16_getLsbD hGrp0Len hIns0Lt64] at hTzBit
    simp only [hIns0Lt16, ↓reduceDIte] at hTzBit
    have hEqG : grp0[ins0]'(by omega) = mbs[ins0]'(by omega) := by simp [grp0]
    rw [hEqG, hIns0Byte, bucketEntry_ctrlByte_msb] at hTzBit
    cases hE : entries₁[ins0] with
    | empty => left; rfl
    | deleted => right; rfl
    | full _ _ => simp [hE, Pure.BucketEntry.isSpecial] at hTzBit
  have hAlign15 : (ctrl &&& 15#64 == 0#64) = true := by
    have : ctrl &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      simpa using hCtrlAlign
    rw [this]; rfl
  prog_enter
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAlign15]) ?_
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ctrl) (dq := .full)
    (bs := mbs) (off := 0)
    (by norm_env; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    (by simp [MemW.bytes, hmbsLen]) ?_
  change (X86.ptsTo ctrl .full mbs ∗ _) ⊢ _
  simp only [List.drop_zero, show mbs.take MemW.w128.bytes = grp0 from rfl,
    Val.decodeLE, MemW.bytes, List.drop_zero]
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 (AsmCore.word128OfBytesLE grp0 0)])
    (out := .int .w64 m0) rfl rfl (fun _ hr _ => hr) ?_
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have hNe32 := (mask16_trunc32_ne_zero_iff hm0Lt).mpr hm0Ne
    rwa [BitVec.and_self] at hNe32) ?_
  prog_steps_block
  have hInsBv : BitVec.zeroExtend 64 (BitVec.ofNat 32 ins0) = BitVec.ofNat 64 ins0 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : ins0 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ins0 < 2 ^ 64)]
  refine wpOps_load_slice_u8_erased (A := x86V4Arch) (base := ctrl) (dq := .full)
    (bs := mbs) (off := ins0)
    (by norm_env; rw [hInsBv])
    (by rw [hmbsLen]; omega) ?_
  change (X86.ptsTo ctrl .full mbs ∗ _) ⊢ _
  prog_steps_block 1; prog_term
  rw [hIns0Byte, hInsBv]
  exact hBlk15 ins0 entries₁[ins0].ctrlByte hIns0Lt hIns0Slot rfl

private theorem hbInsert_blk14_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {p ctrl bucketMask key val h2 hash : BitVec 64}
    {entries₁ : List Pure.BucketEntry} {kPow firstSlot sIns lIns : Nat}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hLenK : entries₁.length = 2 ^ kPow)
    (hFirstLt : firstSlot < entries₁.length)
    (hSlotInfo : hbInsertProbeWitness entries₁ hash firstSlot sIns lIns entries₁.length)
    (hBlk18 : entries₁.length < 16 →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 18
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 h2])
    (hBlk15 : ∀ (oldCtrl : BitVec 8),
      (entries₁[firstSlot] = .empty ∨ entries₁[firstSlot] = .deleted) →
      oldCtrl = entries₁[firstSlot].ctrlByte →
      (entries₁.length < 16 ∨
        (sIns < entries₁.length ∧ lIns < 16 ∧
          (probeGroupPos16 hash entries₁.length sIns + lIns) % entries₁.length = firstSlot ∧
          ∀ s < sIns, ∀ l < 16,
            groupLaneByte16 entries₁ (probeGroupPos16 hash entries₁.length s) l ≠ Pure.TAG_EMPTY)) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 15
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 (BitVec.ofNat 64 firstSlot),
           .int .w64 (oldCtrl.zeroExtend 64), .int .w64 h2]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 14
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 (BitVec.ofNat 64 firstSlot), .int .w64 h2] := by
  let buckets := entries₁.length
  have hbEntries : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets := by
    simpa [buckets, hLenK] using pow2_ge_four_cases hk2
  let mbs := mirrorCtrlBytes16 buckets (entries₁.map Pure.BucketEntry.ctrlByte)
  have hmbsLen : mbs.length = buckets + 16 :=
    mirrorCtrlBytes16_length (List.length_map _) hbEntries
  have hFirstByte : mbs[firstSlot]'(by rw [hmbsLen]; omega) = entries₁[firstSlot].ctrlByte := by
    have hM := mirrorCtrlBytes16_getElem_groupLaneByte16 hbEntries hFirstLt (by omega : 0 < 16)
    simp only [Nat.add_zero] at hM
    rw [show mbs[firstSlot]'(by rw [hmbsLen]; omega) = groupLaneByte16 entries₁ firstSlot 0 from hM]
    unfold groupLaneByte16
    have hFirstLen : firstSlot < entries₁.length := hFirstLt
    have hNotPad : ¬(entries₁.length < 16 ∧ entries₁.length ≤ firstSlot + 0 ∧ firstSlot + 0 < 16) := by omega
    rw [ite_eq_right hNotPad, Nat.add_zero, Nat.mod_eq_of_lt hFirstLen, List.getElem?_eq_getElem hFirstLen]
    rfl
  prog_steps_block
  refine wpOps_load_slice_u8_erased (A := x86V4Arch) (base := ctrl) (dq := .full)
    (bs := mbs) (off := firstSlot)
    (by norm_env)
    (by rw [hmbsLen]; omega) ?_
  change (X86.ptsTo ctrl .full mbs ∗ _) ⊢ _
  prog_steps_block
  simp only [hFirstByte, evalCmpPred_sge_zero_w8, bucketEntry_ctrlByte_msb]
  cases hE : entries₁[firstSlot] with
  | full k' v' =>
    simp only [Pure.BucketEntry.isSpecial, Bool.not_false, ↓reduceIte]
    rcases hSlotInfo with hSmall | ⟨_, hSp, _⟩
    · exact hBlk18 hSmall
    · rcases hSp with h1 | h2
      · simp [hE] at h1
      · simp [hE] at h2
  | empty =>
    simp only [Pure.BucketEntry.isSpecial, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hP : entries₁.length < 16 ∨ (sIns < entries₁.length ∧ lIns < 16 ∧
        (probeGroupPos16 hash entries₁.length sIns + lIns) % entries₁.length = firstSlot ∧
        ∀ s < sIns, ∀ l < 16, groupLaneByte16 entries₁ (probeGroupPos16 hash entries₁.length s) l ≠ Pure.TAG_EMPTY) := by
      rcases hSlotInfo with hSm | ⟨_, _, hRest⟩
      · exact Or.inl hSm
      · exact Or.inr hRest
    exact hBlk15 Pure.BucketEntry.empty.ctrlByte (Or.inl hE) (by rw [hE]) hP
  | deleted =>
    simp only [Pure.BucketEntry.isSpecial, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hP : entries₁.length < 16 ∨ (sIns < entries₁.length ∧ lIns < 16 ∧
        (probeGroupPos16 hash entries₁.length sIns + lIns) % entries₁.length = firstSlot ∧
        ∀ s < sIns, ∀ l < 16, groupLaneByte16 entries₁ (probeGroupPos16 hash entries₁.length s) l ≠ Pure.TAG_EMPTY) := by
      rcases hSlotInfo with hSm | ⟨_, _, hRest⟩
      · exact Or.inl hSm
      · exact Or.inr hRest
    exact hBlk15 Pure.BucketEntry.deleted.ctrlByte (Or.inr hE) (by rw [hE]) hP

private theorem hbInsert_blk12_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {bcastVec emptyVec : BitVec 128}
    {step pos : Nat} {hasSlot' : Bool} {firstSlot' : Val}
    {P : X86.SepProp}
    (hCont : P ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 2
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, firstSlot',
         .int .w64 (BitVec.ofNat 64 (16 * (step + 1))),
         .int .w64 (if hasSlot' then 1#64 else 0#64),
         .int .w64 h2,
         .int .w64 ((BitVec.ofNat 64 pos + BitVec.ofNat 64 (16 * step)) + 16#64),
         .v128 bcastVec, .v128 emptyVec]) :
    P ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 12
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, firstSlot',
         .int .w64 (BitVec.ofNat 64 (16 * step)),
         .int .w64 (if hasSlot' then 1#64 else 0#64),
         .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
         .v128 bcastVec, .v128 emptyVec] := by
  prog_steps_block
  have hStride : BitVec.ofNat 64 (16 * step) + 16#64 = BitVec.ofNat 64 (16 * (step + 1)) := by
    have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
    rw [h16, ← BitVec.ofNat_add, Nat.mul_succ]
  rw [hStride]
  exact hCont

private theorem hbInsert_blk9_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {bcastVec grp128 : BitVec 128}
    {entries₁ : List Pure.BucketEntry} {m : CliMap} {gr it : Nat}
    {grpBs : List (BitVec 8)}
    {step sEmpty lEmpty pos idx sIns lIns : Nat} {curSlot : BitVec 64}
    {P : X86.SepProp}
    (hInv₁ : SwissTableInv16 entries₁ gr it)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hPosDef : pos = probeGroupPos16 (Pure.fxHash key) entries₁.length step)
    (hStepLe : step ≤ sEmpty) (hsEmptyLt : sEmpty < entries₁.length)
    (hlEmpty16 : lEmpty < 16)
    (hEmptyAtS : groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length sEmpty) lEmpty = Pure.TAG_EMPTY)
    (hGrpLen : grpBs.length = 16)
    (hGrpByte : ∀ (l : Nat) (hl : l < 16), grpBs[l]'(by omega) = groupLaneByte16 entries₁ pos l)
    (hGrp128 : grp128 = AsmCore.word128OfBytesLE grpBs 0)
    (hNoKeyPrev : ∀ s < step, ∀ l < 16,
      ¬ isPadLane16 entries₁.length (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l →
      ∀ v', entries₁[(probeGroupPos16 (Pure.fxHash key) entries₁.length s + l) % entries₁.length]? ≠ some (.full key v'))
    (hNoKeyCur : ∀ l < 16, ¬ isPadLane16 entries₁.length pos l →
      ∀ v', entries₁[(pos + l) % entries₁.length]? ≠ some (.full key v'))
    (hIdxLt : idx < entries₁.length)
    (hCurEq : curSlot = BitVec.ofNat 64 idx)
    (hCurInfo : hbInsertProbeWitness entries₁ (Pure.fxHash key) idx sIns lIns (step + 1))
    (hBlk14 :
      assocLookup key m = none →
      (∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v')) →
      hbInsertProbeWitness entries₁ (Pure.fxHash key) idx sIns lIns entries₁.length →
      P ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 14
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 (BitVec.ofNat 64 idx), .int .w64 h2])
    (hBlk12 :
      step < sEmpty →
      (∀ l < 16, groupLaneByte16 entries₁ pos l ≠ Pure.TAG_EMPTY) →
      hbInsertSlotInv entries₁ (Pure.fxHash key) (step + 1) true (.int .w64 curSlot) →
      P ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 12
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 curSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 1#64,
           .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 (broadcastByte16 Pure.TAG_EMPTY)]) :
    P ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 9
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 curSlot,
         .int .w64 (BitVec.ofNat 64 (16 * step)),
         .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
         .v128 bcastVec, .v128 (broadcastByte16 Pure.TAG_EMPTY), .v128 grp128] := by
  let emptyVec : BitVec 128 := broadcastByte16 Pure.TAG_EMPTY
  prog_steps_block
  suffices hGenE : ∀ (cmpE : BitVec 128) (eMask : BitVec 64),
      cmpE = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 emptyVec →
      eMask = _root_.X86.computePmovmskbAux cmpE 16 0#64 →
      P ⊢ _ by
    exact hGenE _ _ rfl rfl
  intro cmpE eMask hCmpE hEMask
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 grp128, .v128 emptyVec]) (out := .v128 cmpE)
    rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCmpE.symm)) ?_
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 cmpE]) (out := .int .w64 eMask)
    rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hEMask.symm)) ?_
  prog_steps_block
  have hEMaskLt : eMask.toNat < 2 ^ 16 := by rw [hEMask]; exact pmovmskb_lt_65536 _
  split
  · rename_i hCondT
    simp only [L2.cmpPredInvert, evalCmpPred] at hCondT
    have hENe : eMask ≠ 0#64 := (mask16_trunc32_ne_zero_iff hEMaskLt).mp hCondT
    have hHasEmp : ∃ l < 16, groupLaneByte16 entries₁ pos l = Pure.TAG_EMPTY :=
      Classical.byContradiction fun hNo => hENe <| by
        rw [hEMask, hCmpE, hGrp128]
        refine (matchEmptyMask16_eq_zero_iff hGrpLen).mpr fun l hl => ?_
        rw [hGrpByte l hl]
        exact fun he => hNo ⟨l, hl, he⟩
    have hHasEmpPos : ∃ l < 16,
        groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length step) l = Pure.TAG_EMPTY := by
      simpa [hPosDef] using hHasEmp
    have hMiss : assocLookup key m = none :=
      lookup16_miss_sound hInv₁ hRef₁ hHasEmpPos (fun s hs l hl hnp v' => by
        by_cases hlt : s < step
        · exact hNoKeyPrev s hlt l hl hnp v'
        · have heq : s = step := by omega
          rw [heq] at hnp ⊢; rw [← hPosDef] at hnp ⊢; exact hNoKeyCur l hl hnp v')
    have hFresh : ∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v') := fun j v' hj => by
      have hS := (hRef₁.2.2 key v').mpr ⟨j, hj⟩
      rw [hMiss] at hS; cases hS
    rw [hCurEq]
    have hSlot14 : hbInsertProbeWitness entries₁ (Pure.fxHash key) idx sIns lIns entries₁.length := by
      rcases hCurInfo with hSm | ⟨hIdx', hSp, hSLt, hRest⟩
      · exact Or.inl hSm
      · exact Or.inr ⟨hIdx', hSp, by omega, hRest⟩
    exact hBlk14 hMiss hFresh hSlot14
  · rename_i hCondF
    simp only [L2.cmpPredInvert, evalCmpPred] at hCondF
    have hE0 : eMask = 0#64 := Classical.byContradiction fun hne =>
      hCondF ((mask16_trunc32_ne_zero_iff hEMaskLt).mpr hne)
    have hNoEmpCur : ∀ l < 16, groupLaneByte16 entries₁ pos l ≠ Pure.TAG_EMPTY := by
      have h0 : _root_.X86.computePmovmskbAux
          (_root_.X86.computePackedInt (.pcmpeq .b8) (AsmCore.word128OfBytesLE grpBs 0)
            (broadcastByte16 Pure.TAG_EMPTY)) 16 0#64 = 0#64 := by
        rw [← hGrp128, ← hCmpE, ← hEMask]; exact hE0
      have hall := (matchEmptyMask16_eq_zero_iff hGrpLen).mp h0
      intro l hl; rw [← hGrpByte l hl]; exact hall l hl
    have hStepLt : step < sEmpty := by
      by_cases heq : step = sEmpty
      · exfalso
        exact hNoEmpCur lEmpty hlEmpty16 (by simpa [hPosDef, heq] using hEmptyAtS)
      · omega
    prog_steps_block
    have hSlotInv' : hbInsertSlotInv entries₁ (Pure.fxHash key) (step + 1) true (.int .w64 curSlot) := by
      dsimp only [hbInsertSlotInv]; simp only [↓reduceIte]
      exact ⟨idx, sIns, lIns, hIdxLt, congrArg (Val.int .w64) hCurEq, hCurInfo⟩
    exact hBlk12 hStepLt hNoEmpCur hSlotInv'

private theorem hbInsert_blk6_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {bcastVec emptyVec grp128 : BitVec 128}
    {entries₁ : List Pure.BucketEntry} {grpBs : List (BitVec 8)}
    {kPow step sEmpty lEmpty pos : Nat} {hasSlot : Bool} {firstSlot : Val}
    {P : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hMaskEq : bucketMask = BitVec.ofNat 64 (entries₁.length - 1))
    (hPosDef : pos = probeGroupPos16 (Pure.fxHash key) entries₁.length step)
    (hPosLt : pos < entries₁.length)
    (hStepLe : step ≤ sEmpty)
    (hlEmpty16 : lEmpty < 16)
    (hEmptyAtS : groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length sEmpty) lEmpty = Pure.TAG_EMPTY)
    (hGrpLen : grpBs.length = 16)
    (hGrpByte : ∀ (l : Nat) (hl : l < 16), grpBs[l]'(by omega) = groupLaneByte16 entries₁ pos l)
    (hGrp128 : grp128 = AsmCore.word128OfBytesLE grpBs 0)
    (hNoEmpPrev : ∀ s < step, ∀ l < 16,
      groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l ≠ Pure.TAG_EMPTY)
    (hSlotInv : hbInsertSlotInv entries₁ (Pure.fxHash key) step hasSlot firstSlot)
    (hBlk9 : ∀ (curSlot : BitVec 64) (idx sIns lIns : Nat),
      idx < entries₁.length →
      curSlot = BitVec.ofNat 64 idx →
      hbInsertProbeWitness entries₁ (Pure.fxHash key) idx sIns lIns (step + 1) →
      P ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 9
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 curSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 emptyVec, .v128 grp128])
    (hBlk12 :
      step < sEmpty →
      (∀ l < 16, groupLaneByte16 entries₁ pos l ≠ Pure.TAG_EMPTY) →
      hbInsertSlotInv entries₁ (Pure.fxHash key) (step + 1) false (.int .w64 0#64) →
      P ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 12
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 0#64,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 0#64,
           .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 emptyVec]) :
    P ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 6
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, firstSlot,
         .int .w64 (BitVec.ofNat 64 (16 * step)),
         .int .w64 (if hasSlot then 1#64 else 0#64),
         .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
         .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
  let buckets := entries₁.length
  have hPosB : 0 < buckets := by
    have : 2 ^ 2 ≤ 2 ^ kPow := Nat.pow_le_pow_right (by omega) hk2
    omega
  prog_steps_block
  cases hasSlot with
  | true =>
    simp only [↓reduceIte, beq_self_eq_true]
    dsimp only [hbInsertSlotInv] at hSlotInv
    simp only [↓reduceIte] at hSlotInv
    obtain ⟨idx, sIns, lIns, hIdxLt, hFirstEq, hInfo⟩ := hSlotInv
    have hInfoLe : hbInsertProbeWitness entries₁ (Pure.fxHash key) idx sIns lIns (step + 1) := by
      rcases hInfo with hSm | ⟨hIdx', hSp, hSLt, hRest⟩
      · exact Or.inl hSm
      · exact Or.inr ⟨hIdx', hSp, by omega, hRest⟩
    rw [hFirstEq]
    exact hBlk9 (BitVec.ofNat 64 idx) idx sIns lIns hIdxLt rfl hInfoLe
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, show (0#64 == 1#64) = false by decide]
    prog_steps_block
    suffices hGenSp : ∀ (spMask : BitVec 64),
        spMask = _root_.X86.computePmovmskbAux grp128 16 0#64 →
        P ⊢ _ by
      exact hGenSp _ rfl
    intro spMask hSpMask
    refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 grp128]) (out := .int .w64 spMask)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hSpMask.symm)) ?_
    prog_steps_block
    have hSpLt : spMask.toNat < 2 ^ 16 := by rw [hSpMask]; exact pmovmskb_lt_65536 _
    split
    · rename_i hSpZero
      have hSp0 : spMask = 0#64 := (mask16_trunc32_and_self_eq_zero_iff hSpLt).mp hSpZero
      have hNoEmpCur : ∀ l < 16, groupLaneByte16 entries₁ pos l ≠ Pure.TAG_EMPTY := by
        intro l hl hEqEmp
        have hBit : spMask.getLsbD l = true := by
          rw [hSpMask, hGrp128, matchEmptyOrDeletedMask16_getLsbD hGrpLen (by omega)]
          simp only [hl, ↓reduceDIte, hGrpByte l hl, hEqEmp]; decide
        rw [hSp0] at hBit; simp at hBit
      have hStepLt : step < sEmpty := by
        by_cases heq : step = sEmpty
        · exfalso; exact hNoEmpCur lEmpty hlEmpty16 (by simpa [hPosDef, heq] using hEmptyAtS)
        · omega
      prog_steps_block
      rw [hSp0]
      exact hBlk12 hStepLt hNoEmpCur (by simp [hbInsertSlotInv])
    · rename_i hSpNonZero
      have hSpNe : spMask ≠ 0#64 := fun h0 =>
        hSpNonZero ((mask16_trunc32_and_self_eq_zero_iff hSpLt).mpr h0)
      obtain ⟨hLaneLt16, hLaneBit, _⟩ := bvCtz_mask16_spec hSpNe hSpLt
      let lane := bvCtz (spMask.truncate 32)
      let slotIdx := (pos + lane) % buckets
      have hSlotLt : slotIdx < buckets := Nat.mod_lt _ hPosB
      have hLaneBv : BitVec.zeroExtend 64 (BitVec.ofNat 32 lane) = BitVec.ofNat 64 lane := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : lane < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)]
      have hSlotBv : ((BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& bucketMask) =
          BitVec.ofNat 64 slotIdx := by
        have hPosK : pos < 2 ^ kPow := by omega
        have hB := bucket_idx_x86_eq hk2 hk30 hPosK hLaneLt16
        simpa [hMaskEq, slotIdx, buckets, hLenK] using hB
      prog_enter
      repeat prog_pure
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
        simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits]
        have hNe32 := (mask16_trunc32_ne_zero_iff hSpLt).mpr hSpNe
        rwa [BitVec.and_self] at hNe32) ?_
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ↓reduceDIte, W.bits]
      rw [hLaneBv, BitVec.add_comm (BitVec.ofNat 64 lane) (BitVec.ofNat 64 pos), hSlotBv]
      have hSlotInfo : hbInsertProbeWitness entries₁ (Pure.fxHash key) slotIdx step lane (step + 1) := by
        by_cases hSm : buckets < 16
        · exact Or.inl hSm
        · right
          have hMsb : (groupLaneByte16 entries₁ pos lane).getLsbD 7 = true := by
            have hLaneLt64 : lane < 64 := Nat.lt_trans hLaneLt16 (by decide)
            have hBitEq : (_root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE grpBs 0) 16 0#64).getLsbD lane = true := by
              simpa [lane, hSpMask, hGrp128] using hLaneBit
            rw [matchEmptyOrDeletedMask16_getLsbD hGrpLen hLaneLt64] at hBitEq
            rw [dite_eq_left hLaneLt16] at hBitEq
            rw [hGrpByte lane hLaneLt16] at hBitEq
            exact hBitEq
          have hSpEntry : entries₁[slotIdx]'hSlotLt = .empty ∨ entries₁[slotIdx]'hSlotLt = .deleted := by
            unfold groupLaneByte16 at hMsb
            have hNotPad' : ¬(entries₁.length < 16 ∧ entries₁.length ≤ pos + lane ∧ pos + lane < 16) := by
              dsimp only [buckets] at hSm; omega
            simp only [hNotPad', ↓reduceIte, show (pos + lane) % entries₁.length = slotIdx from rfl,
              List.getElem?_eq_getElem hSlotLt, Option.map_some, Option.getD_some,
              bucketEntry_ctrlByte_msb] at hMsb
            cases hE : entries₁[slotIdx]'hSlotLt with
            | empty => left; rfl
            | deleted => right; rfl
            | full _ _ => simp [hE, Pure.BucketEntry.isSpecial] at hMsb
          exact ⟨hSlotLt, hSpEntry, Nat.lt_succ_self step, hLaneLt16, by simp only [slotIdx, buckets, hPosDef], hNoEmpPrev⟩
      exact hBlk9 (BitVec.ofNat 64 slotIdx) slotIdx step lane hSlotLt rfl hSlotInfo

private theorem hbInsert_innerLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {bcastVec emptyVec grp128 : BitVec 128}
    {entries₁ : List Pure.BucketEntry}
    {kPow step pos : Nat} {hasSlot : Bool} {firstSlot : Val}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ [])
    (hMaskEq : bucketMask = BitVec.ofNat 64 (entries₁.length - 1))
    (hPosLt : pos < entries₁.length)
    (hBlk13 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < entries₁.length → entries₁[idx]? = some (.full key oldV) →
      TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 13
          [.int .w64 val, .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4))])
    (hBlk6 :
      (∀ l < 16, ¬ isPadLane16 entries₁.length pos l →
        ∀ v', entries₁[(pos + l) % entries₁.length]? ≠ some (.full key v')) →
      TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 6
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 (if hasSlot then 1#64 else 0#64),
           .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 emptyVec, .v128 grp128]) :
    ∀ (fuel : Nat) (mv : BitVec 64),
      mv.toNat ≤ fuel → mv.toNat < 2 ^ 16 → mv ≠ 0#64 →
      (∀ l < 16, mv.getLsbD l = true → groupLaneByte16 entries₁ pos l = Pure.h2Tag key) →
      (∀ l < 16, mv.getLsbD l = false → ¬ isPadLane16 entries₁.length pos l →
        ∀ v', entries₁[(pos + l) % entries₁.length]? ≠ some (.full key v')) →
      TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 3
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 (if hasSlot then 1#64 else 0#64),
           .int .w64 mv, .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
  let buckets := entries₁.length
  have hPosB : 0 < buckets := by
    have : 2 ^ 2 ≤ 2 ^ kPow := Nat.pow_le_pow_right (by omega) hk2
    omega
  have hBLe30 : buckets ≤ 2 ^ 30 := by
    rw [show buckets = 2 ^ kPow from hLenK]
    exact Nat.pow_le_pow_right (by omega) hk30
  intro fuel
  induction fuel with
  | zero =>
    intro mv hLe _ hNe _ _
    exact False.elim (hNe (BitVec.eq_of_toNat_eq (by simp; omega)))
  | succ f ih =>
    intro mv hLe hLt16 hNe hSub hChecked
    obtain ⟨hLane16, hLaneOn, _⟩ := bvCtz_mask16_spec hNe hLt16
    let lane := bvCtz (mv.truncate 32)
    have hTagEq : groupLaneByte16 entries₁ pos lane = Pure.h2Tag key :=
      hSub lane hLane16 hLaneOn
    obtain ⟨hNotPad, k', v', hAtIdx⟩ :=
      entry_full_of_groupLaneByte16_eq_h2Tag hNe₁ hTagEq
    let idx := (pos + lane) % buckets
    have hIdxLt : idx < buckets := Nat.mod_lt _ hPosB
    have hIdx30 : idx < 2 ^ 30 := Nat.lt_of_lt_of_le hIdxLt hBLe30
    have hLaneBv : BitVec.zeroExtend 64 (BitVec.ofNat 32 lane) = BitVec.ofNat 64 lane := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : lane < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)]
    have hIdxBv : ((BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& bucketMask) =
        BitVec.ofNat 64 idx := by
      have hPosK : pos < 2 ^ kPow := by omega
      have hB := bucket_idx_x86_eq hk2 hk30 hPosK hLane16
      simpa [hMaskEq, idx, buckets, hLenK] using hB
    have hFocus := tableBucketsOwn_focus_ro ctrl entries₁ hIdxLt
    rw [hAtIdx] at hFocus
    have hSlotEq : BucketSlotOwn (bucketSlotAddr ctrl idx) (.full k' v') =
        X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') := rfl
    rw [hSlotEq] at hFocus
    refine X86.Entails.trans (X86.sepConj_mono hFocus X86.Entails.rfl) ?_
    conv => lhs; rw [X86.sepConj_assoc]
    prog_enter
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
      simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, W.bits]
      have hNe32 := (mask16_trunc32_ne_zero_iff hLt16).mpr hNe
      rwa [BitVec.and_self] at hNe32) ?_
    repeat prog_pure
    refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64)
      (base := bucketSlotAddr ctrl idx) (dq := .full)
      (bs := AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') (off := 0)
      (by norm_env
          rw [hLaneBv, BitVec.add_comm (BitVec.ofNat 64 lane) (BitVec.ofNat 64 pos),
            hIdxBv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact bucketSlotAddr_insert_key ctrl hIdx30)
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    rw [val_decodeLE_w64_leBytes64_fst]
    change (X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗ _) ⊢ _
    prog_steps_block
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
          TableBucketsOwn ctrl entries₁) ∗
        X86.ptsTo (bucketSlotAddr ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v')) ∗ F) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_elim X86.Entails.rfl) X86.Entails.rfl) ?_
    by_cases hkEq : k' = key
    · subst hkEq
      simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
        List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, W.bits]
      rw [hLaneBv, BitVec.add_comm (BitVec.ofNat 64 lane) (BitVec.ofNat 64 pos), hIdxBv]
      exact hBlk13 idx v' hIdxLt (by rw [List.getElem?_eq_getElem hIdxLt, hAtIdx])
    · have hNeCond : (key == k') = false := beq_eq_false_iff_ne.mpr (Ne.symm hkEq)
      simp only [hNeCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hBlsrNext := blsr_x86_next_eq hNe hLt16
      obtain ⟨hNextLtMv, hNextLt16, hNextBit⟩ := blsr_mask16_spec hNe hLt16
      let mvNext : BitVec 64 :=
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32
          (BitVec.truncate 16 (mv + 0xffffffffffffffff#64) &&& BitVec.truncate 16 mv))
      have hNextEq' : BitVec.zeroExtend 64 (BitVec.truncate 32
          (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) &&&
              BitVec.truncate 16 mv)))) = mvNext := hBlsrNext
      have hCheckedNext : ∀ l < 16, mvNext.getLsbD l = false →
          ¬ isPadLane16 buckets pos l →
          ∀ v'', entries₁[(pos + l) % buckets]? ≠ some (.full key v'') := by
        intro l hl hBitF hnp v''
        by_cases hll : l = lane
        · subst hll
          rw [List.getElem?_eq_getElem hIdxLt, hAtIdx]
          intro hEq; injection hEq with hEq'; injection hEq' with hkk _; exact hkEq hkk
        · have hOldF : mv.getLsbD l = false := by
            rw [hNextBit l hl] at hBitF
            rw [ite_eq_right hll] at hBitF
            exact hBitF
          exact hChecked l hl hOldF hnp v''
      have hSubNext : ∀ l < 16, mvNext.getLsbD l = true →
          groupLaneByte16 entries₁ pos l = Pure.h2Tag key := by
        intro l hl hBitT
        rw [hNextBit l hl] at hBitT
        by_cases hll : l = lane
        · rw [ite_eq_left hll] at hBitT; cases hBitT
        · rw [ite_eq_right hll] at hBitT; exact hSub l hl hBitT
      split
      · rename_i hCondT
        have hNextNe : mvNext ≠ 0#64 := (blsr_x86_cond_iff mv).mp hCondT
        rw [hNextEq']
        exact ih mvNext (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hNextLtMv hLe))
          hNextLt16 hNextNe hSubNext hCheckedNext
      · rename_i hCondF
        have hNext0 : mvNext = 0#64 := Classical.byContradiction fun hne =>
          hCondF ((blsr_x86_cond_iff mv).mpr hne)
        prog_steps_block
        exact hBlk6 (fun l hl hnp v'' =>
          hCheckedNext l hl (by rw [hNext0]; simp) hnp v'')

private theorem hbInsert_blk2_oneGroup_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {entries₁ : List Pure.BucketEntry} {m : CliMap}
    {kPow gr it sEmpty lEmpty : Nat}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ [])
    (hMaskEq : bucketMask = BitVec.ofNat 64 (entries₁.length - 1))
    (hInv₁ : SwissTableInv16 entries₁ gr it)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hsEmptyLt : sEmpty < entries₁.length)
    (hlEmpty16 : lEmpty < 16)
    (hEmptyAtS : groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length sEmpty) lEmpty = Pure.TAG_EMPTY)
    (hBlk13 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < entries₁.length → entries₁[idx]? = some (.full key oldV) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 13
          [.int .w64 val, .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4))])
    (hBlk14 : ∀ (firstSlot sIns lIns : Nat),
      firstSlot < entries₁.length →
      assocLookup key m = none →
      (∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v')) →
      hbInsertProbeWitness entries₁ (Pure.fxHash key) firstSlot sIns lIns entries₁.length →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 14
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 (BitVec.ofNat 64 firstSlot), .int .w64 h2])
    (step : Nat) (rdxPos : BitVec 64) (hasSlot : Bool) (firstSlot : Val)
    (hStepLe : step ≤ sEmpty)
    (hPosEq : (rdxPos &&& bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) entries₁.length step))
    (hNoEmpPrev : ∀ s < step, ∀ l < 16,
      groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l ≠ Pure.TAG_EMPTY)
    (hNoKeyPrev : ∀ s < step, ∀ l < 16,
      ¬ isPadLane16 entries₁.length (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l →
      ∀ v', entries₁[(probeGroupPos16 (Pure.fxHash key) entries₁.length s + l) % entries₁.length]? ≠ some (.full key v'))
    (hSlotInv : hbInsertSlotInv entries₁ (Pure.fxHash key) step hasSlot firstSlot)
    (hContNext : ∀ (hasSlot' : Bool) (firstSlot' : Val),
      step < sEmpty →
      (∀ s < step + 1, ∀ l < 16,
        groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l ≠ Pure.TAG_EMPTY) →
      (∀ s < step + 1, ∀ l < 16,
        ¬ isPadLane16 entries₁.length (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l →
        ∀ v', entries₁[(probeGroupPos16 (Pure.fxHash key) entries₁.length s + l) % entries₁.length]? ≠ some (.full key v')) →
      hbInsertSlotInv entries₁ (Pure.fxHash key) (step + 1) hasSlot' firstSlot' →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 2
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot',
           .int .w64 (BitVec.ofNat 64 (16 * (step + 1))),
           .int .w64 (if hasSlot' then 1#64 else 0#64),
           .int .w64 h2,
           .int .w64 ((BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) entries₁.length step) +
              BitVec.ofNat 64 (16 * step)) + 16#64),
           .v128 (broadcastByte16 (Pure.h2Tag key)), .v128 (broadcastByte16 Pure.TAG_EMPTY)]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn ctrl entries₁ ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 2
        [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, firstSlot,
         .int .w64 (BitVec.ofNat 64 (16 * step)),
         .int .w64 (if hasSlot then 1#64 else 0#64),
         .int .w64 h2, .int .w64 rdxPos,
         .v128 (broadcastByte16 (Pure.h2Tag key)), .v128 (broadcastByte16 Pure.TAG_EMPTY)] := by
  let buckets := entries₁.length
  have hbEntries : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets := by
    simpa [buckets, hLenK] using pow2_ge_four_cases hk2
  have hPosB : 0 < buckets := by omega
  let mbs := mirrorCtrlBytes16 buckets (entries₁.map Pure.BucketEntry.ctrlByte)
  have hmbsLen : mbs.length = buckets + 16 :=
    mirrorCtrlBytes16_length (List.length_map _) hbEntries
  let pos := probeGroupPos16 (Pure.fxHash key) buckets step
  have hPosLt : pos < buckets := probeGroupPos16_lt (Pure.fxHash key) hPosB step
  let grpBs := (mbs.drop pos).take 16
  have hGrpLen : grpBs.length = 16 := by
    simp only [grpBs, List.length_take, List.length_drop, hmbsLen]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_le_add_right (Nat.le_of_lt hPosLt) 16))
  have hGrpByte : ∀ (l : Nat) (hl : l < 16),
      grpBs[l]'(by omega) = groupLaneByte16 entries₁ pos l := fun l hl =>
    mirrorCtrlBytes16_slice16_getElem hbEntries hPosLt hl
  let bcastVec : BitVec 128 := broadcastByte16 (Pure.h2Tag key)
  let emptyVec : BitVec 128 := broadcastByte16 Pure.TAG_EMPTY
  suffices hGen : ∀ (grp128 : BitVec 128), grp128 = AsmCore.word128OfBytesLE grpBs 0 →
      X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 2
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 (if hasSlot then 1#64 else 0#64),
           .int .w64 h2, .int .w64 rdxPos,
           .v128 bcastVec, .v128 emptyVec] by
    exact hGen _ rfl
  intro grp128 hGrp128
  let h2Cmp : BitVec 128 := _root_.X86.computePackedInt (.pcmpeq .b8) grp128 bcastVec
  let h2Mask0 : BitVec 64 := _root_.X86.computePmovmskbAux h2Cmp 16 0#64
  have hh2Mask0Lt : h2Mask0.toNat < 2 ^ 16 := pmovmskb_lt_65536 _
  prog_steps_block
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ctrl) (dq := .full)
    (bs := mbs) (off := pos)
    (by norm_env; rw [hPosEq])
    (by simp [MemW.bytes, hmbsLen]; omega) ?_
  change (X86.ptsTo ctrl .full mbs ∗ _) ⊢ _
  simp only [show (mbs.drop pos).take MemW.w128.bytes = grpBs from rfl,
    Val.decodeLE, MemW.bytes, ← hGrp128]
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 grp128, .v128 bcastVec]) (out := .v128 h2Cmp)
    rfl rfl (fun _ hr _ => hr) ?_
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 h2Cmp]) (out := .int .w64 h2Mask0)
    rfl rfl (fun _ hr _ => hr) ?_
  prog_steps_block
  have hSub0 : ∀ l < 16, h2Mask0.getLsbD l = true →
      groupLaneByte16 entries₁ pos l = Pure.h2Tag key := by
    intro l hl hBit
    dsimp only [h2Mask0, h2Cmp] at hBit
    rw [hGrp128, matchByteMask16_getLsbD hGrpLen (Pure.h2Tag key) (by omega)] at hBit
    simp only [hl, ↓reduceDIte, hGrpByte l hl] at hBit
    exact beq_iff_eq.mp hBit
  have hChecked0 : ∀ l < 16, h2Mask0.getLsbD l = false →
      ¬ isPadLane16 buckets pos l →
      ∀ v', entries₁[(pos + l) % buckets]? ≠ some (.full key v') := by
    intro l hl hBitF hnp v' hAt
    have hBitT : h2Mask0.getLsbD l = true := by
      dsimp only [h2Mask0, h2Cmp]
      rw [hGrp128, matchByteMask16_getLsbD hGrpLen (Pure.h2Tag key) (by omega)]
      simp only [hl, ↓reduceDIte, hGrpByte l hl]
      unfold groupLaneByte16
      have hNotPad' : ¬(entries₁.length < 16 ∧ entries₁.length ≤ pos + l ∧ pos + l < 16) := hnp
      rw [ite_eq_right hNotPad', hAt]
      simp [Pure.BucketEntry.ctrlByte]
    rw [hBitF] at hBitT; cases hBitT
  have hBlk6_cur :
      (∀ l < 16, ¬ isPadLane16 entries₁.length pos l →
        ∀ v', entries₁[(pos + l) % entries₁.length]? ≠ some (.full key v')) →
      X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 6
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 (if hasSlot then 1#64 else 0#64),
           .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
           .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
    intro hNoKeyCur
    have hStep12 : ∀ (hasSlot' : Bool) (firstSlot' : Val),
        step < sEmpty →
        (∀ l < 16, groupLaneByte16 entries₁ pos l ≠ Pure.TAG_EMPTY) →
        hbInsertSlotInv entries₁ (Pure.fxHash key) (step + 1) hasSlot' firstSlot' →
        X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F ⊢
          wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
            retK excK onExit 12
            [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
             .int .w64 p, firstSlot',
             .int .w64 (BitVec.ofNat 64 (16 * step)),
             .int .w64 (if hasSlot' then 1#64 else 0#64),
             .int .w64 h2, .int .w64 (BitVec.ofNat 64 pos),
             .v128 bcastVec, .v128 emptyVec] := fun hasSlot' firstSlot' hStepLt hNoEmpCur hSl' =>
      hbInsert_blk12_ok (hContNext hasSlot' firstSlot' hStepLt
        (fun s hs l hl => by
          by_cases hlt : s < step
          · exact hNoEmpPrev s hlt l hl
          · have heq : s = step := by omega
            rw [heq]; exact hNoEmpCur l hl)
        (fun s hs l hl hnp v' => by
          by_cases hlt : s < step
          · exact hNoKeyPrev s hlt l hl hnp v'
          · have heq : s = step := by omega
            rw [heq] at hnp ⊢; exact hNoKeyCur l hl hnp v')
        hSl')
    exact hbInsert_blk6_ok hk2 hk30 hLenK hMaskEq rfl hPosLt hStepLe hlEmpty16 hEmptyAtS
      hGrpLen hGrpByte hGrp128 hNoEmpPrev hSlotInv
      (fun curSlot idx sIns lIns hIdxLt hCurEq hCurInfo =>
        hbInsert_blk9_ok hInv₁ hRef₁ rfl hStepLe hsEmptyLt hlEmpty16 hEmptyAtS
          hGrpLen hGrpByte hGrp128 hNoKeyPrev hNoKeyCur hIdxLt hCurEq hCurInfo
          (fun hMiss hFresh hSlot14 => hBlk14 idx sIns lIns hIdxLt hMiss hFresh hSlot14)
          (fun hStepLt hNoEmpCur hSl' => hStep12 true (.int .w64 curSlot) hStepLt hNoEmpCur hSl'))
      (fun hStepLt hNoEmpCur hSl' => hStep12 false (.int .w64 0#64) hStepLt hNoEmpCur hSl')
  split
  · rename_i hCondZ
    have h0 : h2Mask0 = 0#64 := (mask16_trunc32_and_self_eq_zero_iff hh2Mask0Lt).mp hCondZ
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, W.bits]
    rw [hPosEq]
    exact hBlk6_cur (fun l hl hnp v' => hChecked0 l hl (by rw [h0]; simp) hnp v')
  · rename_i hCondNZ
    have hNe : h2Mask0 ≠ 0#64 := fun h0 =>
      hCondNZ ((mask16_trunc32_and_self_eq_zero_iff hh2Mask0Lt).mpr h0)
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, W.bits]
    rw [hPosEq]
    refine X86.Entails.trans (by sep_perm :
      X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F ⊢
        TableBucketsOwn ctrl entries₁ ∗ (X86.ptsTo ctrl .full mbs ∗ F)) ?_
    exact hbInsert_innerLoop_ok hk2 hk30 hLenK hNe₁ hMaskEq hPosLt
      (fun idx oldV hIdxLt hAt =>
        X86.Entails.trans (by sep_perm :
          TableBucketsOwn ctrl entries₁ ∗ (X86.ptsTo ctrl .full mbs ∗ F) ⊢
            X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F)
          (hBlk13 idx oldV hIdxLt hAt))
      (fun hNoKeyCur =>
        X86.Entails.trans (by sep_perm :
          TableBucketsOwn ctrl entries₁ ∗ (X86.ptsTo ctrl .full mbs ∗ F) ⊢
            X86.ptsTo ctrl .full mbs ∗ TableBucketsOwn ctrl entries₁ ∗ F)
          (hBlk6_cur hNoKeyCur))
      h2Mask0.toNat h2Mask0 (Nat.le_refl _) hh2Mask0Lt hNe hSub0 hChecked0

private theorem hbInsert_outerLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctrl bucketMask val key p h2 : BitVec 64}
    {entries₁ : List Pure.BucketEntry} {m : CliMap}
    {kPow gr it sEmpty lEmpty : Nat}
    {F : X86.SepProp}
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ [])
    (hMaskEq : bucketMask = BitVec.ofNat 64 (entries₁.length - 1))
    (hInv₁ : SwissTableInv16 entries₁ gr it)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hsEmptyLt : sEmpty < entries₁.length)
    (hlEmpty16 : lEmpty < 16)
    (hEmptyAtS : groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length sEmpty) lEmpty = Pure.TAG_EMPTY)
    (hBlk13 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < entries₁.length → entries₁[idx]? = some (.full key oldV) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 13
          [.int .w64 val, .int .w64 (ctrl - (BitVec.ofNat 64 idx <<< 4))])
    (hBlk14 : ∀ (firstSlot sIns lIns : Nat),
      firstSlot < entries₁.length →
      assocLookup key m = none →
      (∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v')) →
      hbInsertProbeWitness entries₁ (Pure.fxHash key) firstSlot sIns lIns entries₁.length →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 14
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, .int .w64 (BitVec.ofNat 64 firstSlot), .int .w64 h2]) :
    ∀ (rem step : Nat) (rdxPos : BitVec 64) (hasSlot : Bool) (firstSlot : Val),
      step + rem = sEmpty →
      (rdxPos &&& bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) entries₁.length step) →
      (∀ s < step, ∀ l < 16,
        groupLaneByte16 entries₁ (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l ≠ Pure.TAG_EMPTY) →
      (∀ s < step, ∀ l < 16,
        ¬ isPadLane16 entries₁.length (probeGroupPos16 (Pure.fxHash key) entries₁.length s) l →
        ∀ v', entries₁[(probeGroupPos16 (Pure.fxHash key) entries₁.length s + l) % entries₁.length]? ≠ some (.full key v')) →
      hbInsertSlotInv entries₁ (Pure.fxHash key) step hasSlot firstSlot →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn ctrl entries₁ ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 2
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, firstSlot,
           .int .w64 (BitVec.ofNat 64 (16 * step)),
           .int .w64 (if hasSlot then 1#64 else 0#64),
           .int .w64 h2, .int .w64 rdxPos,
           .v128 (broadcastByte16 (Pure.h2Tag key)), .v128 (broadcastByte16 Pure.TAG_EMPTY)] := by
  intro rem
  induction rem with
  | zero =>
    intro step rdxPos hasSlot firstSlot hEq hPosEq hNoEmp hNoKey hSl
    exact hbInsert_blk2_oneGroup_ok hk2 hk30 hLenK hNe₁ hMaskEq hInv₁ hRef₁
      hsEmptyLt hlEmpty16 hEmptyAtS hBlk13 hBlk14
      step rdxPos hasSlot firstSlot (by omega) hPosEq hNoEmp hNoKey hSl
      (fun _ _ hLt => by omega)
  | succ r ih =>
    intro step rdxPos hasSlot firstSlot hEq hPosEq hNoEmp hNoKey hSl
    refine hbInsert_blk2_oneGroup_ok hk2 hk30 hLenK hNe₁ hMaskEq hInv₁ hRef₁
      hsEmptyLt hlEmpty16 hEmptyAtS hBlk13 hBlk14
      step rdxPos hasSlot firstSlot (by omega) hPosEq hNoEmp hNoKey hSl
      (fun hasSlot' firstSlot' _ hNoEmp' hNoKey' hSl' => ?_)
    refine ih (step + 1)
      ((BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) entries₁.length step) + BitVec.ofNat 64 (16 * step)) + 16#64)
      hasSlot' firstSlot' (by omega) ?_ hNoEmp' hNoKey' hSl'
    rw [hMaskEq, hLenK]
    exact probeGroupPos16_succ_bv (Pure.fxHash key) hk2 hk30 (by omega)

private theorem hbInsert_blk1_step
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {p ctrl bucketMask key val : BitVec 64} {r8Any : Val}
    {F : X86.SepProp}
    (hBlk2 :
      X86.ptsTo p .full (AsmCore.leBytes64 ctrl) ∗
      X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 bucketMask) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
          retK excK onExit 2
          [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key,
           .int .w64 p, r8Any,
           .int .w64 0#64, .int .w64 0#64,
           .int .w64 ((Pure.FX_SEED * key) >>> 57),
           .int .w64 (Pure.fxHash key),
           .v128 (broadcastByte16 (Pure.h2Tag key)),
           .v128 (broadcastByte16 Pure.TAG_EMPTY)]) :
    X86.ptsTo p .full (AsmCore.leBytes64 ctrl) ∗
    X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 bucketMask) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 1
        [.int .w64 val, .int .w64 key, .int .w64 p, r8Any,
         .int .w64 (Pure.FX_SEED * key), .int .w64 ((Pure.FX_SEED * key) >>> 32)] := by
  let mulVal : BitVec 64 := Pure.FX_SEED * key
  let h2 : BitVec 64 := mulVal >>> 57
  let bcastVec : BitVec 128 := broadcastByte16 (Pure.h2Tag key)
  let emptyVec : BitVec 128 := broadcastByte16 Pure.TAG_EMPTY
  have hHashEq : ((Pure.FX_SEED * key) >>> 32) ^^^ (Pure.FX_SEED * key) = Pure.fxHash key := x86_fxHash_eq key
  have hEmptyEq : ~~~0#128 = emptyVec := not_zero_128_eq_broadcast_empty
  prog_steps_block
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  let h2Ext : BitVec 64 := (h2.truncate 32).zeroExtend 64
  let v0 : BitVec 128 := h2Ext.zeroExtend 128
  let v1 : BitVec 128 := _root_.X86.computePackedInt (.punpckl .b8) v0 v0
  let v2 : BitVec 128 := _root_.X86.computeSseShuffle .pshuflw v1 0#8
  let v3 : BitVec 128 := _root_.X86.computeSseShuffle .pshufd v2 0x44#8
  have hv3Eq : v3 = bcastVec := by
    have htr : h2Ext.truncate 8 = Pure.h2Tag key := by
      dsimp only [h2Ext, h2, mulVal]
      rw [← x86_h2Tag_eq key]
      exact trunc8_zext64_trunc32 ((Pure.FX_SEED * key) >>> 57)
    simpa [v3, v2, v1, v0, bcastVec, htr] using sse2_broadcast_seq_eq h2Ext
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.int .w64 h2Ext])
    (out := .v128 v0) rfl (by
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rfl) (fun _ hr _ => hr) ?_
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 v0, .v128 v0])
    (out := .v128 v1) rfl rfl (fun _ hr _ => hr) ?_
  prog_steps_block
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 v1, .int .w8 0#8])
    (out := .v128 v2) rfl rfl (fun _ hr _ => hr) ?_
  prog_steps_block
  refine wpOps_isaRaw_eval (A := x86V4Arch) (vs := [.v128 v2, .int .w8 0x44#8])
    (out := .v128 v3) rfl rfl (fun _ hr _ => hr) ?_
  prog_steps_block 1; prog_term
  rw [hv3Eq, hEmptyEq]
  have h57Mod : 57 % 2 ^ 64 % 64 = 57 := by decide
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ↓reduceDIte, W.bits, h57Mod, hHashEq]
  exact hBlk2

private theorem hbInsert_hPos0
    {hash : BitVec 64} {h₁ : RawMapHdr} {entries₁ : List Pure.BucketEntry} {kPow : Nat}
    (hk30 : kPow ≤ 30) (hLenK : entries₁.length = 2 ^ kPow)
    (hMaskEq : h₁.bucketMask = BitVec.ofNat 64 (entries₁.length - 1)) :
    (hash &&& h₁.bucketMask) =
      BitVec.ofNat 64 (probeGroupPos16 hash entries₁.length 0) := by
  rw [hMaskEq, hLenK]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos16_zero hash (Nat.le_trans hk30 (by decide)), BitVec.toNat_ofNat]
  have hLt : probeGroupPos16 hash (2 ^ kPow) 0 < 2 ^ 64 :=
    Nat.lt_trans (probeGroupPos16_lt hash (Nat.pow_pos (by decide)) 0)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_lt hk30 (by decide)))
  exact (Nat.mod_eq_of_lt hLt).symm

private theorem hbInsert_hArgs0
    (ctrl bucketMask val key p : BitVec 64) (r8Any : Val) :
    ([.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key, .int .w64 p, r8Any,
      .int .w64 0#64, .int .w64 0#64, .int .w64 ((Pure.FX_SEED * key) >>> 57), .int .w64 (Pure.fxHash key),
      .v128 (broadcastByte16 (Pure.h2Tag key)), .v128 (broadcastByte16 Pure.TAG_EMPTY)] : List Val) =
    [.int .w64 ctrl, .int .w64 bucketMask, .int .w64 val, .int .w64 key, .int .w64 p, r8Any,
      .int .w64 (BitVec.ofNat 64 (16 * 0)), .int .w64 (if false then 1#64 else 0#64),
      .int .w64 ((Pure.FX_SEED * key) >>> 57), .int .w64 (Pure.fxHash key),
      .v128 (broadcastByte16 (Pure.h2Tag key)), .v128 (broadcastByte16 Pure.TAG_EMPTY)] := rfl

private theorem hbInsert_blk14_wire
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {p key val : BitVec 64}
    {entries entries₁ : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kPow firstSlot sIns lIns : Nat} {sc : Bool}
    (h₁ : RawMapHdr)
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30) (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ []) (hGrPos : 0 < h₁.growthLeft.toNat)
    (hItEq : h₁.items.toNat = entries₁.countP Pure.BucketEntry.isFull)
    (hCapEq : h₁.items.toNat + entries₁.countP Pure.BucketEntry.isDeleted +
      h₁.growthLeft.toNat = Pure.fullCapacity (2 ^ kPow))
    (hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hDelLe₁ : entries₁.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted)
    (hUsedLe₁ : liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget)
    (hFacts : HbMapTableFacts p h₁ entries₁.length)
    (hFirstLt : firstSlot < entries₁.length)
    (hMiss : assocLookup key m = none)
    (hFresh : ∀ (j : Nat) v', entries₁[j]? ≠ some (.full key v'))
    (hSlotInfo : hbInsertProbeWitness entries₁ (Pure.fxHash key) firstSlot sIns lIns entries₁.length) :
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        (hbInsertPostB M p key val entries m netBudget liveUsed sc ab) excK onExit 14
        [.int .w64 h₁.ctrl, .int .w64 h₁.bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, .int .w64 (BitVec.ofNat 64 firstSlot), .int .w64 ((Pure.FX_SEED * key) >>> 57)] := by
  have hAlAlign : (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat % 16 = 0 := hFacts.2.2.2.2.2.1
  have hCtrlNat : h₁.ctrl.toNat = (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + 16 * entries₁.length :=
    hFacts.2.2.2.2.2.2.1
  have hCtrlAlign : h₁.ctrl.toNat % 16 = 0 := by omega
  have hH2Trunc : ((Pure.FX_SEED * key) >>> 57).truncate 8 = Pure.h2Tag key := x86_h2Tag_eq key
  exact hbInsert_blk14_ok hk2 hLenK hFirstLt hSlotInfo
    (fun hSmall =>
      hbInsert_blk18_ok hk2 hLenK hSmall hGrPos hItEq hCapEq hCtrlAlign
        (fun insIdx oldCtrl hInsLt hSlot hOldCtrl =>
          hbInsert_blk15_ok (sIns := 0) (lIns := 0) hk2 hk30 hLenK hNe₁ hGrPos hH2Trunc hFacts hInv₁ hItEq hCapEq
            hRef₁ hDelLe₁ hUsedLe₁ hInsLt hSlot hOldCtrl hMiss hFresh (Or.inl hSmall)))
    (fun oldCtrl hSlot hOldCtrl hProbeNew =>
      hbInsert_blk15_ok hk2 hk30 hLenK hNe₁ hGrPos hH2Trunc hFacts hInv₁ hItEq hCapEq
        hRef₁ hDelLe₁ hUsedLe₁ hFirstLt hSlot hOldCtrl hMiss hFresh hProbeNew)

private theorem hbInsert_blk1_dispatch
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {p key val : BitVec 64}
    {entries entries₁ : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kPow : Nat} {sc : Bool}
    (h₁ : RawMapHdr) (r8Any : Val)
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30) (hLenK : entries₁.length = 2 ^ kPow)
    (hNe₁ : entries₁ ≠ []) (hGrPos : 0 < h₁.growthLeft.toNat)
    (hItEq : h₁.items.toNat = entries₁.countP Pure.BucketEntry.isFull)
    (hCapEq : h₁.items.toNat + entries₁.countP Pure.BucketEntry.isDeleted +
      h₁.growthLeft.toNat = Pure.fullCapacity (2 ^ kPow))
    (hNdEnt : (entries₁.filterMap Pure.BucketEntry.key?).Nodup)
    (hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hDelLe₁ : entries₁.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted)
    (hUsedLe₁ : liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget)
    (hFacts : HbMapTableFacts p h₁ entries₁.length) :
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        (hbInsertPostB M p key val entries m netBudget liveUsed sc ab) excK onExit 2
        [.int .w64 h₁.ctrl, .int .w64 h₁.bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, r8Any,
         .int .w64 0#64, .int .w64 0#64,
         .int .w64 ((Pure.FX_SEED * key) >>> 57),
         .int .w64 (Pure.fxHash key),
         .v128 (broadcastByte16 (Pure.h2Tag key)),
         .v128 (broadcastByte16 Pure.TAG_EMPTY)] := by
  have hMaskEq : h₁.bucketMask = BitVec.ofNat 64 (entries₁.length - 1) := hFacts.2.2.2.1
  have hBLe30 : entries₁.length ≤ 2 ^ 30 := by
    rw [hLenK]; exact Nat.pow_le_pow_right (by omega) hk30
  obtain ⟨sEmpty, hsEmptyLt, lEmpty, hlEmpty16, hEmptyAtS⟩ :=
    SwissTableInv16_first_empty_group hInv₁ hNe₁ (Pure.fxHash key)
  have hPos0 := hbInsert_hPos0 (hash := Pure.fxHash key) hk30 hLenK hMaskEq
  rw [hbInsert_hArgs0 h₁.ctrl h₁.bucketMask val key p r8Any]
  exact hbInsert_outerLoop_ok hk2 hk30 hLenK hNe₁ hMaskEq hInv₁ hRef₁
    hsEmptyLt hlEmpty16 hEmptyAtS
    (fun idx oldV hIdxLt hAtKey =>
      hbInsert_blk13_ok hNe₁ hBLe30 hFacts hInv₁ hNdEnt hRef₁ hDelLe₁ hUsedLe₁ hIdxLt hAtKey)
    (fun firstSlot sIns lIns hFirstLt hMiss hFresh hSlotInfo =>
      hbInsert_blk14_wire h₁ hk2 hk30 hLenK hNe₁ hGrPos hItEq hCapEq hInv₁ hRef₁ hDelLe₁ hUsedLe₁ hFacts
        hFirstLt hMiss hFresh hSlotInfo)
    sEmpty 0 (Pure.fxHash key) false r8Any (Nat.zero_add sEmpty) hPos0
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
    (fun _ hs => absurd hs (Nat.not_lt_zero _))
    (by simp [hbInsertSlotInv])

private theorem hbInsert_blk1_enter
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {retK excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {p key val : BitVec 64} {h₁ : RawMapHdr} {r8Any : Val}
    {F_mbs F_bkt F_rest : X86.SepProp}
    (hCont : F_mbs ∗ F_bkt ∗ (F_rest ∗ rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 2
        [.int .w64 h₁.ctrl, .int .w64 h₁.bucketMask, .int .w64 val, .int .w64 key,
         .int .w64 p, r8Any,
         .int .w64 0#64, .int .w64 0#64,
         .int .w64 ((Pure.FX_SEED * key) >>> 57),
         .int .w64 (Pure.fxHash key),
         .v128 (broadcastByte16 (Pure.h2Tag key)),
         .v128 (broadcastByte16 Pure.TAG_EMPTY)]) :
    F_mbs ∗ F_bkt ∗ (F_rest ∗ rawMapHdrOwn p .full h₁) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        retK excK onExit 1
        [.int .w64 val, .int .w64 key, .int .w64 p, r8Any,
         .int .w64 (Pure.FX_SEED * key), .int .w64 ((Pure.FX_SEED * key) >>> 32)] := by
  let F_blk1 : X86.SepProp :=
    X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h₁.growthLeft) ∗
    X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h₁.items) ∗
    F_mbs ∗ F_bkt ∗ F_rest
  refine X86.Entails.trans (by dsimp only [F_blk1, rawMapHdrOwn, X86.ptsToU64]; sep_perm :
    _ ⊢ X86.ptsTo p .full (AsmCore.leBytes64 h₁.ctrl) ∗
      X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h₁.bucketMask) ∗ F_blk1) ?_
  refine hbInsert_blk1_step ?_
  refine X86.Entails.trans (by dsimp only [F_blk1, rawMapHdrOwn, X86.ptsToU64]; sep_perm :
    _ ⊢ F_mbs ∗ F_bkt ∗ (F_rest ∗ rawMapHdrOwn p .full h₁)) ?_
  exact hCont

private theorem hbInsert_blk1_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {excK : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {p key val : BitVec 64}
    {entries entries₁ : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    (h₁ : RawMapHdr) (r8Any : Val)
    (hNe₁ : entries₁ ≠ [])
    (hGrPos : 0 < h₁.growthLeft.toNat)
    (hMapNe : p ≠ 0#64) (hMapAlign : p.toNat % 8 = 0) (hMapBound : p.toNat + 32 ≤ 2 ^ 64)
    (hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (hRef₁ : Pure.RefinesAssocMap entries₁ m)
    (hDelLe₁ : entries₁.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted)
    (hUsedLe₁ : liveUsed - M.liveCost entries + M.liveCost entries₁ ≤ netBudget) :
    rawMapHdrOwn p .full h₁ ∗ TableBackingOwn M.Block h₁ entries₁ ∗
      M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg hbInsertFn ab
        (hbInsertPostB M p key val entries m netBudget liveUsed sc ab) excK onExit 1
        [.int .w64 val, .int .w64 key, .int .w64 p, r8Any,
         .int .w64 (Pure.FX_SEED * key), .int .w64 ((Pure.FX_SEED * key) >>> 32)] := by
  rcases hInv₁ with ⟨rfl, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hItEq, hCapEq, hNdEnt, hProbeInv⟩
  · exact False.elim (hNe₁ rfl)
  have hInv₁ : SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat :=
    Or.inr ⟨kPow, hk2, hk30, hLenK, hItEq, hCapEq, hNdEnt, hProbeInv⟩
  have hNonEmpty₁ : entries₁.isEmpty = false := by
    cases entries₁ with
    | nil => exact False.elim (hNe₁ rfl)
    | cons _ _ => rfl
  simp only [TableBackingOwn, hNonEmpty₁, Bool.false_eq_true, ↓reduceIte]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ⌜h₁.bucketMask = BitVec.ofNat 64 (entries₁.length - 1) ∧
      h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length) ≠ 0#64 ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat % 16 = 0 ∧
      h₁.ctrl.toNat = (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + 16 * entries₁.length ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + tableAllocBytes16 entries₁.length ≤ X86.X86_USER_VA_LIMIT.toNat ∧
      (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)).toNat + tableAllocBytes16 entries₁.length ≤ 2 ^ 64⌝ ∗
    (X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      ((M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc) ∗
        rawMapHdrOwn p .full h₁))) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hMaskEq, hAlNe, hAlAlign, hCtrlNat, hAlVa, hAl64⟩ => ?_
  have hFacts : HbMapTableFacts p h₁ entries₁.length :=
    ⟨hMapNe, hMapAlign, hMapBound, hMaskEq, hAlNe, hAlAlign, hCtrlNat, hAlVa, hAl64⟩
  refine hbInsert_blk1_enter ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo h₁.ctrl .full (mirrorCtrlBytes16 entries₁.length (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      TableBucketsOwn h₁.ctrl entries₁ ∗
      (M.Block (h₁.ctrl - BitVec.ofNat 64 (16 * entries₁.length)) (tableAllocBytes16 entries₁.length) ∗
        M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries₁) 1 sc ∗
        rawMapHdrOwn p .full h₁)) ?_
  exact hbInsert_blk1_dispatch h₁ r8Any hk2 hk30 hLenK hNe₁ hGrPos hItEq hCapEq hNdEnt hInv₁ hRef₁ hDelLe₁ hUsedLe₁ hFacts

/-- Whole-atom ProofLib V5 proof of `hashbrown_insert(map, k, v) -> Option<u64>`. -/
public theorem hbInsert_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (mapPtr k v : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hCode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRRDef : pl.isUndefWeakTarget (.sym reserveRehashSym false) = false)
    (hReserveRehash : FnSpecAt runCfg (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneFnSpec M mapPtr entries m netBudget liveUsed sc 2560 tls)) :
    FnSpecAt runCfg (pl.atomAddr hbInsertAtom.id) ctx
      (hbInsertFnSpec M mapPtr k v entries m netBudget liveUsed sc 2640 tls) := by
  have hExt := insert_envCtx_ext_ok (M := M) (mapPtr := mapPtr) (entries := entries)
    (m := m) (netBudget := netBudget) (liveUsed := liveUsed) (sc := sc) (tls := tls)
    hCode hNoExt hRRDef hReserveRehash
  have hLower := hashbrown_insertLowerCert hExt
  refine FnSpec.of_wpFnTerm_ctx hLower fun ab args _ => ?_
  dsimp only [hbInsertFnSpec, hbInsertV4Spec]
  split
  · rename_i p key val a3 a4 a5
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜p = mapPtr ∧ key = k ∧ val = v ∧ InsertBudgetOk M entries netBudget liveUsed⌝ ∗
      (midAllocaRes x86V4Arch.logic hashbrown_insertCert.toMidFn.fn.allocas ab ∗
        U64MapOwn M.Block mapPtr entries m ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hp, hkey, hval, hInsBud⟩ => ?_
    subst hp; subst hkey; subst hval
    have hNoAl : midAllocaRes x86V4Arch.logic hashbrown_insertCert.toMidFn.fn.allocas ab = X86.emp := rfl
    rw [hNoAl, X86.emp_sepConj]
    -- Now step Block 0: unpack `U64MapOwn`, compute `mulVal`, `shrVal`, load `growthLeft`, branch!
    conv => lhs; simp only [U64MapOwn]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (∃ₛ h₀ : RawMapHdr,
        ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv16 entries h₀.growthLeft.toNat h₀.items.toNat ∧
          Pure.RefinesAssocMap entries m⌝ ∗
        rawMapHdrOwn p .full h₀ ∗ TableBackingOwn M.Block h₀ entries) ∗
      M.Pool netBudget liveUsed (liveTableCount entries) sc) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun h₀ => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv16 entries h₀.growthLeft.toNat h₀.items.toNat ∧
        Pure.RefinesAssocMap entries m⌝ ∗
      (rawMapHdrOwn p .full h₀ ∗ TableBackingOwn M.Block h₀ entries ∗
        M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hMapNe, hMapAlign, hMapBound, hInv₀, hRef₀⟩ => ?_
    dsimp only [wpFnTerm]
    change _ ⊢ wpBlockTerm x86V4Arch .erased
      (hbInsertEnvCtx pl M p entries m netBudget liveUsed sc) (mkCallCfg tls) hbInsertFn ab
      (hbInsertPostB M p key val entries m netBudget liveUsed sc ab)
      (hbInsertPostB M p key val entries m netBudget liveUsed sc ab)
      (fun o _ => runCfg.onExit o) 0 _
    dsimp only [rawMapHdrOwn, X86.ptsToU64]
    prog_steps_block
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    obtain ⟨hLiveLe, hUsedLe, hEmptyBud, hResizeBud⟩ := hInsBud
    by_cases hGr0 : h₀.growthLeft = 0#64
    · -- `growthLeft == 0`: Block 17 calls `reserve_rehash(p, 1, _, 1)` then jumps to Block 1!
      conv => rhs; simp only [hGr0, beq_self_eq_true, ↓reduceIte]
      -- Repack `U64MapOwn M.Block p entries m` for `reserve_rehash` call!
      have hRepack : rawMapHdrOwn p .full h₀ ∗ TableBackingOwn M.Block h₀ entries ⊢
          U64MapOwn M.Block p entries m := by
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₀)
        exact X86.pure_sepConj_intro_left ⟨hMapNe, hMapAlign, hMapBound, hInv₀, hRef₀⟩ X86.Entails.rfl
      refine X86.Entails.trans (by dsimp only [rawMapHdrOwn, X86.ptsToU64]; sep_perm :
        _ ⊢ (rawMapHdrOwn p .full h₀ ∗ TableBackingOwn M.Block h₀ entries) ∗
          M.Pool netBudget liveUsed (liveTableCount entries) sc) ?_
      refine X86.Entails.trans (X86.sepConj_mono hRepack X86.Entails.rfl) ?_
      have hRRResizeCond : reserveRehashWillResize entries = true →
          entries.length ≤ 2 ^ 29 ∧
          liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets entries)) ≤ netBudget := by
        intro hRes
        by_cases hNil : entries = []
        · subst hNil
          refine ⟨by decide, ?_⟩
          simpa [reserveRehashNextBuckets] using hEmptyBud rfl
        · have hNotEmp : entries.isEmpty = false := by
            cases entries with | nil => exact False.elim (hNil rfl) | cons _ _ => rfl
          have hGt : Pure.fullCapacity entries.length / 2 < entries.countP Pure.BucketEntry.isFull + 1 := by
            simpa [reserveRehashWillResize, hNotEmp] using hRes
          have hFullCap : entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
              Pure.fullCapacity entries.length := by
            rcases hInv₀ with ⟨hE, _, _⟩ | ⟨k0, _, _, hLen0, hIt0, hCap0, _, _⟩
            · exact False.elim (hNil hE)
            · have hGrNat0 : h₀.growthLeft.toNat = 0 := by rw [hGr0]; rfl
              rw [hLen0]; omega
          obtain ⟨hLen29, hCostDbl⟩ := hResizeBud hGt hNil hFullCap
          have ⟨_, hNextDbl⟩ := reserveRehashNextBuckets_eq_double hInv₀ hNil hLen29 hRes
          rw [hNextDbl]
          exact ⟨hLen29, hCostDbl⟩
      -- Step Block 17 (`call 1 ccSysv6`)
      prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch
        (hbInsertEnvCtx pl M p entries m netBudget liveUsed sc) (mkCallCfg tls) ab
        (fun o _ => runCfg.onExit o)
        (spec := reserveRehashOneV4Spec M p entries m netBudget liveUsed sc) ⟨rfl, rfl, rfl⟩
        (F := X86.emp) ?_ ?_
      · dsimp only [reserveRehashOneV4Spec]
        refine X86.Entails.trans ?_ (X86.sepConj_mono
          (X86.pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, hLiveLe, hUsedLe, hRRResizeCond⟩ X86.Entails.rfl)
          X86.Entails.rfl)
        sep_perm
      · intro rets
        dsimp only [reserveRehashOneV4Spec]
        change ((∃ₛ entries₁, _) ∗ X86.emp) ⊢ _
        rw [X86.sepConj_emp]
        -- Extract `(entries₁, h₁)` from `reserve_rehash` postcondition
        refine X86.sepExists_elim fun entries₁ => ?_
        refine X86.sepExists_elim fun h₁ => ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets, hLen₁, hNe₁, hGrPos₁, hNoDel₁, _, _, _, hInv₁, hRef₁⟩ => ?_
        subst hRets
        prog_steps_block 1; prog_term
        obtain ⟨hPostUsedEq, hPostUsedLe⟩ :=
          reserveRehashPostLiveUsed_eq M hLen₁ hNe₁ hLiveLe hUsedLe (fun hR => (hRRResizeCond hR).2)
        rw [hPostUsedEq]
        have h32 : 32 % 2 ^ W.w64.bits % W.w64.bits = 32 := by decide
        conv => rhs; simp only [show (5871781006564002453#64 : BitVec 64) = Pure.FX_SEED from rfl, h32]
        exact hbInsert_blk1_ok h₁ _
          hNe₁ hGrPos₁ hMapNe hMapAlign hMapBound hInv₁ hRef₁ (by omega) hPostUsedLe
    · -- `growthLeft ≠ 0`: straight to Block 1!
      have hGrF : (h₀.growthLeft == 0#64) = false := beq_eq_false_iff_ne.mpr hGr0
      simp only [hGrF, Bool.false_eq_true, ↓reduceIte]
      have hGrPos₀ : 0 < h₀.growthLeft.toNat := Classical.byContradiction fun h0 =>
        hGr0 (BitVec.eq_of_toNat_eq (by simp; omega))
      have hNe₀ : entries ≠ [] := by
        intro hNil
        have ⟨hg, _⟩ := SwissTableInv16_items_zero_of_empty hInv₀ hNil
        omega
      have hCnt1 : liveTableCount entries = 1 := by
        unfold liveTableCount
        cases entries with | nil => exact False.elim (hNe₀ rfl) | cons _ _ => rfl
      have hSameUsed : liveUsed - M.liveCost entries + M.liveCost entries = liveUsed := by omega
      rw [hCnt1]
      refine X86.Entails.trans (by dsimp only [rawMapHdrOwn, X86.ptsToU64]; rw [hSameUsed]; sep_perm :
        _ ⊢ rawMapHdrOwn p .full h₀ ∗ TableBackingOwn M.Block h₀ entries ∗
          M.Pool netBudget (liveUsed - M.liveCost entries + M.liveCost entries) 1 sc) ?_
      have h32 : 32 % 2 ^ W.w64.bits % W.w64.bits = 32 := by decide
      conv => rhs; simp only [show (5871781006564002453#64 : BitVec 64) = Pure.FX_SEED from rfl, h32]
      exact hbInsert_blk1_ok h₀ _ hNe₀ hGrPos₀ hMapNe hMapAlign hMapBound hInv₀ hRef₀
        (Nat.le_refl _) (by omega)
  · exact X86.Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.pure_sepConj_elim_left False.elim)

end CaseStudies.Hashbrown.X86
