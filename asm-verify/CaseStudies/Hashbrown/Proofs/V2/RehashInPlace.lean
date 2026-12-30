/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V2.Drop
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableWithCapacity
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16Fx

/-!
# Bucket-Slot Focus Helpers & Upstream `RawTable` Adapters (`CaseStudies.Hashbrown.Proofs.V2.RehashInPlace`)

Provides:
1. Single-slot bucket focus/unfocus spatial helpers (`TableBucketsHole`, `tableBucketsOwn_focus`,
   `tableBucketsOwn_unfocus`) and the shared `reserveRehashOneSpec` AAPCS64 contract consumed by
   `CaseStudies.Hashbrown.Proofs.V2.Insert`.
2. Thin bridges from `CaseStudies.Hashbrown.Pure` / `TableBackingOwn` to
   `VerifiedLibraries.RustStd.Pure.SwissTable` / `RawTableBackingAt`, instantiating the upstream
   ProofLib V5 templates in `VerifiedLibraries.RustStd.Proofs.Collections.{RawTableWithCapacity,
   RawTableReserveRehash16Fx}` to discharge `hb_with_capacity_ok` and `reserve_rehash_one_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Collections

/-! ## 1. Single-Slot Bucket Focus Helpers -/

/-- Single-bucket context hole in `TableBucketsPrefixOwn ctrl entries n`. -/
@[expose] def TableBucketsHole (ctrl : BitVec 64) (entries : List Pure.BucketEntry) (idx : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    if n = idx then
      TableBucketsPrefixOwn ctrl entries n
    else
      TableBucketsHole ctrl entries idx n ∗
      BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

private theorem tableBucketsPrefixOwn_congr (ctrl : BitVec 64)
    {e₁ e₂ : List Pure.BucketEntry} (n : Nat)
    (h : ∀ i : Nat, i < n → e₁[i]? = e₂[i]?) :
    TableBucketsPrefixOwn ctrl e₁ n = TableBucketsPrefixOwn ctrl e₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold TableBucketsPrefixOwn
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem getElem?_set_eq_local {α : Type}
    (xs : List α) (idx j : Nat) (v : α) (h : idx < xs.length) :
    (xs.set idx v)[j]? = if idx = j then some v else xs[j]? := by
  induction xs generalizing idx j with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp
    | succ idx =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.length_cons] at h
        have hrec := ih idx j (by omega)
        simp only [List.set_cons_succ, List.getElem?_cons_succ, hrec]
        by_cases heq : idx = j <;> simp [heq]

private theorem tableBucketsPrefixOwn_focus_set (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) {idx : Nat} (hidx_len : idx < entries.length)
    (e' : Pure.BucketEntry) (n : Nat) (h : idx < n) :
    TableBucketsPrefixOwn ctrl entries n =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx_len) ∗
        TableBucketsHole ctrl entries idx n) ∧
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx n) =
      TableBucketsPrefixOwn ctrl (entries.set idx e') n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold TableBucketsPrefixOwn TableBucketsHole
    by_cases heq : n = idx
    · subst heq
      have hget : entries[n]? = some (entries[n]'hidx_len) := List.getElem?_eq_getElem hidx_len
      have hset_n : (entries.set n e')[n]? = some e' := by
        rw [getElem?_set_eq_local entries n n e' hidx_len]; simp
      have hpref :
          TableBucketsPrefixOwn ctrl entries n =
            TableBucketsPrefixOwn ctrl (entries.set n e') n :=
        tableBucketsPrefixOwn_congr ctrl n fun i hi => by
          rw [getElem?_set_eq_local entries n i e' hidx_len]
          have hne : n ≠ i := by omega
          simp [hne]
      simp only [↓reduceIte, hget, hset_n, Option.getD]
      exact ⟨by sep_perm, by rw [hpref]; sep_perm⟩
    · have hrec := ih (by omega)
      have hset_n : (entries.set idx e')[n]? = entries[n]? := by
        rw [getElem?_set_eq_local entries idx n e' hidx_len]
        have hne : idx ≠ n := fun h' => heq h'.symm
        simp [hne]
      simp only [heq, ↓reduceIte, hset_n]
      exact ⟨by rw [hrec.1]; sep_perm, by rw [← hrec.2]; sep_perm⟩

theorem tableBucketsOwn_focus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx) ∗
        TableBucketsHole ctrl entries idx entries.length) :=
  (tableBucketsPrefixOwn_focus_set ctrl entries hidx .empty entries.length hidx).1

theorem tableBucketsOwn_unfocus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) (e' : Pure.BucketEntry) :
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx entries.length) =
      TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn
  rw [List.length_set]
  exact (tableBucketsPrefixOwn_focus_set ctrl entries hidx e' entries.length hidx).2

/-! ## 2. Shared `reserve_rehash(mapPtr, 1, _, 1)` ABI Specification (`reserveRehashOneSpec`) -/

/-- AAPCS64 contract for `RawTable::reserve_rehash(mapPtr, additional=1, _, Fallibility::Infallible=1)`
    called by `hashbrown_insert` when `growthLeft = 0`:
    transitions `U64MapOwn` (`entries = []` or `countP isFull + countP isDeleted = fullCapacity`)
    to an allocated, tombstone-free table `(entries₁, h₁)` refining `m` with `entries₁ ≠ []` and
    `0 < h₁.growthLeft.toNat`, updating `pool`'s `liveUsed` and `liveTableCount`. -/
@[expose] def reserveRehashOneSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + Nat.max mallocStackNeed freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧
      rb.x1 = 1#64 ∧
      rb.x3 = 1#64 ∧
      (entries = [] ∨
        entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
          Pure.fullCapacity entries.length) ∧
      InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
    U64MapOwn block mapPtr entries m ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ _ =>
    ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
      ⌜entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        Pure.RefinesAssocMap entries₁ m⌝ ∗
      rawMapHdrOwn mapPtr .full h₁ ∗
      TableBackingOwn block h₁ entries₁ ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc

#derive_abi_frames reserveRehashOneSpec

/-! ## 3. Pure & Spatial Bridges (`Hashbrown.Pure` ↔ `RustStd.Pure.SwissTable`) -/

private abbrev StdEntry :=
  VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry (BitVec 64) (BitVec 64)

private abbrev StdState :=
  VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState (BitVec 64) (BitVec 64)

private def toStdEntry : Pure.BucketEntry → StdEntry
  | .empty => .empty
  | .deleted => .deleted
  | .full k v => .full k v

private def ofStdEntry : StdEntry → Pure.BucketEntry
  | .empty => .empty
  | .deleted => .deleted
  | .full k v => .full k v

private theorem ofStdEntry_toStdEntry (e : Pure.BucketEntry) :
    ofStdEntry (toStdEntry e) = e := by cases e <;> rfl

private theorem toStdEntry_ofStdEntry (e : StdEntry) :
    toStdEntry (ofStdEntry e) = e := by cases e <;> rfl

private theorem map_ofStdEntry_toStdEntry (es : List Pure.BucketEntry) :
    (es.map toStdEntry).map ofStdEntry = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ofStdEntry_toStdEntry, ih]

private theorem map_toStdEntry_ofStdEntry (es : List StdEntry) :
    (es.map ofStdEntry).map toStdEntry = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [toStdEntry_ofStdEntry, ih]

private theorem toStdEntry_ctrlByte (e : Pure.BucketEntry) :
    (toStdEntry e).ctrlByte VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64 = e.ctrlByte := by
  cases e with
  | empty => rfl
  | deleted => rfl
  | full k v =>
    dsimp only [toStdEntry, VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.ctrlByte,
      Pure.BucketEntry.ctrlByte, Pure.h2Tag, Pure.fxState, Pure.FX_SEED]
    exact VerifiedLibraries.RustStd.Pure.SwissTable.h2Tag_fxHash64 k

private theorem map_ctrlByte_toStd (es : List Pure.BucketEntry) :
    (es.map toStdEntry).map
      (VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.ctrlByte
        VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64) =
      es.map Pure.BucketEntry.ctrlByte := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [toStdEntry_ctrlByte, ih]

private theorem countP_isFull_toStd (es : List Pure.BucketEntry) :
    (es.map toStdEntry).countP VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isFull =
      es.countP Pure.BucketEntry.isFull := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.map_cons, List.countP_cons, toStdEntry, Pure.BucketEntry.isFull,
      VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte, ih]

private theorem countP_isDeleted_toStd (es : List Pure.BucketEntry) :
    (es.map toStdEntry).countP VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isDeleted =
      es.countP Pure.BucketEntry.isDeleted := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.map_cons, List.countP_cons, toStdEntry, Pure.BucketEntry.isDeleted,
      VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filterMap_key?_toStd (es : List Pure.BucketEntry) :
    (es.map toStdEntry).filterMap VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.key? =
      es.filterMap Pure.BucketEntry.key? := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.map_cons, List.filterMap_cons, toStdEntry, Pure.BucketEntry.key?,
      VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.key?, ih]

private theorem fullCapacity_eq_std (n : Nat) :
    Pure.fullCapacity n = VerifiedLibraries.RustStd.Pure.SwissTable.bucketToGrowthLeft n := rfl

private theorem nextPow2BucketsAux_eq_std (fuel acc cap : Nat) :
    Pure.nextPow2BucketsAux fuel acc cap =
      VerifiedLibraries.RustStd.Pure.SwissTable.nextPow2BucketsAux fuel acc cap := by
  induction fuel generalizing acc with
  | zero => rfl
  | succ f ih =>
    unfold Pure.nextPow2BucketsAux VerifiedLibraries.RustStd.Pure.SwissTable.nextPow2BucketsAux
    split
    · rfl
    · exact ih _

private theorem capacityToBuckets_eq_std (cap : Nat) :
    Pure.capacityToBuckets cap =
      VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets cap := by
  unfold Pure.capacityToBuckets VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact nextPow2BucketsAux_eq_std 30 32 cap

private theorem mirrorCtrlBytes_eq_std (buckets : Nat) (primary : List (BitVec 8)) :
    Pure.mirrorCtrlBytes buckets primary =
      VerifiedLibraries.RustStd.Pure.SwissTable.mirrorCtrlBytes buckets primary := rfl

private theorem tableAllocBytes_eq_std (buckets : Nat) :
    Pure.tableAllocBytes buckets =
      VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 buckets := by
  rw [VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes_16_8]; rfl

private theorem groupLaneByte_eq_std (es : List Pure.BucketEntry) (pos lane : Nat) :
    Pure.groupLaneByte es pos lane =
      VerifiedLibraries.RustStd.Pure.SwissTable.groupLaneByte
        ((es.map toStdEntry).map
          (VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.ctrlByte
            VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64)) pos lane := by
  rw [map_ctrlByte_toStd]
  unfold Pure.groupLaneByte VerifiedLibraries.RustStd.Pure.SwissTable.groupLaneByte
  simp only [List.length_map, List.getElem?_map]
  rfl

private theorem getElem?_toStd_full_iff (es : List Pure.BucketEntry) (idx : Nat) (k v : BitVec 64) :
    (es.map toStdEntry)[idx]? = some (.full k v) ↔ es[idx]? = some (.full k v) := by
  rw [List.getElem?_map]
  cases es[idx]? with
  | none => simp
  | some e => cases e <;> simp [toStdEntry]

private theorem swissTableInv_iff_std (es : List Pure.BucketEntry) (gl items : Nat) :
    Pure.SwissTableInv es gl items ↔
      VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.Inv
        VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        ⟨es.map toStdEntry, gl, items⟩ := by
  unfold Pure.SwissTableInv VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.Inv
  simp only [List.map_eq_nil_iff, List.length_map, countP_isFull_toStd, countP_isDeleted_toStd,
    filterMap_key?_toStd, fullCapacity_eq_std,
    VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.laneByte,
    VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.ctrlBytes]
  constructor
  · rintro (h | ⟨k, hk2, hk30, hlen, hit, hcap, hnd, hprobe⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, hk2, hk30, hlen, hit, hcap, hnd, ?_⟩
      intro idx key val hget
      obtain ⟨step, lane, hst, hln, h4, hmod, hne⟩ :=
        hprobe idx key val ((getElem?_toStd_full_iff es idx key val).mp hget)
      refine ⟨step, lane, hst, hln, h4, hmod, fun s l hs hl => ?_⟩
      rw [← groupLaneByte_eq_std]
      exact hne s l hs hl
  · rintro (h | ⟨k, hk2, hk30, hlen, hit, hcap, hnd, hprobe⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, hk2, hk30, hlen, hit, hcap, hnd, ?_⟩
      intro idx key val hget
      obtain ⟨step, lane, hst, hln, h4, hmod, hne⟩ :=
        hprobe idx key val ((getElem?_toStd_full_iff es idx key val).mpr hget)
      refine ⟨step, lane, hst, hln, h4, hmod, fun s l hs hl => ?_⟩
      rw [groupLaneByte_eq_std]
      exact hne s l hs hl

private theorem bucketSlotOwn_eq_swissBucketAt (addr : BitVec 64) (e : Pure.BucketEntry) :
    BucketSlotOwn addr e = SwissBucketAt 16 u64KvEntryRep addr (toStdEntry e) := by
  cases e with
  | empty => rfl
  | deleted => rfl
  | full k v =>
    dsimp only [BucketSlotOwn, toStdEntry, SwissBucketAt]
    exact (u64KvEntryRep_eq_ptsTo16 addr k v).symm

private theorem tableBucketsPrefixOwn_eq_swissBelowFrom (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) :
    ∀ n : Nat, n ≤ entries.length →
      TableBucketsPrefixOwn ctrl entries n =
        SwissBucketsBelowFrom 16 u64KvEntryRep ctrl 0 ((entries.take n).map toStdEntry)
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < entries.length := by omega
    have htake : entries.take (n + 1) = entries.take n ++ [entries[n]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    have hlen_take : ((entries.take n).map toStdEntry).length = n := by
      rw [List.length_map, List.length_take_of_le (by omega)]
    unfold TableBucketsPrefixOwn
    rw [tableBucketsPrefixOwn_eq_swissBelowFrom ctrl entries n (by omega),
      List.getElem?_eq_getElem hlt, Option.getD_some,
      htake, List.map_append, List.map_singleton,
      SwissBucketsBelowFrom_append, Nat.zero_add, hlen_take,
      SwissBucketsBelowFrom_cons, SwissBucketsBelowFrom_nil, sepConj_emp,
      bucketSlotOwn_eq_swissBucketAt]
    rfl

private theorem tableBucketsOwn_eq_swissBelowAt (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) :
    TableBucketsOwn ctrl entries =
      SwissBucketsBelowAt 16 u64KvEntryRep ctrl (entries.map toStdEntry) := by
  unfold TableBucketsOwn SwissBucketsBelowAt
  rw [tableBucketsPrefixOwn_eq_swissBelowFrom ctrl entries entries.length (Nat.le_refl _),
    List.take_length]

private def hbValidAlloc (p : BitVec 64) (req : Nat) : Prop :=
  p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT

private def toRawTableHdr (h : RawMapHdr) : RawTableHdr :=
  ⟨h.ctrl, h.bucketMask, h.growthLeft, h.items⟩

private def ofRawTableHdr (h : RawTableHdr) : RawMapHdr :=
  ⟨h.ctrl, h.bucketMask, h.growthLeft, h.items⟩

private theorem tableBackingOwn_to_rawTableBackingAt (block : BitVec 64 → Nat → SepProp)
    (h : RawMapHdr) (entries : List Pure.BucketEntry) :
    TableBackingOwn block h entries ⊢
      RawTableBackingAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block (toRawTableHdr h) (entries.map toStdEntry) := by
  unfold TableBackingOwn RawTableBackingAt toRawTableHdr hbValidAlloc
  cases entries with
  | nil =>
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
    exact Entails.rfl
  | cons e es =>
    have hisE1 : (e :: es).isEmpty = false := rfl
    have hisE2 : ((e :: es).map toStdEntry).isEmpty = false := rfl
    simp only [hisE1, hisE2, Bool.false_eq_true, ↓reduceIte, List.length_map,
      ← tableAllocBytes_eq_std, map_ctrlByte_toStd, ← mirrorCtrlBytes_eq_std,
      ← tableBucketsOwn_eq_swissBelowAt]
    refine pure_sepConj_elim_left fun ⟨hmask, _, _, hne, h16, _, hva, _⟩ => ?_
    refine pure_sepConj_intro_left ⟨hmask, ⟨hne, h16, hva⟩, by bv_omega⟩ Entails.rfl

private theorem rawTableBackingAt_to_tableBackingOwn (block : BitVec 64 → Nat → SepProp)
    (h : RawTableHdr) (entries : List Pure.BucketEntry) :
    RawTableBackingAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block h (entries.map toStdEntry) ⊢
      TableBackingOwn block (ofRawTableHdr h) entries := by
  unfold TableBackingOwn RawTableBackingAt ofRawTableHdr hbValidAlloc
  cases entries with
  | nil =>
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
    exact Entails.rfl
  | cons e es =>
    have hisE1 : (e :: es).isEmpty = false := rfl
    have hisE2 : ((e :: es).map toStdEntry).isEmpty = false := rfl
    simp only [hisE1, hisE2, Bool.false_eq_true, ↓reduceIte, List.length_map,
      ← tableAllocBytes_eq_std, map_ctrlByte_toStd, ← mirrorCtrlBytes_eq_std,
      ← tableBucketsOwn_eq_swissBelowAt]
    refine pure_sepConj_elim_left fun ⟨hmask, ⟨hne, h16, hva⟩, hctrl_add⟩ => ?_
    have hva64 : (h.ctrl - BitVec.ofNat 64 (16 * (e :: es).length)).toNat +
        Pure.tableAllocBytes (e :: es).length ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hva; omega
    have hreq_def : Pure.tableAllocBytes (e :: es).length = 17 * (e :: es).length + 8 := rfl
    have hctrl_nat : h.ctrl.toNat =
        (h.ctrl - BitVec.ofNat 64 (16 * (e :: es).length)).toNat + 16 * (e :: es).length := by
      conv => lhs; rw [hctrl_add]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hgl_eq : h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat :=
      BitVec.eq_of_toNat_eq (by simp)
    have hit_eq : h.items = BitVec.ofNat 64 h.items.toNat :=
      BitVec.eq_of_toNat_eq (by simp)
    exact pure_sepConj_intro_left ⟨hmask, hgl_eq, hit_eq, hne, h16, hctrl_nat, hva, hva64⟩
      Entails.rfl

private theorem refinesAssocMap_replicate_empty (n : Nat) :
    Pure.RefinesAssocMap (List.replicate n Pure.BucketEntry.empty) [] := by
  refine ⟨by simp, ?_, fun k v => ?_⟩
  · induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, Pure.BucketEntry.isFull, ih]
  · constructor
    · intro h; simp [Pure.assocLookup] at h
    · rintro ⟨idx, hget⟩
      by_cases hlt : idx < n
      · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate] at hget
        cases hget
      · rw [List.getElem?_eq_none (by simp; omega)] at hget
        cases hget

private theorem hbEmptyCtrlDataAtom_emptyCtrlAt {pl : LinkPlacement}
    (hpl_app : HashbrownAppPlacement pl) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      EmptyCtrlAt (pl.atomAddr hbEmptyCtrlDataAtom.id) := by
  unfold EmptyCtrlAt
  refine pure_sepConj_intro_left
    ⟨hpl_app.empty_ctrl_nonnull, hpl_app.empty_ctrl_align, hpl_app.empty_ctrl_bound⟩ ?_
  have heq : hbEmptyCtrlDataAtom.bytes =
      List.replicate 8 VerifiedLibraries.RustStd.Pure.SwissTable.TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

/-! ## 4. `hashbrown_with_capacity` Adapter (`hb_with_capacity_ok`) -/

private def hbWithCapacityTargets : RawTableWithCapacity16Targets where
  emptyCtrl := .atom hbEmptyCtrlDataAtom.id 0
  noAllocShim := .sym rustNoAllocShimSym false
  alloc := .sym rustAllocSym false
  memset := .sym "memset" false
  capOverflow :=
    .sym "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility17capacity_overflow" false
  allocErr :=
    .sym "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility9alloc_err" false

private theorem abiCallOk_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec target : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec)
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb') :
    AbiCallOk onExit entry ctx target :=
  AbiCallOk.conseq hneed hpre hpost hok

private theorem hbWithCapacityAtom_matches :
    isRawTableWithCapacity16Atom hbWithCapacityAtom hbWithCapacityTargets = true := by
  decide +kernel

/-- Public symbol-level proof of `hashbrown_with_capacity` matching
    `HashbrownMapOps.with_capacity_ok`, instantiating upstream `RawTableWithCapacity`. -/
@[fn_spec "hashbrown_with_capacity"]
theorem hb_with_capacity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr "hashbrown_with_capacity") ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed) := by
  rw [hpl_app.sym_hb_with_cap]
  let allocOps := RawTableAllocOnlyOps.ofHashbrownTableAlloc m ta ctx rustNoAllocShimSym rustAllocSym
    (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
    (fun nb lu lt sc' => rust_alloc_table_ok m ta nb lu lt sc' hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
  let b : TablePoolBudget :=
    { netBudget := netBudget, liveUsed := liveUsed, liveTables := 0, stdoutCredit := sc }
  have htgt_noalloc : pl.resolveTarget hbWithCapacityTargets.noAllocShim 0 =
      pl.symAddr rustNoAllocShimSym := by
    simp [hbWithCapacityTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have htgt_alloc : pl.resolveTarget hbWithCapacityTargets.alloc 0 =
      pl.symAddr rustAllocSym := by
    simp [hbWithCapacityTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have hmemset' : AbiCallOk onExit (pl.resolveTarget hbWithCapacityTargets.memset 0) ctx
      MuslRust.memsetUninitSpec := by
    simpa [hbWithCapacityTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hmemset
  have hraw := raw_table_with_capacity_16_atom_ok_no_veneers
    u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
    allocOps hbWithCapacityTargets hbWithCapacityAtom hbWithCapacityAtom_matches hcode
    hpl_app.ven_hb_with_cap_shim hpl_app.ven_hb_with_cap_alloc hpl_app.ven_hb_with_cap_memset
    hpl_app.ven_hb_with_cap_ovf hpl_app.ven_hb_with_cap_err
    Entails.rfl htgt_noalloc htgt_alloc hmemset' mapPtr cap b MaxWithCapacity
  have hempty_at : ctx ⊢ EmptyCtrlAt (pl.resolveTarget hbWithCapacityTargets.emptyCtrl 0) := by
    have hres : pl.resolveTarget hbWithCapacityTargets.emptyCtrl 0 = pl.atomAddr hbEmptyCtrlDataAtom.id := by
      simp [hbWithCapacityTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [hres]
    exact Entails.trans hempty (hbEmptyCtrlDataAtom_emptyCtrlAt hpl_app)
  have hnoempty := rawTableWithCapacity_elim_emptyCtrl
    16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
    allocOps (pl.resolveTarget hbWithCapacityTargets.emptyCtrl 0) mapPtr cap b MaxWithCapacity
    hempty_at hraw
  refine abiCallOk_conseq hnoempty (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [hbWithCapacitySpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx8, hcap_max, hne, hal, hbnd, hbud⟩ => ?_
    have hcap_bound : cap.toNat ≤ 7 * 2 ^ 27 := by unfold MaxWithCapacity at hcap_max; omega
    have hcap_or : cap = 0#64 ∨ allocOps.CanAlloc b
        (VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8
          (VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets cap.toNat)) := by
      by_cases h0 : cap = 0#64
      · exact Or.inl h0
      · right
        have hpos : 1 ≤ cap.toNat := by
          by_cases hz : cap.toNat = 0
          · exact absurd (BitVec.eq_of_toNat_eq hz) h0
          · omega
        obtain ⟨k, hk2, hk30, hbk, _, _⟩ :=
          VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets_spec hpos hcap_bound
        have hne_rep : (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty).isEmpty = false := by
          rw [capacityToBuckets_eq_std, hbk]
          have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
          cases hn : 2 ^ k with
          | zero => omega
          | succ _ => rfl
        have hcost : liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) =
            Pure.tableAllocCost (VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8
              (VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets cap.toNat)) := by
          unfold liveTableCost
          rw [hne_rep]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_replicate,
            capacityToBuckets_eq_std, tableAllocBytes_eq_std]
        refine ⟨⟨k, hk2, hk30, ?_⟩, by dsimp only [b]; omega, by rw [← hcost]; exact hbud⟩
        rw [hbk, ← tableAllocBytes_eq_std]
    exact pure_sepConj_intro_left ⟨hx8, hx0, hcap_max, hcap_bound, hne, hal, hbnd, hcap_or⟩ Entails.rfl
  · dsimp only [hbWithCapacitySpec, rawTableWithCapacitySpec]
    refine sepConj_mono ?_ ?_
    · unfold RawTableAt U64MapOwn
      refine sepExists_elim fun h => ?_
      refine pure_sepConj_elim_left fun ⟨hne, hal, hbnd, hgl, hit, hinv⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ (ofRawTableHdr h))
      have hrep_eq :
          (VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.replicateEmpty
            (VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets cap.toNat)).entries =
            (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty).map toStdEntry := by
        simp [VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.replicateEmpty,
          capacityToBuckets_eq_std, List.map_replicate, toStdEntry]
      have hinv' : Pure.SwissTableInv
          (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty)
          (ofRawTableHdr h).growthLeft.toNat (ofRawTableHdr h).items.toNat := by
        rw [swissTableInv_iff_std]
        dsimp only [ofRawTableHdr]
        rw [← hrep_eq, hgl, hit]
        exact hinv
      refine pure_sepConj_intro_left
        ⟨hne, hal, hbnd, hinv', refinesAssocMap_replicate_empty _⟩ ?_
      refine sepConj_mono Entails.rfl ?_
      rw [hrep_eq]
      exact rawTableBackingAt_to_tableBackingOwn m.Block h _
    · dsimp only [allocOps, RawTableAllocOnlyOps.ofHashbrownTableAlloc,
        rawTableWithCapacityAfterPool, b]
      by_cases h0 : cap = 0#64
      · simp only [h0, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
        have hbk0 : Pure.capacityToBuckets 0 = 0 := rfl
        simp only [hbk0, List.replicate_zero, liveTableCost, liveTableCount, List.isEmpty_nil,
          ↓reduceIte, Nat.add_zero]
        exact Entails.rfl
      · simp only [h0, ↓reduceIte]
        have hpos : 1 ≤ cap.toNat := by
          by_cases hz : cap.toNat = 0
          · exact absurd (BitVec.eq_of_toNat_eq hz) h0
          · omega
        have hbk_pos : 0 < Pure.capacityToBuckets cap.toNat := by
          rw [capacityToBuckets_eq_std]
          unfold VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets
          split
          · omega
          · split
            · omega
            · split
              · omega
              · split
                · omega
                · have haux : ∀ fuel acc c, 0 < acc →
                      0 < VerifiedLibraries.RustStd.Pure.SwissTable.nextPow2BucketsAux fuel acc c := by
                    intro fuel
                    induction fuel with
                    | zero => intro acc _ ha; exact ha
                    | succ f ih =>
                      intro acc c ha
                      unfold VerifiedLibraries.RustStd.Pure.SwissTable.nextPow2BucketsAux
                      split
                      · exact ha
                      · exact ih (2 * acc) c (by omega)
                  exact haux 30 32 cap.toNat (by omega)
        have hne_rep :
            (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty).isEmpty = false := by
          cases hn : Pure.capacityToBuckets cap.toNat with
          | zero => omega
          | succ _ => rfl
        unfold liveTableCost liveTableCount
        rw [hne_rep]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_replicate,
          capacityToBuckets_eq_std, tableAllocBytes_eq_std]
        exact Entails.rfl

/-! ## 5. `RawTable::reserve_rehash` Adapter (`reserve_rehash_one_sym_ok`) -/

private def hbReserveRehashTargets : RawTableReserveRehash16FxTargets where
  noAllocShim := .sym rustNoAllocShimSym false
  alloc := .sym rustAllocSym false
  memset := .sym "memset" false
  dealloc := .sym rustDeallocSym false
  memmove := .sym "memmove" false
  capOverflow :=
    .sym "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility17capacity_overflow" false
  allocErr :=
    .sym "_RNvMNtCs89ugn4b1LpI_9hashbrown3rawNtB2_11Fallibility9alloc_err" false

private theorem hbReserveRehashAtom_matches :
    isRawTableReserveRehash16FxAtom reserveRehashAtom hbReserveRehashTargets = true := by
  decide +kernel

private def toStdState (entries : List Pure.BucketEntry) : StdState :=
  let items := entries.countP Pure.BucketEntry.isFull
  let del := entries.countP Pure.BucketEntry.isDeleted
  { entries := entries.map toStdEntry
    growthLeft := Pure.fullCapacity entries.length - items - del
    items := items }

private theorem inv_determines_stdState {entries : List Pure.BucketEntry} {gl items : Nat}
    (hinv : Pure.SwissTableInv entries gl items) :
    gl = (toStdState entries).growthLeft ∧ items = (toStdState entries).items := by
  dsimp only [toStdState]
  rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨k, _, _, hlen, hit, hcap, _, _⟩
  · exact ⟨rfl, rfl⟩
  · rw [hlen]; exact ⟨by omega, hit⟩

private theorem refinesAssocMap_of_stdPost {entries : List Pure.BucketEntry} {mapM : CliMap}
    {st' : StdState}
    (href : Pure.RefinesAssocMap entries mapM)
    (hinv' : st'.Inv VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64)
    (hne' : st'.entries ≠ [])
    (hit' : st'.items = (toStdState entries).items)
    (hkv' : ∀ (k v : BitVec 64),
      (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
        (∃ i : Nat, (toStdState entries).entries[i]? = some (.full k v))) :
    Pure.RefinesAssocMap (st'.entries.map ofStdEntry) mapM := by
  rcases href with ⟨hnd, hcnt, hlk⟩
  have hcnt' : (st'.entries.map ofStdEntry).countP Pure.BucketEntry.isFull = mapM.length := by
    have hstd_cnt : st'.entries.countP VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isFull =
        st'.items := by
      rcases hinv' with ⟨hnil, _, _⟩ | ⟨_, _, _, _, hit_eq, _, _, _⟩
      · exact absurd hnil hne'
      · exact hit_eq.symm
    have hmap_cnt : (st'.entries.map ofStdEntry).countP Pure.BucketEntry.isFull =
        st'.entries.countP VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isFull := by
      rw [← countP_isFull_toStd, map_toStdEntry_ofStdEntry]
    rw [hmap_cnt, hstd_cnt, hit']
    exact hcnt
  refine ⟨hnd, hcnt', fun k v => ?_⟩
  rw [hlk k v]
  constructor
  · rintro ⟨idx, hget⟩
    have hstd : (toStdState entries).entries[idx]? = some (.full k v) :=
      (getElem?_toStd_full_iff entries idx k v).mpr hget
    obtain ⟨j, hj⟩ := (hkv' k v).mpr ⟨idx, hstd⟩
    refine ⟨j, ?_⟩
    have h1 : ((st'.entries.map ofStdEntry).map toStdEntry)[j]? = some (.full k v) := by
      rw [map_toStdEntry_ofStdEntry]; exact hj
    exact (getElem?_toStd_full_iff (st'.entries.map ofStdEntry) j k v).mp h1
  · rintro ⟨j, hj⟩
    have hj_std : st'.entries[j]? = some (.full k v) := by
      have h1 := (getElem?_toStd_full_iff (st'.entries.map ofStdEntry) j k v).mpr hj
      rwa [map_toStdEntry_ofStdEntry] at h1
    obtain ⟨idx, hidx⟩ := (hkv' k v).mp ⟨j, hj_std⟩
    exact ⟨idx, (getElem?_toStd_full_iff entries idx k v).mp hidx⟩

private theorem tableAllocCost_76 : Pure.tableAllocCost 76 = 0 := by decide

private theorem buckets_eq_of_tableAllocBytes_eq {b1 b2 : Nat}
    (h : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 b1 = Pure.tableAllocBytes b2) :
    b1 = b2 := by
  rw [VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes_16_8] at h
  change 17 * b1 + 8 = 17 * b2 + 8 at h
  omega

/-- Wrap a `RawTableAllocOps` with an extra pure `req = targetReq` tag on `Block` (used for the
    grow-from-empty and in-place rehash branches where only one block size can ever appear). -/
private def tagSingleReqAllocOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (baseOps : RawTableAllocOps TablePoolBudget onExit pl)
    (targetReq : Nat) (allowAlloc : Bool) :
    RawTableAllocOps TablePoolBudget onExit pl where
  Ctx := baseOps.Ctx
  Pool := baseOps.Pool
  Block p req := baseOps.Block p req ∗ ⌜req = targetReq⌝
  ValidAlloc := baseOps.ValidAlloc
  validAlloc_basic := baseOps.validAlloc_basic
  CanAlloc b req := allowAlloc = true ∧ baseOps.CanAlloc b req ∧ req = targetReq
  afterAlloc := baseOps.afterAlloc
  noAllocSym := baseOps.noAllocSym
  allocSym := baseOps.allocSym
  mallocStackNeed := baseOps.mallocStackNeed
  no_alloc_shim_ok := baseOps.no_alloc_shim_ok
  rust_alloc_ok b req hcan := by
    rcases hcan with ⟨_, hbase, hreq⟩
    subst hreq
    refine AbiCallOk.conseq
      (spec := rawTableAllocSpec baseOps.Pool baseOps.Block baseOps.ValidAlloc baseOps.afterAlloc
        b req baseOps.mallocStackNeed)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
      (baseOps.rust_alloc_ok b req hbase)
    dsimp only [rawTableAllocSpec]
    refine sepExists_elim fun p => ?_
    refine Entails.trans ?_ (sepExists_intro _ p)
    refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
    refine sepConj_mono_left _ (pure_sepConj_intro_right rfl Entails.rfl)
  CanDealloc _ _ := False
  afterDealloc := baseOps.afterDealloc
  deallocSym := baseOps.deallocSym
  freeStackNeed := baseOps.freeStackNeed
  rust_dealloc_ok _ _ _ _ h := False.elim h

/-- Wrap a `RawTableAllocOps` with an exclusive ghost token `ghostExclNat γ 0` transferred from the
    old `oldReq` block into `Pool` upon `__rust_dealloc`, so the surviving postcondition block
    cannot have size `oldReq` and must have size `newReq`. -/
private def tagResizeAllocOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (baseOps : RawTableAllocOps TablePoolBudget onExit pl)
    (γ : GName) (oldReq newReq : Nat) (hne_req : newReq ≠ oldReq) :
    RawTableAllocOps (TablePoolBudget × Bool) onExit pl where
  Ctx := baseOps.Ctx
  Pool st := baseOps.Pool st.1 ∗ (if st.2 then ghostExclNat γ 0 else emp)
  Block p req := baseOps.Block p req ∗ (if req = oldReq then ghostExclNat γ 0 else ⌜req = newReq⌝)
  ValidAlloc := baseOps.ValidAlloc
  validAlloc_basic := baseOps.validAlloc_basic
  CanAlloc st req := baseOps.CanAlloc st.1 req ∧ req = newReq
  afterAlloc st req := (baseOps.afterAlloc st.1 req, st.2)
  noAllocSym := baseOps.noAllocSym
  allocSym := baseOps.allocSym
  mallocStackNeed := baseOps.mallocStackNeed
  no_alloc_shim_ok := baseOps.no_alloc_shim_ok
  rust_alloc_ok st req hcan := by
    rcases hcan with ⟨hbase, hreq⟩
    subst hreq
    have hfr := AbiCallOk.frame (if st.2 then ghostExclNat γ 0 else emp)
      (baseOps.rust_alloc_ok st.1 req hbase)
    refine abiCallOk_conseq hfr (Nat.le_refl _) (fun _ => ?_) (fun _ rb' => ?_)
    · dsimp only [AbiSpec.frame, rawTableAllocSpec]; sep_perm
    · dsimp only [AbiSpec.frame, rawTableAllocSpec]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun p => ?_
      refine Entails.trans ?_ (sepExists_intro _ p)
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = p ∧ baseOps.ValidAlloc p req⌝ ∗ baseOps.Block p req ∗ ptsToUninit p req ∗
        (baseOps.Pool (baseOps.afterAlloc st.1 req) ∗ (if st.2 then ghostExclNat γ 0 else emp))) ?_
      refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
      refine sepConj_mono_left _ ?_
      simp only [hne_req, ↓reduceIte]
      exact pure_sepConj_intro_right trivial Entails.rfl
  CanDealloc st req := baseOps.CanDealloc st.1 req ∧ req = oldReq ∧ st.2 = false
  afterDealloc st req := (baseOps.afterDealloc st.1 req, true)
  deallocSym := baseOps.deallocSym
  freeStackNeed := baseOps.freeStackNeed
  rust_dealloc_ok st ptr req hv hcan := by
    rcases hcan with ⟨hbase, hreq, hfls⟩
    subst hreq
    have hfr := AbiCallOk.frame (ghostExclNat γ 0)
      (baseOps.rust_dealloc_ok st.1 ptr req hv hbase)
    refine abiCallOk_conseq hfr (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [AbiSpec.frame, rawTableDeallocSpec]
      simp only [↓reduceIte, hfls, Bool.false_eq_true, sepConj_emp]
      sep_perm
    · dsimp only [AbiSpec.frame, rawTableDeallocSpec]
      simp only [↓reduceIte]
      exact Entails.rfl

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec target : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec)
    (P : MachineRegs → Prop)
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ ⌜P rb⌝ ∗ spec.pre rb)
    (hpost : ∀ rb rb', P rb → spec.post rb rb' ⊢ target.post rb rb') :
    AbiCallOk onExit entry ctx target := by
  rw [AbiCallOk.def_iff]
  intro rb spCap hsp hle
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜P rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗ spec.pre rb)) ?_
  refine Reaches.pure_left fun hp => ?_
  refine Reaches.mono_post ?_ ((AbiCallOk.def_iff.mp hok) rb spCap hsp (Nat.le_trans hneed hle))
  intro pc'
  refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hp)))

private theorem pack_reserveRehash_post
    {block : BitVec 64 → Nat → SepProp}
    {mapPtr : BitVec 64} {entries : List Pure.BucketEntry} {mapM : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    {pool : Nat → Nat → Nat → Bool → SepProp}
    {st' : StdState}
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hne' : st'.entries ≠ [])
    (hadd' : 1 ≤ st'.growthLeft)
    (hdel' : st'.entries.countP VerifiedLibraries.RustStd.Pure.SwissTable.BucketEntry.isDeleted = 0)
    (hit' : st'.items = (toStdState entries).items)
    (hkv' : ∀ (k v : BitVec 64),
      (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
        (∃ i : Nat, (toStdState entries).entries[i]? = some (.full k v)))
    (hbud_post : liveUsed - liveTableCost entries + liveTableCost (st'.entries.map ofStdEntry) ≤ netBudget)
    (b_lu b_lt : Nat)
    (hlu : b_lu = liveUsed - liveTableCost entries + liveTableCost (st'.entries.map ofStdEntry))
    (hlt : b_lt = liveTableCount (st'.entries.map ofStdEntry)) :
    RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
      hbValidAlloc block mapPtr st' ∗ pool netBudget b_lu b_lt sc ⊢
    ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
      ⌜entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        Pure.RefinesAssocMap entries₁ mapM⌝ ∗
      rawMapHdrOwn mapPtr .full h₁ ∗
      TableBackingOwn block h₁ entries₁ ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc := by
  subst hlu hlt
  unfold RawTableAt
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun h => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      h.growthLeft.toNat = st'.growthLeft ∧ h.items.toNat = st'.items ∧
      st'.Inv VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64⌝ ∗
    (rawTableHdrOwn mapPtr .full h ∗
      RawTableBackingAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block h st'.entries ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost (st'.entries.map ofStdEntry))
        (liveTableCount (st'.entries.map ofStdEntry)) sc)) ?_
  refine pure_sepConj_elim_left fun ⟨ht1, ht2, ht3, hgl1, hit1, hinv'⟩ => ?_
  let entries₁ := st'.entries.map ofStdEntry
  refine Entails.trans ?_ (sepExists_intro _ entries₁)
  refine Entails.trans ?_ (sepExists_intro _ (ofRawTableHdr h))
  have hne₁ : entries₁ ≠ [] := by
    intro hn; exact hne' (List.map_eq_nil_iff.mp hn)
  have hdel₁ : entries₁.countP Pure.BucketEntry.isDeleted = 0 := by
    rw [← countP_isDeleted_toStd]
    dsimp only [entries₁]
    rw [map_toStdEntry_ofStdEntry]
    exact hdel'
  have hinv₁ : Pure.SwissTableInv entries₁ (ofRawTableHdr h).growthLeft.toNat
      (ofRawTableHdr h).items.toNat := by
    rw [swissTableInv_iff_std]
    dsimp only [entries₁, ofRawTableHdr]
    rw [map_toStdEntry_ofStdEntry, hgl1, hit1]
    exact hinv'
  have href₁ : Pure.RefinesAssocMap entries₁ mapM :=
    refinesAssocMap_of_stdPost href_old hinv' hne' hit' hkv'
  refine pure_sepConj_intro_left
    ⟨hne₁, by dsimp [ofRawTableHdr]; omega, hdel₁, hbud_post, ht1, ht2, ht3, hinv₁, href₁⟩ ?_
  refine sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl)
  have hback_rw : st'.entries = entries₁.map toStdEntry := (map_toStdEntry_ofStdEntry _).symm
  rw [hback_rw]
  exact rawTableBackingAt_to_tableBackingOwn block h entries₁

private theorem strip_tagged_rawTableAt
    {block : BitVec 64 → Nat → SepProp}
    {tag : Nat → SepProp}
    {mapPtr : BitVec 64} {st' : StdState} (hne' : st'.entries ≠ []) :
    RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc (fun p req => block p req ∗ tag req) mapPtr st' ⊢
      RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block mapPtr st' ∗
      tag (VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st'.buckets) := by
  unfold RawTableAt
  refine sepExists_elim fun h => ?_
  have hisE : st'.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne'
  rw [sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ h)
  simp only [RawTableBackingAt, hisE, Bool.false_eq_true, ↓reduceIte,
    VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.buckets]
  sep_perm

private theorem attach_tagged_rawTableAt
    {block : BitVec 64 → Nat → SepProp}
    {tag : Nat → SepProp}
    {mapPtr : BitVec 64} {st : StdState} (hne : st.entries ≠ []) :
    (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block mapPtr st ∗
      tag (VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st.buckets)) ⊢
      RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc (fun p req => block p req ∗ tag req) mapPtr st := by
  unfold RawTableAt
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun h => ?_
  have hisE : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  refine Entails.trans ?_ (sepExists_intro _ h)
  simp only [RawTableBackingAt, hisE, Bool.false_eq_true, ↓reduceIte,
    VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.buckets]
  sep_perm

private theorem u64MapOwn_to_rawTableAt (block : BitVec 64 → Nat → SepProp)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap) :
    U64MapOwn block mapPtr entries mapM ⊢
      ⌜Pure.RefinesAssocMap entries mapM ∧
        Pure.SwissTableInv entries (toStdState entries).growthLeft (toStdState entries).items⌝ ∗
      RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
        hbValidAlloc block mapPtr (toStdState entries) := by
  unfold U64MapOwn RawTableAt
  refine sepExists_elim fun h => ?_
  refine pure_sepConj_elim_left fun ⟨hne, hal, hbnd, hinv, href⟩ => ?_
  obtain ⟨hgl, hit⟩ := inv_determines_stdState hinv
  have hinv_std : (toStdState entries).Inv VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64 := by
    have := (swissTableInv_iff_std entries (toStdState entries).growthLeft (toStdState entries).items).mp
      (by rwa [← hgl, ← hit])
    exact this
  refine pure_sepConj_intro_left ⟨href, by rwa [← hgl, ← hit]⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ (toRawTableHdr h))
  refine pure_sepConj_intro_left ⟨hne, hal, hbnd, hgl, hit, hinv_std⟩ ?_
  exact sepConj_mono Entails.rfl (tableBackingOwn_to_rawTableBackingAt block h entries)

/-- Public symbol-level `@[fn_spec]` contract for `RawTable::reserve_rehash(mapPtr, 1, _, 1)`,
    discharging `hreserve` in `hb_insert_with_reserve_ok` via upstream `RawTableReserveRehash16Fx`. -/
@[fn_spec "_RINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1F_"]
theorem reserve_rehash_one_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_reserve_rehash]
  let baseOps := RawTableAllocOps.ofHashbrownTableAlloc m ta ctx
    rustNoAllocShimSym rustAllocSym rustDeallocSym
    (rust_no_alloc_shim_in_ctx hpl_app hshim_noalloc)
    (fun nb lu lt sc' => rust_alloc_table_ok m ta nb lu lt sc' hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx)
    (fun ptr req nb lu lt sc' => rust_dealloc_table_ok m ta ptr req nb lu lt sc' hpl_rs hpl_app
      hshim_dealloc hrdl_dealloc hm_ctx)
  let st := toStdState entries
  let b : TablePoolBudget :=
    { netBudget := netBudget, liveUsed := liveUsed, liveTables := liveTableCount entries,
      stdoutCredit := sc }
  have htgt_noalloc : pl.resolveTarget hbReserveRehashTargets.noAllocShim 0 =
      pl.symAddr rustNoAllocShimSym := by
    simp [hbReserveRehashTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have htgt_alloc : pl.resolveTarget hbReserveRehashTargets.alloc 0 =
      pl.symAddr rustAllocSym := by
    simp [hbReserveRehashTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have htgt_dealloc : pl.resolveTarget hbReserveRehashTargets.dealloc 0 =
      pl.symAddr rustDeallocSym := by
    simp [hbReserveRehashTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have hmemset' : AbiCallOk onExit (pl.resolveTarget hbReserveRehashTargets.memset 0) ctx
      MuslRust.memsetUninitSpec := by
    simpa [hbReserveRehashTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hmemset
  have hmemmove' : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget hbReserveRehashTargets.memmove 0) ctx
        (MuslRust.memmoveSpec .full dstBs srcBs) := by
    simpa [hbReserveRehashTargets, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hmemmove
  by_cases hnil : entries = []
  · -- Branch 1: Grow from empty (`entries = []` → `4` buckets, `req = 76`, `tableAllocCost 76 = 0`)
    subst hnil
    let ops := tagSingleReqAllocOps baseOps 76 true
    have hraw := raw_table_reserve_rehash_16_fx_atom_ok_no_veneers
      ops hbReserveRehashTargets reserveRehashAtom hbReserveRehashAtom_matches hcode
      hpl_app.ven_rehash_shim hpl_app.ven_rehash_alloc hpl_app.ven_rehash_memset
      hpl_app.ven_rehash_cap_ovf hpl_app.ven_rehash_dealloc hpl_app.ven_rehash_alloc_err
      hpl_app.ven_rehash_memmove
      Entails.rfl htgt_noalloc htgt_alloc htgt_dealloc hmemset' hmemmove' mapPtr 1#64 st b
    refine abiCallOk_conseq_pure hraw
      (fun _ => Pure.RefinesAssocMap [] mapM ∧ liveUsed ≤ netBudget) (Nat.le_refl _) ?_ ?_
    · intro rb
      dsimp only [reserveRehashOneSpec, rawTableReserveRehashSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx3, _, hbud⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ (u64MapOwn_to_rawTableAt m.Block mapPtr [] mapM)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜Pure.RefinesAssocMap [] mapM ∧
          Pure.SwissTableInv [] (toStdState []).growthLeft (toStdState []).items⌝ ∗
        RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
          hbValidAlloc m.Block mapPtr st ∗
        ta.Pool netBudget liveUsed (liveTableCount []) sc) ?_
      refine pure_sepConj_elim_left fun ⟨href, _⟩ => ?_
      have hrbud : ReserveRehashBudgetOk 16 ops st (1#64).toNat b := by
        refine ⟨by decide, fun _ => ?_⟩
        dsimp only []
        have h1 : (1#64).toNat = 1 := rfl
        have hnc : reserveRehashNewCap st 1 = 1 := rfl
        have hnb : VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets 1 = 4 := rfl
        have hreq : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 4 = 76 := by
          rw [VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes_16_8]
        rw [h1, hnc, hnb, hreq]
        refine ⟨by decide, ?_, fun h => False.elim (h rfl)⟩
        refine ⟨rfl, ⟨⟨2, by decide, by decide, rfl⟩, by dsimp only [b, liveTableCount]; decide, ?_⟩, rfl⟩
        dsimp only [b]; rw [tableAllocCost_76, Nat.add_zero]
        exact hbud.2.1
      refine pure_sepConj_intro_left ⟨href, hbud.2.1⟩
        (pure_sepConj_intro_left ⟨hx0, hx1, hx3, hrbud⟩ ?_)
      refine sepConj_mono ?_ Entails.rfl
      unfold RawTableAt RawTableBackingAt
      exact Entails.rfl
    · intro _ _ ⟨href, hlu_le⟩
      dsimp only [reserveRehashOneSpec, rawTableReserveRehashSpec]
      refine sepExists_elim fun st' => ?_
      refine pure_sepConj_elim_left fun ⟨hne', hadd', hdel', hit', _, _, hkv'⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ (strip_tagged_rawTableAt hne')) ?_
      dsimp only [ops, tagSingleReqAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
        RawTableAllocOnlyOps.ofHashbrownTableAlloc]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st'.buckets = 76⌝ ∗
        (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
          hbValidAlloc m.Block mapPtr st' ∗
        ta.Pool (reserveRehashAfterPool 16 ops st (1#64).toNat b).netBudget
          (reserveRehashAfterPool 16 ops st (1#64).toNat b).liveUsed
          (reserveRehashAfterPool 16 ops st (1#64).toNat b).liveTables
          (reserveRehashAfterPool 16 ops st (1#64).toNat b).stdoutCredit)) ?_
      refine pure_sepConj_elim_left fun hreq_eq => ?_
      have hbk4 : st'.buckets = 4 := buckets_eq_of_tableAllocBytes_eq (b2 := 4) hreq_eq
      have hne1 : (st'.entries.map ofStdEntry).isEmpty = false := by
        cases he : st'.entries with | nil => exact absurd he hne' | cons _ _ => rfl
      have hcost1 : liveTableCost (st'.entries.map ofStdEntry) = 0 := by
        simp only [liveTableCost, hne1, Bool.false_eq_true, ↓reduceIte, List.length_map]
        change Pure.tableAllocCost (Pure.tableAllocBytes st'.buckets) = 0
        rw [hbk4]; exact tableAllocCost_76
      have hcnt1 : liveTableCount (st'.entries.map ofStdEntry) = 1 := by
        simp only [liveTableCount, hne1, Bool.false_eq_true, ↓reduceIte]
      have hafter : reserveRehashAfterPool 16 ops st (1#64).toNat b =
          { netBudget := netBudget, liveUsed := liveUsed + 0, liveTables := 1, stdoutCredit := sc } := by
        unfold reserveRehashAfterPool
        have h1 : (1#64).toNat = 1 := rfl
        have hnc : reserveRehashNewCap st 1 = 1 := rfl
        have hnb : VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets 1 = 4 := rfl
        have hreq : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 4 = 76 := by
          rw [VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes_16_8]
        rw [h1, hnc, hnb, hreq]
        simp only [st, toStdState, List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ops, tagSingleReqAllocOps, baseOps,
          RawTableAllocOps.ofHashbrownTableAlloc, RawTableAllocOnlyOps.ofHashbrownTableAlloc,
          b, liveTableCount, tableAllocCost_76]
      rw [hafter]
      exact pack_reserveRehash_post href hne' hadd' hdel' hit' hkv'
        (by rw [hcost1]; simp [liveTableCost]; exact hlu_le)
        (liveUsed + 0) 1
        (by rw [hcost1]; simp [liveTableCost])
        (by rw [hcnt1])
  · -- Non-empty `entries ≠ []`: split on in-place rehash vs. resize
    by_cases hip : st.items + 1 ≤ VerifiedLibraries.RustStd.Pure.SwissTable.fullCapacity st.buckets / 2
    · -- Branch 2: In-place rehash (`entries ≠ []`, `items + 1 ≤ fullCapacity / 2`, no alloc/dealloc)
      let oldReq := Pure.tableAllocBytes entries.length
      let ops := tagSingleReqAllocOps baseOps oldReq false
      have hraw := raw_table_reserve_rehash_16_fx_atom_ok_no_veneers
        ops hbReserveRehashTargets reserveRehashAtom hbReserveRehashAtom_matches hcode
        hpl_app.ven_rehash_shim hpl_app.ven_rehash_alloc hpl_app.ven_rehash_memset
        hpl_app.ven_rehash_cap_ovf hpl_app.ven_rehash_dealloc hpl_app.ven_rehash_alloc_err
        hpl_app.ven_rehash_memmove
        Entails.rfl htgt_noalloc htgt_alloc htgt_dealloc hmemset' hmemmove' mapPtr 1#64 st b
      have hne_st : st.entries ≠ [] := by
        intro h; exact hnil (List.map_eq_nil_iff.mp h)
      refine abiCallOk_conseq_pure hraw
        (fun _ => Pure.RefinesAssocMap entries mapM ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget)
        (Nat.le_refl _) ?_ ?_
      · intro rb
        dsimp only [reserveRehashOneSpec, rawTableReserveRehashSpec]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx3, _, hbud⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ (u64MapOwn_to_rawTableAt m.Block mapPtr entries mapM)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜Pure.RefinesAssocMap entries mapM ∧
            Pure.SwissTableInv entries st.growthLeft st.items⌝ ∗
          RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
            hbValidAlloc m.Block mapPtr st ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) ?_
        refine pure_sepConj_elim_left fun ⟨href, _⟩ => ?_
        have hrbud : ReserveRehashBudgetOk 16 ops st (1#64).toNat b :=
          ⟨by decide, fun hnot => False.elim (hnot ⟨hne_st, hip⟩)⟩
        refine pure_sepConj_intro_left ⟨href, hbud.1, hbud.2.1⟩
          (pure_sepConj_intro_left ⟨hx0, hx1, hx3, hrbud⟩ ?_)
        refine sepConj_mono ?_ Entails.rfl
        have hreq_eq : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st.buckets =
            oldReq := by
          dsimp only [st, toStdState, VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.buckets,
            oldReq]
          rw [List.length_map, ← tableAllocBytes_eq_std]
        refine Entails.trans ?_ (attach_tagged_rawTableAt (tag := fun r => ⌜r = oldReq⌝) hne_st)
        exact pure_sepConj_intro_right hreq_eq Entails.rfl
      · intro _ _ ⟨href, hcost_le, hlu_le⟩
        dsimp only [reserveRehashOneSpec, rawTableReserveRehashSpec]
        refine sepExists_elim fun st' => ?_
        refine pure_sepConj_elim_left fun ⟨hne', hadd', hdel', hit', _, _, hkv'⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ (strip_tagged_rawTableAt hne')) ?_
        dsimp only [ops, tagSingleReqAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
          RawTableAllocOnlyOps.ofHashbrownTableAlloc]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st'.buckets = oldReq⌝ ∗
          (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
            hbValidAlloc m.Block mapPtr st' ∗
          ta.Pool (reserveRehashAfterPool 16 ops st (1#64).toNat b).netBudget
            (reserveRehashAfterPool 16 ops st (1#64).toNat b).liveUsed
            (reserveRehashAfterPool 16 ops st (1#64).toNat b).liveTables
            (reserveRehashAfterPool 16 ops st (1#64).toNat b).stdoutCredit)) ?_
        refine pure_sepConj_elim_left fun hreq_eq => ?_
        have hbk_eq : st'.buckets = entries.length := buckets_eq_of_tableAllocBytes_eq hreq_eq
        have hisE_st : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_st
        have hafter : reserveRehashAfterPool 16 ops st (1#64).toNat b = b := by
          unfold reserveRehashAfterPool
          have h1 : (1#64).toNat = 1 := rfl
          rw [h1, hisE_st]
          simp [hip]
        rw [hafter]
        have hlen1 : (st'.entries.map ofStdEntry).length = entries.length := by
          rw [List.length_map]; exact hbk_eq
        have hcost1 : liveTableCost (st'.entries.map ofStdEntry) = liveTableCost entries := by
          unfold liveTableCost
          have hne_o : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
          have hne_n : (st'.entries.map ofStdEntry).isEmpty = false := by
            cases he : st'.entries with | nil => exact absurd he hne' | cons _ _ => rfl
          simp only [hne_o, hne_n, Bool.false_eq_true, ↓reduceIte, hlen1]
        have hcnt1 : liveTableCount (st'.entries.map ofStdEntry) = liveTableCount entries :=
          liveTableCount_of_length_eq hlen1
        exact pack_reserveRehash_post href hne' hadd' hdel' hit' hkv'
          (by dsimp only [b]; rw [hcost1]; omega)
          liveUsed (liveTableCount entries)
          (by rw [hcost1]; omega)
          (by rw [hcnt1])
    · -- Branch 3: Resize (`entries ≠ []`, `fullCapacity / 2 < items + 1`, doubling `2^k → 2^(k+1)`)
      let oldReq := Pure.tableAllocBytes entries.length
      let newReq := Pure.tableAllocBytes (2 * entries.length)
      have hne_st : st.entries ≠ [] := by
        intro h; exact hnil (List.map_eq_nil_iff.mp h)
      have hlen_pos : 0 < entries.length := by
        cases entries with | nil => exact absurd rfl hnil | cons _ _ => simp
      have hne_req : newReq ≠ oldReq := by
        dsimp only [newReq, oldReq, Pure.tableAllocBytes]; omega
      rw [AbiCallOk.def_iff]
      intro rb spCap hsp hle
      -- Allocate a fresh exclusive ghost token `γ` to track deallocation of the `oldReq` block.
      refine reaches_bupd_replace
        (hpull := (by sep_perm : _ ⊢
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗
            (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
              m.mallocStackNeed m.freeStackNeed).pre rb) ∗ emp))
        (hupd := ghostExclNat_alloc 0) ?_
      rw [sepExists_sepConj_right]
      refine Reaches.exists_left fun γ => ?_
      let ops := tagResizeAllocOps baseOps γ oldReq newReq hne_req
      have hraw := raw_table_reserve_rehash_16_fx_atom_ok_no_veneers
        ops hbReserveRehashTargets reserveRehashAtom hbReserveRehashAtom_matches hcode
        hpl_app.ven_rehash_shim hpl_app.ven_rehash_alloc hpl_app.ven_rehash_memset
        hpl_app.ven_rehash_cap_ovf hpl_app.ven_rehash_dealloc hpl_app.ven_rehash_alloc_err
        hpl_app.ven_rehash_memmove
        Entails.rfl htgt_noalloc htgt_alloc htgt_dealloc hmemset' hmemmove' mapPtr 1#64 st (b, false)
      -- Move `ghostExclNat γ 0` into `RawTableAt`'s `oldReq` block and call `hraw`.
      refine Reaches.mono_pre (by
        dsimp only [reserveRehashOneSpec]
        sep_perm : _ ⊢
        ⌜rb.x0 = mapPtr ∧ rb.x1 = 1#64 ∧ rb.x3 = 1#64 ∧
          (entries = [] ∨
            entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
              Pure.fullCapacity entries.length) ∧
          InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
        (U64MapOwn m.Block mapPtr entries mapM ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc ∗ ghostExclNat γ 0))) ?_
      refine Reaches.pure_left fun ⟨hx0, hx1, hx3, hfull_or_nil, hbud⟩ => ?_
      refine Reaches.mono_pre
        (sepConj_mono_left _ (u64MapOwn_to_rawTableAt m.Block mapPtr entries mapM)) ?_
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ⌜Pure.RefinesAssocMap entries mapM ∧
          Pure.SwissTableInv entries st.growthLeft st.items⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗
          (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
            hbValidAlloc m.Block mapPtr st ∗ ghostExclNat γ 0) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
      refine Reaches.pure_left fun ⟨href, hinv⟩ => ?_
      obtain ⟨k0, hk0_2, hk0_30, hlen0, hit0, hcap0, _, _⟩ :
          ∃ k0 : Nat, 2 ≤ k0 ∧ k0 ≤ 30 ∧ entries.length = 2 ^ k0 ∧
            st.items = entries.countP Pure.BucketEntry.isFull ∧
            st.items + entries.countP Pure.BucketEntry.isDeleted + st.growthLeft =
              Pure.fullCapacity (2 ^ k0) ∧
            (entries.filterMap Pure.BucketEntry.key?).Nodup ∧ True := by
        rcases hinv with ⟨hn, _, _⟩ | ⟨k0, h1, h2, h3, h4, h5, h6, _⟩
        · exact absurd hn hnil
        · exact ⟨k0, h1, h2, h3, h4, h5, h6, trivial⟩
      have hfull_eq : entries.countP Pure.BucketEntry.isFull +
          entries.countP Pure.BucketEntry.isDeleted = Pure.fullCapacity entries.length :=
        hfull_or_nil.resolve_left hnil
      have hlt_half : Pure.fullCapacity entries.length / 2 <
          entries.countP Pure.BucketEntry.isFull + 1 := by
        dsimp only [st, toStdState, VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.buckets,
          VerifiedLibraries.RustStd.Pure.SwissTable.fullCapacity] at hip
        rw [List.length_map, ← fullCapacity_eq_std] at hip
        omega
      obtain ⟨hlen29, hbud_new⟩ := hbud.2.2 hlt_half hnil hfull_eq
      have hk0_29 : k0 ≤ 29 := by
        by_cases h : k0 ≤ 29
        · exact h
        · have h30 : 30 ≤ k0 := by omega
          have : 2 ^ 30 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by omega) h30
          omega
      have hst_bk : st.buckets = 2 ^ k0 := by
        dsimp only [st, toStdState, VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState.buckets]
        rw [List.length_map, hlen0]
      have hnewCap_eq : reserveRehashNewCap st 1 =
          VerifiedLibraries.RustStd.Pure.SwissTable.bucketToGrowthLeft (2 ^ k0) + 1 := by
        unfold reserveRehashNewCap
        rw [hst_bk, ← fullCapacity_eq_std]
        change max (st.items + 1) (Pure.fullCapacity (2 ^ k0) + 1) = Pure.fullCapacity (2 ^ k0) + 1
        omega
      have hnewBk_eq : VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets
          (reserveRehashNewCap st 1) = 2 ^ (k0 + 1) := by
        rw [hnewCap_eq]
        exact VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets_double hk0_2 hk0_29
      have h2mul : 2 ^ (k0 + 1) = 2 * entries.length := by
        rw [hlen0, Nat.pow_succ, Nat.mul_comm]
      have hnewReq_eq : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8
          (VerifiedLibraries.RustStd.Pure.SwissTable.capacityToBuckets
            (reserveRehashNewCap st 1)) = newReq := by
        rw [hnewBk_eq, h2mul, ← tableAllocBytes_eq_std]
      have holdReq_eq : VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st.buckets =
          oldReq := by
        rw [hst_bk, ← hlen0, ← tableAllocBytes_eq_std]
      have hcnt_old : liveTableCount entries = 1 := by
        have hne_o : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
        simp [liveTableCount, hne_o]
      have hcost_old : liveTableCost entries = Pure.tableAllocCost oldReq := by
        have hne_o : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
        simp [liveTableCost, hne_o, oldReq]
      have hrbud : ReserveRehashBudgetOk 16 ops st (1#64).toNat (b, false) := by
        refine ⟨by decide, fun _ => ?_⟩
        dsimp only []
        have h1 : (1#64).toNat = 1 := rfl
        rw [h1, hnewReq_eq, holdReq_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [hnewCap_eq, ← fullCapacity_eq_std]
          have hpow29 : 2 ^ k0 ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hk0_29
          unfold Pure.fullCapacity
          split
          · omega
          · split <;> omega
        · refine ⟨⟨⟨k0 + 1, by omega, by omega, by dsimp [newReq]; rw [h2mul]⟩, ?_, hbud_new⟩, rfl⟩
          dsimp only [b]; rw [hcnt_old]; omega
        · intro _
          refine ⟨⟨⟨k0, hk0_2, hk0_30, by dsimp [oldReq]; rw [hlen0]⟩, ?_, ?_, hbud_new⟩, rfl, rfl⟩
          · dsimp only [ops, tagResizeAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
              RawTableAllocOnlyOps.ofHashbrownTableAlloc, b]; rw [hcnt_old]; omega
          · dsimp only [ops, tagResizeAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
              RawTableAllocOnlyOps.ofHashbrownTableAlloc, b]; rw [← hcost_old]; have := hbud.1; omega
      have hreaches := (AbiCallOk.def_iff.mp hraw) rb spCap hsp hle
      refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hreaches)
      · intro pc'
        refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        dsimp only [rawTableReserveRehashSpec, reserveRehashOneSpec]
        refine sepExists_elim fun st' => ?_
        refine pure_sepConj_elim_left fun ⟨hne', hadd', hdel', hit', _, _, hkv'⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ (strip_tagged_rawTableAt hne')) ?_
        have hisE_st : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_st
        have hpool_eq :
            ops.Pool (reserveRehashAfterPool 16 ops st (1#64).toNat (b, false)) =
              (ta.Pool netBudget (liveUsed + Pure.tableAllocCost newReq - Pure.tableAllocCost oldReq)
                1 sc ∗ ghostExclNat γ 0) := by
          unfold reserveRehashAfterPool
          have h1 : (1#64).toNat = 1 := rfl
          rw [h1, hisE_st]
          simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not.mpr hip,
            Bool.false_eq_true, ↓reduceIte, hnewReq_eq, holdReq_eq]
          dsimp only [ops, tagResizeAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
            RawTableAllocOnlyOps.ofHashbrownTableAlloc, b]
          simp only [↓reduceIte, hcnt_old]
        rw [hpool_eq]
        dsimp only [baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
          RawTableAllocOnlyOps.ofHashbrownTableAlloc]
        by_cases hbad :
            VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st'.buckets = oldReq
        · simp only [hbad, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢
            (ghostExclNat γ 0 ∗ ghostExclNat γ 0) ∗
              (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
                hbValidAlloc m.Block mapPtr st' ∗
              ta.Pool netBudget (liveUsed + Pure.tableAllocCost newReq - Pure.tableAllocCost oldReq)
                1 sc)) ?_
          refine Entails.trans (sepConj_mono_left _ (ghostExclNat_disjoint γ 0 0)) ?_
          exact pure_sepConj_elim_left False.elim
        · simp only [hbad, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st'.buckets = newReq⌝ ∗
            (RawTableAt 16 u64KvEntryRep VerifiedLibraries.RustStd.Pure.SwissTable.fxHash64
              hbValidAlloc m.Block mapPtr st' ∗
              ta.Pool netBudget (liveUsed + Pure.tableAllocCost newReq - Pure.tableAllocCost oldReq)
                1 sc) ∗
            ghostExclNat γ 0) ?_
          refine pure_sepConj_elim_left fun hreq_eq => ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          have hbk_eq : st'.buckets = 2 * entries.length := buckets_eq_of_tableAllocBytes_eq hreq_eq
          have hne1 : (st'.entries.map ofStdEntry).isEmpty = false := by
            cases he : st'.entries with | nil => exact absurd he hne' | cons _ _ => rfl
          have hcost1 : liveTableCost (st'.entries.map ofStdEntry) = Pure.tableAllocCost newReq := by
            unfold liveTableCost
            rw [hne1]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
            change Pure.tableAllocCost (Pure.tableAllocBytes st'.buckets) = _
            rw [hbk_eq]
          have hcnt1 : liveTableCount (st'.entries.map ofStdEntry) = 1 := by
            unfold liveTableCount; rw [hne1]; rfl
          have hcost_le_lu : Pure.tableAllocCost oldReq ≤ liveUsed := by
            rw [← hcost_old]; exact hbud.1
          have hbud_new' : liveUsed + Pure.tableAllocCost newReq ≤ netBudget := hbud_new
          exact pack_reserveRehash_post href hne' hadd' hdel' hit' hkv'
            (by rw [hcost_old, hcost1]; omega)
            (liveUsed + Pure.tableAllocCost newReq - Pure.tableAllocCost oldReq) 1
            (by rw [hcost_old, hcost1]; omega)
            (by rw [hcnt1])
      · dsimp only [rawTableReserveRehashSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine pure_sepConj_intro_left ⟨hx0, hx1, hx3, hrbud⟩ ?_
        refine sepConj_mono ?_ ?_
        · have htag_eq :
              (if VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st.buckets = oldReq
               then ghostExclNat γ 0
               else ⌜VerifiedLibraries.RustStd.Pure.SwissTable.tableAllocBytes 16 8 st.buckets = newReq⌝) =
              ghostExclNat γ 0 := by
            rw [holdReq_eq]; simp
          rw [← htag_eq]
          exact attach_tagged_rawTableAt
            (tag := fun r => if r = oldReq then ghostExclNat γ 0 else ⌜r = newReq⌝) hne_st
        · dsimp only [ops, tagResizeAllocOps, baseOps, RawTableAllocOps.ofHashbrownTableAlloc,
            RawTableAllocOnlyOps.ofHashbrownTableAlloc, b]
          simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
          exact Entails.rfl

end CaseStudies.Hashbrown.Proofs.V2

end
