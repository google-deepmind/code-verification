/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps

/-!
# Pure Hash-Table Insertion Models for LLVM `libc++` `<__hash_table>`

ISA-free pure functional models and invariant-preservation theorems for:
1. Unique-key insertion (`__emplace_unique`): bucket-array and node-chain updates preserving
   `HashBucketsWf`, `HashConsistentWith`, `List.Perm`, length, `hashLastPtr`, and `List.find?`.
2. Multi-key insertion (`__node_insert_multi_prepare` and `__node_insert_multi`): bucket-chain scan,
   predecessor splitting, bucket-array and node-chain updates preserving `HashBucketsWf`,
   `EqualKeysContiguous`, `HashConsistentWith`, `List.Perm`, and `hashLastPtr`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Unique-Key Insertion (`__emplace_unique`) Pure Model -/

/-- Low-level bucket-array update produced by `__emplace_unique` after splicing `newPtr`
    into bucket `ch` (given table `sentinel = thisPtr + 16`, current `headPtr`, and `oldHeadHash`). -/
@[expose] public def emplaceUniqueBucketsRaw
    (sentinel newPtr bc headPtr oldHeadHash ch : BitVec 64)
    (buckets : List (BitVec 64)) : List (BitVec 64) :=
  if buckets.getD ch.toNat 0#64 != 0#64 then
    buckets
  else
    let b1 := buckets.set ch.toNat sentinel
    if headPtr == 0#64 then b1
    else b1.set (constrainHash oldHeadHash bc).toNat newPtr

/-- Pure bucket-array update for `__emplace_unique` inserting a node with `(newPtr, newHash)`
    into a table whose node chain is `ns`. -/
@[expose] public def emplaceUniqueBuckets {α : Type}
    (bc sentinel newPtr newHash : BitVec 64)
    (buckets : List (BitVec 64)) (ns : List α) (hashOf : α → BitVec 64) : List (BitVec 64) :=
  let ch := (constrainHash newHash bc).toNat
  if buckets.getD ch 0#64 != 0#64 then
    buckets
  else
    match ns with
    | [] => buckets.set ch sentinel
    | n0 :: _ => (buckets.set ch sentinel).set (constrainHash (hashOf n0) bc).toNat newPtr

/-- Pure node-chain update for `__emplace_unique`: prepends `newNode` when its bucket is absent,
    or inserts `newNode` at the head of its bucket run when non-empty. -/
@[expose] public def emplaceUniqueChain {α : Type}
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (ns : List α) : List α :=
  let ch := (constrainHash (hashOf newNode) bc).toNat
  let pre := ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat != ch)
  let rest := ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != ch)
  match rest with
  | [] => newNode :: ns
  | _ => pre ++ newNode :: rest

public theorem emplaceUniqueBucketsRaw_eq {α : Type}
    {bc sentinel newPtr newHash headPtr oldHeadHash : BitVec 64}
    {buckets : List (BitVec 64)} {ns : List α} {ptrOf hashOf : α → BitVec 64}
    (hhead : match ns with
      | [] => headPtr = 0#64
      | n0 :: _ => headPtr = ptrOf n0 ∧ ptrOf n0 ≠ 0#64 ∧ oldHeadHash = hashOf n0) :
    emplaceUniqueBucketsRaw sentinel newPtr bc headPtr oldHeadHash (constrainHash newHash bc) buckets =
      emplaceUniqueBuckets bc sentinel newPtr newHash buckets ns hashOf := by
  unfold emplaceUniqueBucketsRaw emplaceUniqueBuckets
  dsimp only []
  split
  · rfl
  · cases ns with
    | nil => simp [hhead]
    | cons n0 rest =>
      obtain ⟨rfl, hne0, rfl⟩ := hhead
      simp [hne0]

public theorem emplaceUniqueChain_perm {α : Type}
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (ns : List α) :
    (newNode :: ns).Perm (emplaceUniqueChain bc newNode hashOf ns) := by
  unfold emplaceUniqueChain
  dsimp only []
  have hsplit := List.takeWhile_append_dropWhile
    (p := fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    (l := ns)
  cases hdrop : ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) with
  | nil => exact List.Perm.refl _
  | cons x xs =>
    rw [hdrop] at hsplit
    dsimp only []
    have hp := (List.perm_middle (a := newNode)
      (l₁ := ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat))
      (l₂ := x :: xs)).symm
    rw [hsplit] at hp
    exact hp

public theorem emplaceUniqueChain_length {α : Type}
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (ns : List α) :
    (emplaceUniqueChain bc newNode hashOf ns).length = ns.length + 1 := by
  have hp := (emplaceUniqueChain_perm bc newNode hashOf ns).length_eq
  simpa using hp.symm

public theorem emplaceUniqueChain_mem {α : Type}
    {bc : BitVec 64} {newNode x : α} {hashOf : α → BitVec 64} {ns : List α} :
    x ∈ emplaceUniqueChain bc newNode hashOf ns ↔ x = newNode ∨ x ∈ ns := by
  rw [← (emplaceUniqueChain_perm bc newNode hashOf ns).mem_iff, List.mem_cons]

public theorem hashConsistentWith_emplaceUnique {α κ : Type}
    {hashFn : κ → BitVec 64} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {bc : BitVec 64} {newNode : α} {ns : List α}
    (hcons : HashConsistentWith hashFn keyOf hashOf ns)
    (hnew : hashOf newNode = hashFn (keyOf newNode)) :
    HashConsistentWith hashFn keyOf hashOf (emplaceUniqueChain bc newNode hashOf ns) := by
  refine hashConsistentWith_perm (emplaceUniqueChain_perm bc newNode hashOf ns).symm ?_
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hmem
  · exact hnew
  · exact hcons n hmem

public theorem emplaceUniqueChain_eq_cons_of_empty {α : Type}
    {bc : BitVec 64} {newNode : α} {hashOf : α → BitVec 64} {ns : List α}
    (hnone : ∀ n ∈ ns, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat) :
    emplaceUniqueChain bc newNode hashOf ns = newNode :: ns := by
  unfold emplaceUniqueChain
  dsimp only []
  have htw := takeWhile_dropWhile_of_split
    (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    ns [] (fun n hn => bne_iff_ne.mpr (hnone n hn)) trivial
  rw [List.append_nil] at htw
  rw [htw.2]

public theorem emplaceUniqueChain_eq_splice_of_split {α : Type}
    {bc : BitVec 64} {newNode : α} {hashOf : α → BitVec 64} {pre mid suf : List α}
    (hmidNe : mid ≠ [])
    (hmid : ∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf newNode) bc).toNat)
    (hpre : ∀ n ∈ pre, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat) :
    emplaceUniqueChain bc newNode hashOf (pre ++ mid ++ suf) = pre ++ (newNode :: mid) ++ suf := by
  unfold emplaceUniqueChain
  dsimp only []
  have htw := takeWhile_dropWhile_of_split
    (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    pre (mid ++ suf) (fun n hn => bne_iff_ne.mpr (hpre n hn))
    (by
      cases mid with
      | nil => exact absurd rfl hmidNe
      | cons m ms =>
        simp only [List.cons_append, bne_eq_false_iff_eq]
        exact hmid m (List.mem_cons_self ..))
  rw [List.append_assoc, htw.1, htw.2]
  cases hms : mid ++ suf with
  | nil =>
    exact absurd (List.append_eq_nil_iff.mp hms).1 hmidNe
  | cons x xs =>
    simp [← hms, List.append_assoc]

/-- `__emplace_unique` preserves `HashBucketsWf` in both empty-bucket and non-empty-bucket cases,
    delegating directly to `hashBucketsWf_set_empty_bucket` and `hashBucketsWf_insert_nonempty_bucket`. -/
public theorem hashBucketsWf_emplaceUnique {α : Type}
    {bc sentinel : BitVec 64} {buckets : List (BitVec 64)} {ns : List α} {newNode : α}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hsent : sentinel ≠ 0#64) (hnewNe : ptrOf newNode ≠ 0#64)
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (emplaceUniqueBuckets bc sentinel (ptrOf newNode) (hashOf newNode) buckets ns hashOf)
      (emplaceUniqueChain bc newNode hashOf ns) ptrOf hashOf := by
  have hlookup := hashBucketsWf_bucket_lookup (h := hashOf newNode) hbc hwf
  dsimp only [] at hlookup
  unfold emplaceUniqueBuckets
  dsimp only []
  by_cases hzero : buckets.getD (constrainHash (hashOf newNode) bc).toNat 0#64 = 0#64
  · have hnone : ∀ n ∈ ns, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn h => hlookup.1 hzero n hn (BitVec.eq_of_toNat_eq h)
    rw [hzero]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [emplaceUniqueChain_eq_cons_of_empty hnone]
    have hbase := hashBucketsWf_set_empty_bucket hbc hsent hnewNe hzero hwf
    cases ns with
    | nil => exact hbase
    | cons n0 rest => exact hbase
  · have hbne : (buckets.getD (constrainHash (hashOf newNode) bc).toNat 0#64 != 0#64) = true :=
      bne_iff_ne.mpr hzero
    simp only [hbne, ↓reduceIte]
    rcases hlookup.2 hzero with ⟨pre, mid, suf, hns, hmidNe, hmid, hps, _⟩
    subst hns
    have hmidNat : ∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn => congrArg BitVec.toNat (hmid n hn)
    have hpsNat : ∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn h => hps n hn (BitVec.eq_of_toNat_eq h)
    have hpreNat : ∀ n ∈ pre, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn => hpsNat n (List.mem_append_left _ hn)
    rw [emplaceUniqueChain_eq_splice_of_split hmidNe hmidNat hpreNat]
    exact hashBucketsWf_insert_nonempty_bucket hmidNe hmidNat hpsNat hwf

public theorem emplaceUniqueChain_find?_hit {α κ : Type} [DecidableEq κ]
    {bc : BitVec 64} {newNode : α} {hashOf : α → BitVec 64} {keyOf : α → κ} {ns : List α}
    (hfresh : ∀ n ∈ ns, keyOf n ≠ keyOf newNode) :
    (emplaceUniqueChain bc newNode hashOf ns).find? (fun n => keyOf n == keyOf newNode) =
      some newNode := by
  unfold emplaceUniqueChain
  dsimp only []
  have hsplit := List.takeWhile_append_dropWhile
    (p := fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    (l := ns)
  cases hdrop : ns.dropWhile _ with
  | nil => simp
  | cons x xs =>
    rw [hdrop] at hsplit
    have hpreNone : (ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat !=
        (constrainHash (hashOf newNode) bc).toNat)).find? (fun n => keyOf n == keyOf newNode) = none := by
      rw [List.find?_eq_none]
      intro n hn
      simp only [beq_iff_eq]
      exact hfresh n (by rw [← hsplit]; exact List.mem_append_left _ hn)
    rw [List.find?_append, hpreNone]
    simp

public theorem emplaceUniqueChain_find?_miss {α κ : Type} [DecidableEq κ]
    {bc : BitVec 64} {newNode : α} {hashOf : α → BitVec 64} {keyOf : α → κ}
    {ns : List α} {k : κ} (hne : k ≠ keyOf newNode) :
    (emplaceUniqueChain bc newNode hashOf ns).find? (fun n => keyOf n == k) =
      ns.find? (fun n => keyOf n == k) := by
  have hneNew : (keyOf newNode == k) = false := beq_false_of_ne (Ne.symm hne)
  unfold emplaceUniqueChain
  dsimp only []
  have hsplit := List.takeWhile_append_dropWhile
    (p := fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    (l := ns)
  cases hdrop : ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) with
  | nil => simp [hneNew]
  | cons x xs =>
    rw [hdrop] at hsplit
    dsimp only []
    rw [List.find?_append, List.find?_cons, hneNew, ← List.find?_append, hsplit]

public theorem emplaceUniqueChain_find? {α κ : Type} [DecidableEq κ]
    {bc : BitVec 64} {newNode : α} {hashOf : α → BitVec 64} {keyOf : α → κ}
    {ns : List α} {k : κ} (hfresh : ∀ n ∈ ns, keyOf n ≠ keyOf newNode) :
    (emplaceUniqueChain bc newNode hashOf ns).find? (fun n => keyOf n == k) =
      if k = keyOf newNode then some newNode else ns.find? (fun n => keyOf n == k) := by
  split
  · rename_i heq; subst heq; exact emplaceUniqueChain_find?_hit hfresh
  · rename_i hne; exact emplaceUniqueChain_find?_miss hne

public theorem hashLastPtr_emplaceUnique {α : Type}
    (bc sentinel : BitVec 64) (newNode : α) (ptrOf hashOf : α → BitVec 64) (ns : List α) :
    hashLastPtr sentinel (emplaceUniqueChain bc newNode hashOf ns) ptrOf =
      match ns with
      | [] => ptrOf newNode
      | _ => hashLastPtr sentinel ns ptrOf := by
  unfold emplaceUniqueChain
  dsimp only []
  have hsplit := List.takeWhile_append_dropWhile
    (p := fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    (l := ns)
  cases hdrop : ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) with
  | nil =>
    cases ns with
    | nil => simp
    | cons x xs => exact hashLastPtr_cons_nonempty sentinel newNode (x :: xs) ptrOf (List.cons_ne_nil x xs)
  | cons x xs =>
    rw [hdrop] at hsplit
    dsimp only []
    have hnsNe : ns ≠ [] := by intro h; rw [h] at hsplit; simp at hsplit
    cases hns : ns with
    | nil => exact absurd hns hnsNe
    | cons y ys =>
      dsimp only []
      rw [← hns, hashLastPtr_append, hashLastPtr_cons_nonempty _ newNode (x :: xs) ptrOf (List.cons_ne_nil x xs),
        ← hashLastPtr_append, hsplit]

/-! ## 2. Multi-Key Insertion (`__node_insert_multi_prepare` & `__node_insert_multi`) Pure Model -/

/-- Pure model of `__node_insert_multi_prepare`'s bucket scan: walks the bucket of `h` until the
    end of the first consecutive run matching `(h, targetKey)` (if present) or the end of the bucket
    (if absent), returning the pointer of the predecessor node to splice after. -/
@[expose] public def hashChainMultiPrepare {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (ptrOf hashOf : α → BitVec 64) (keyOf : α → κ)
    (prev : BitVec 64) (found : Bool) : List α → BitVec 64
  | [] => prev
  | n :: rest =>
    if constrainHash (hashOf n) bc ≠ constrainHash h bc then
      prev
    else
      let isEq := (hashOf n == h) && (keyOf n == targetKey)
      if found && !isEq then prev
      else hashChainMultiPrepare bc h targetKey ptrOf hashOf keyOf (ptrOf n) (found || isEq) rest

/-- Expected return value of `__node_insert_multi_prepare` after optional rehash:
    `0` when the target bucket is empty (`bptr = 0`), otherwise the predecessor returned by
    `hashChainMultiPrepare`. -/
@[expose] public def hashTableMultiPrepareResult {α κ : Type} [DecidableEq κ]
    (bc h bptr : BitVec 64) (targetKey : κ) (ptrOf hashOf : α → BitVec 64) (keyOf : α → κ)
    (suffix : List α) : BitVec 64 :=
  if bptr == 0#64 then 0#64
  else hashChainMultiPrepare bc h targetKey ptrOf hashOf keyOf bptr false suffix

/-- Structural split counterpart of `hashChainMultiPrepare`: splits a suffix into `(pre, post)` at
    the exact splice position so that `hashChainMultiPrepare` returns `hashLastPtr prev pre ptrOf`. -/
@[expose] public def hashChainMultiSplit {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (hashOf : α → BitVec 64) (keyOf : α → κ)
    (found : Bool) : List α → List α × List α
  | [] => ([], [])
  | n :: rest =>
    if constrainHash (hashOf n) bc ≠ constrainHash h bc then
      ([], n :: rest)
    else
      let isEq := (hashOf n == h) && (keyOf n == targetKey)
      if found && !isEq then
        ([], n :: rest)
      else
        let p := hashChainMultiSplit bc h targetKey hashOf keyOf (found || isEq) rest
        (n :: p.1, p.2)

/-- Exact bucket-array update produced by `std::__1::__hash_table::__node_insert_multi`
    when splicing `nodePtr` (hash `h`) after `pn` (with `sentinel = thisPtr + 16`), where
    `oldNext` and `nextHash` are the successor pointer and hash after `pn` (or `0` if none). -/
@[expose] public def nodeInsertMultiBuckets (buckets : List (BitVec 64))
    (sentinel nodePtr pn bc h oldNext nextHash : BitVec 64) : List (BitVec 64) :=
  let ch := (constrainHash h bc).toNat
  let nextCh := (constrainHash nextHash bc).toNat
  if pn ≠ 0#64 then
    if oldNext ≠ 0#64 ∧ nextCh ≠ ch then
      buckets.set nextCh nodePtr
    else buckets
  else
    let b1 := buckets.set ch sentinel
    if oldNext ≠ 0#64 then b1.set nextCh nodePtr else b1

/-- Pure node-chain update for `std::__1::__hash_table::__node_insert_multi`:
    prepends `newNode` if its bucket is absent, otherwise splices `newNode` at the position
    returned by `hashChainMultiSplit`. -/
@[expose] public def nodeInsertMultiChain {α κ : Type} [DecidableEq κ]
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (keyOf : α → κ)
    (ns : List α) : List α :=
  let ch := (constrainHash (hashOf newNode) bc).toNat
  let pre := ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat != ch)
  let rest := ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != ch)
  match rest with
  | [] => newNode :: ns
  | _ =>
    let p := hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false rest
    pre ++ p.1 ++ newNode :: p.2

public theorem hashChainMultiSplit_append {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (hashOf : α → BitVec 64) (keyOf : α → κ)
    (found : Bool) (xs : List α) :
    (hashChainMultiSplit bc h targetKey hashOf keyOf found xs).1 ++
      (hashChainMultiSplit bc h targetKey hashOf keyOf found xs).2 = xs := by
  induction xs generalizing found with
  | nil => rfl
  | cons n rest ih =>
    unfold hashChainMultiSplit
    split
    · rfl
    · dsimp only []
      split
      · rfl
      · simp [ih]

public theorem hashChainMultiPrepare_eq_split {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (ptrOf hashOf : α → BitVec 64) (keyOf : α → κ)
    (prev : BitVec 64) (found : Bool) (xs : List α) :
    hashChainMultiPrepare bc h targetKey ptrOf hashOf keyOf prev found xs =
      hashLastPtr prev (hashChainMultiSplit bc h targetKey hashOf keyOf found xs).1 ptrOf := by
  induction xs generalizing prev found with
  | nil => rfl
  | cons n rest ih =>
    unfold hashChainMultiPrepare hashChainMultiSplit
    split
    · rfl
    · dsimp only []
      split
      · rfl
      · exact ih (ptrOf n) (found || ((hashOf n == h) && (keyOf n == targetKey)))

private theorem getElem_cons_of_pos {α : Type} {x : α} {xs : List α} {i : Nat}
    (hi : i < (x :: xs).length) (hpos : 0 < i) :
    (x :: xs)[i]'hi = xs[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ k => rfl

private theorem equalKeysContiguous_insert_fresh {α κ : Type} {keyOf : α → κ}
    {a b : List α} {x : α}
    (heqc : EqualKeysContiguous keyOf (a ++ b))
    (hfresh : ∀ n ∈ a ++ b, keyOf n ≠ keyOf x)
    (hnoCross : ∀ u ∈ a, ∀ v ∈ b, keyOf u ≠ keyOf v) :
    EqualKeysContiguous keyOf (a ++ x :: b) := by
  intro i j k hi hj hk hij hjk hki
  have hlen : (a ++ x :: b).length = a.length + 1 + b.length := by simp; omega
  have hget : ∀ idx (hidx : idx < (a ++ x :: b).length),
      (∀ h : idx < a.length, (a ++ x :: b)[idx]'hidx = a[idx]'h) ∧
      (idx = a.length → (a ++ x :: b)[idx]'hidx = x) ∧
      (∀ h : a.length < idx, (a ++ x :: b)[idx]'hidx = b[idx - a.length - 1]'(by omega)) := by
    intro idx hidx
    refine ⟨fun h => by rw [List.getElem_append_left h],
      fun h => by subst h; rw [List.getElem_append_right (Nat.le_refl _)]; simp,
      fun h => by
        rw [List.getElem_append_right (by omega), getElem_cons_of_pos _ (by omega)]⟩
  by_cases hkA : k < a.length
  · have hiA : i < a.length := by omega
    have hjA : j < a.length := by omega
    rw [(hget i hi).1 hiA, (hget k hk).1 hkA] at hki
    rw [(hget j hj).1 hjA, (hget i hi).1 hiA]
    have hsub := equalKeysContiguous_sublist_mid (a := []) (b := a) (c := b) (by simpa using heqc)
    exact hsub i j k hiA hjA hkA hij hjk hki
  · by_cases hiB : a.length < i
    · have hjB : a.length < j := by omega
      have hkB : a.length < k := by omega
      rw [(hget i hi).2.2 hiB, (hget k hk).2.2 hkB] at hki
      rw [(hget j hj).2.2 hjB, (hget i hi).2.2 hiB]
      have hsub := equalKeysContiguous_sublist_mid (a := a) (b := b) (c := []) (by simpa using heqc)
      exact hsub (i - a.length - 1) (j - a.length - 1) (k - a.length - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hki
    · by_cases hiEq : i = a.length
      · by_cases hkEq : k = a.length
        · have hjEq : j = a.length := by omega
          subst hiEq; subst hjEq; rfl
        · have hkB : a.length < k := by omega
          rw [(hget i hi).2.1 hiEq, (hget k hk).2.2 hkB] at hki
          exact absurd hki.symm (hfresh _ (List.mem_append_right _ (List.getElem_mem _)))
      · have hiA : i < a.length := by omega
        by_cases hkEq : k = a.length
        · rw [(hget i hi).1 hiA, (hget k hk).2.1 hkEq] at hki
          exact absurd hki (hfresh _ (List.mem_append_left _ (List.getElem_mem _)))
        · have hkB : a.length < k := by omega
          rw [(hget i hi).1 hiA, (hget k hk).2.2 hkB] at hki
          exact absurd hki (hnoCross _ (List.getElem_mem _) _ (List.getElem_mem _))

private theorem equalKeysContiguous_insert_after_same {α κ : Type} {keyOf : α → κ}
    {a b : List α} {m x : α}
    (heqc : EqualKeysContiguous keyOf ((a ++ [m]) ++ b))
    (hmKey : keyOf m = keyOf x) :
    EqualKeysContiguous keyOf ((a ++ [m]) ++ x :: b) := by
  intro i j k hi hj hk hij hjk hki
  have hlen : ((a ++ [m]) ++ x :: b).length = a.length + 2 + b.length := by simp; omega
  have hlen0 : ((a ++ [m]) ++ b).length = a.length + 1 + b.length := by simp; omega
  have hmap : ∀ idx (hidx : idx < ((a ++ [m]) ++ x :: b).length),
      ∃ (idx' : Nat) (hidx' : idx' < ((a ++ [m]) ++ b).length),
        keyOf (((a ++ [m]) ++ x :: b)[idx]'hidx) = keyOf (((a ++ [m]) ++ b)[idx']'hidx') ∧
        (idx ≤ a.length → idx' = idx) ∧
        (idx = a.length + 1 → idx' = a.length) ∧
        (a.length + 1 < idx → idx' = idx - 1) := by
    intro idx hidx
    by_cases hle : idx ≤ a.length
    · refine ⟨idx, by omega, ?_, fun _ => rfl, fun h => by omega, fun h => by omega⟩
      have hlt : idx < (a ++ [m]).length := by simp; omega
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · by_cases heq : idx = a.length + 1
      · refine ⟨a.length, by omega, ?_, fun h => by omega, fun _ => rfl, fun h => by omega⟩
        have hx : ((a ++ [m]) ++ x :: b)[idx]'hidx = x := by
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp
        have hm : ((a ++ [m]) ++ b)[a.length]'(by omega) = m := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
          simp
        rw [hx, hm, hmKey]
      · refine ⟨idx - 1, by omega, ?_, fun h => by omega, fun h => by omega, fun _ => rfl⟩
        have hr1 : ((a ++ [m]) ++ x :: b)[idx]'hidx = b[idx - a.length - 2]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega), getElem_cons_of_pos _ (by simp; omega)]
          congr 1; simp; omega
        have hr2 : ((a ++ [m]) ++ b)[idx - 1]'(by omega) = b[idx - a.length - 2]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [hr1, hr2]
  obtain ⟨i', hi', hki', hiLe, hiEq, hiGt⟩ := hmap i hi
  obtain ⟨j', hj', hkj', hjLe, hjEq, hjGt⟩ := hmap j hj
  obtain ⟨k', hk', hkk', hkLe, hkEq, hkGt⟩ := hmap k hk
  rw [hki', hkk'] at hki
  rw [hkj', hki']
  have hij' : i' ≤ j' := by
    by_cases h1 : i ≤ a.length
    · rw [hiLe h1]
      by_cases h2 : j ≤ a.length
      · rw [hjLe h2]; omega
      · by_cases h3 : j = a.length + 1
        · rw [hjEq h3]; omega
        · rw [hjGt (by omega)]; omega
    · by_cases h1b : i = a.length + 1
      · rw [hiEq h1b]
        by_cases h3 : j = a.length + 1
        · rw [hjEq h3]; omega
        · rw [hjGt (by omega)]; omega
      · rw [hiGt (by omega), hjGt (by omega)]; omega
  have hjk' : j' ≤ k' := by
    by_cases h1 : j ≤ a.length
    · rw [hjLe h1]
      by_cases h2 : k ≤ a.length
      · rw [hkLe h2]; omega
      · by_cases h3 : k = a.length + 1
        · rw [hkEq h3]; omega
        · rw [hkGt (by omega)]; omega
    · by_cases h1b : j = a.length + 1
      · rw [hjEq h1b]
        by_cases h3 : k = a.length + 1
        · rw [hkEq h3]; omega
        · rw [hkGt (by omega)]; omega
      · rw [hjGt (by omega), hkGt (by omega)]; omega
  exact heqc i' j' k' hi' hj' hk' hij' hjk' hki

private theorem hashChainMultiSplit_bucket_props {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (hashOf : α → BitVec 64) (keyOf : α → κ)
    (mid suf : List α)
    (hmid : ∀ n ∈ mid, constrainHash (hashOf n) bc = constrainHash h bc)
    (hsuf : ∀ n ∈ suf, constrainHash (hashOf n) bc ≠ constrainHash h bc)
    (hhashes : ∀ n ∈ mid, keyOf n = targetKey → hashOf n = h)
    (found : Bool) :
    let p := hashChainMultiSplit bc h targetKey hashOf keyOf found (mid ++ suf)
    ∃ mid2 : List α,
      mid = p.1 ++ mid2 ∧
      p.2 = mid2 ++ suf ∧
      (found = false → mid ≠ [] → p.1 ≠ []) ∧
      (found = false →
        (∀ n ∈ mid, keyOf n ≠ targetKey) ∧ p.1 = mid ∧ mid2 = [] ∨
        ∃ last : α, p.1.getLast? = some last ∧ keyOf last = targetKey) ∧
      (found = true →
        (p.1 = [] ∧ mid2 = mid) ∨
        ∃ last : α, p.1.getLast? = some last ∧ keyOf last = targetKey) := by
  induction mid generalizing found with
  | nil =>
    cases suf with
    | nil =>
      refine ⟨[], rfl, rfl, fun _ hne => absurd rfl hne,
        fun _ => Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩,
        fun _ => Or.inl ⟨rfl, rfl⟩⟩
    | cons s ss =>
      dsimp only []
      have hsp : hashChainMultiSplit bc h targetKey hashOf keyOf found ([] ++ s :: ss) = ([], s :: ss) := by
        simp [hashChainMultiSplit, hsuf s (List.mem_cons_self ..)]
      rw [hsp]
      exact ⟨[], rfl, rfl, fun _ hne => absurd rfl hne,
        fun _ => Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩,
        fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | cons m ms ih =>
    dsimp only []
    simp only [List.cons_append, hashChainMultiSplit, hmid m (List.mem_cons_self ..),
      ne_eq, not_true_eq_false, ↓reduceIte]
    have hmid' : ∀ n ∈ ms, constrainHash (hashOf n) bc = constrainHash h bc :=
      fun n hn => hmid n (List.mem_cons_of_mem _ hn)
    have hhashes' : ∀ n ∈ ms, keyOf n = targetKey → hashOf n = h :=
      fun n hn => hhashes n (List.mem_cons_of_mem _ hn)
    let isEq := (hashOf m == h) && (keyOf m == targetKey)
    have hisEqIff : isEq = true ↔ keyOf m = targetKey := by
      dsimp only [isEq]
      constructor
      · intro he; exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp he).2
      · intro hk; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨hhashes m (List.mem_cons_self ..) hk, hk⟩
    by_cases hstop : (found && !isEq) = true
    · have hstop' : (found && !((hashOf m == h) && (keyOf m == targetKey))) = true := hstop
      simp only [hstop', ↓reduceIte]
      have hfT : found = true := (Bool.and_eq_true _ _ |>.mp hstop).1
      exact ⟨m :: ms, rfl, rfl,
        fun h => absurd h (by rw [hfT]; decide),
        fun h => absurd h (by rw [hfT]; decide),
        fun _ => Or.inl ⟨trivial, rfl⟩⟩
    · have hstop' : (found && !((hashOf m == h) && (keyOf m == targetKey))) = false :=
        Bool.eq_false_iff.mpr hstop
      simp only [hstop', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨mid2', hmsEq, hp2, hne', hF', hT'⟩ := ih hmid' hhashes' (found || isEq)
      refine ⟨mid2', congrArg (m :: ·) hmsEq, hp2, fun _ _ => List.cons_ne_nil m _, ?_, ?_⟩
      · intro hfF
        subst hfF
        dsimp only [isEq] at hF' hT'
        simp only [Bool.false_or] at hF' hT' ⊢
        by_cases hmk : ((hashOf m == h) && (keyOf m == targetKey)) = true
        · have hkm : keyOf m = targetKey := hisEqIff.mp hmk
          rw [hmk] at hT' ⊢
          rcases hT' rfl with ⟨hnil, _⟩ | ⟨last, hlast, hkl⟩
          · refine Or.inr ⟨m, by rw [hnil]; rfl, hkm⟩
          · refine Or.inr ⟨last, ?_, hkl⟩
            cases h1 : (hashChainMultiSplit bc h targetKey hashOf keyOf true (ms ++ suf)).1 with
            | nil => rw [h1] at hlast; simp at hlast
            | cons x xs => rw [h1] at hlast; simpa [List.getLast?_cons_cons] using hlast
        · have hmkF : ((hashOf m == h) && (keyOf m == targetKey)) = false :=
            Bool.eq_false_iff.mpr hmk
          have hkmNe : keyOf m ≠ targetKey := fun hk => hmk (hisEqIff.mpr hk)
          rw [hmkF] at hF' ⊢
          rcases hF' rfl with ⟨hall, h1, h2⟩ | ⟨last, hlast, hkl⟩
          · refine Or.inl ⟨fun n hn => ?_, by rw [h1], h2⟩
            rcases List.mem_cons.mp hn with rfl | hmem
            · exact hkmNe
            · exact hall n hmem
          · refine Or.inr ⟨last, ?_, hkl⟩
            cases h1 : (hashChainMultiSplit bc h targetKey hashOf keyOf false (ms ++ suf)).1 with
            | nil => rw [h1] at hlast; simp at hlast
            | cons x xs => rw [h1] at hlast; simpa [List.getLast?_cons_cons] using hlast
      · intro hfT
        subst hfT
        have hmk : isEq = true := by cases h : isEq <;> simp [h] at hstop ⊢
        have hkm : keyOf m = targetKey := hisEqIff.mp hmk
        dsimp only [isEq] at hT'
        simp only [Bool.true_or] at hT' ⊢
        rcases hT' trivial with ⟨hnil, _⟩ | ⟨last, hlast, hkl⟩
        · refine Or.inr ⟨m, by rw [hnil]; rfl, hkm⟩
        · refine Or.inr ⟨last, ?_, hkl⟩
          cases h1 : (hashChainMultiSplit bc h targetKey hashOf keyOf true (ms ++ suf)).1 with
          | nil => rw [h1] at hlast; simp at hlast
          | cons x xs => rw [h1] at hlast; simpa [List.getLast?_cons_cons] using hlast

private theorem list_exists_append_of_getLast? {α : Type} {xs : List α} {last : α}
    (h : xs.getLast? = some last) : ∃ init : List α, xs = init ++ [last] := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    cases as with
    | nil =>
      simp at h; subst h; exact ⟨[], rfl⟩
    | cons b bs =>
      rw [List.getLast?_cons_cons] at h
      obtain ⟨init, hinit⟩ := ih h
      exact ⟨a :: init, by rw [hinit]; rfl⟩

/-- Core split theorem for `__node_insert_multi_prepare`: given a non-empty bucket `mid` inside
    `ns = pre ++ mid ++ suf`, `hashChainMultiPrepare` splits `mid = mid1 ++ mid2` (`mid1 ≠ []`)
    returning `pn = hashLastPtr prev mid1 ptrOf`, and splicing `newNode` between `mid1` and `mid2`
    preserves `EqualKeysContiguous`. -/
public theorem hashChainMultiPrepare_split {α κ : Type} [DecidableEq κ]
    {bc prev : BitVec 64} {ptrOf hashOf : α → BitVec 64} {keyOf : α → κ}
    {pre mid suf : List α} {newNode : α}
    (hmidNe : mid ≠ [])
    (hmid : ∀ n ∈ mid, constrainHash (hashOf n) bc = constrainHash (hashOf newNode) bc)
    (hpre : ∀ n ∈ pre, constrainHash (hashOf n) bc ≠ constrainHash (hashOf newNode) bc)
    (hsuf : ∀ n ∈ suf, constrainHash (hashOf n) bc ≠ constrainHash (hashOf newNode) bc)
    (hcons : HashConsistent keyOf hashOf (newNode :: (pre ++ mid ++ suf)))
    (heqc : EqualKeysContiguous keyOf (pre ++ mid ++ suf)) :
    ∃ mid1 mid2 : List α,
      mid = mid1 ++ mid2 ∧
      mid1 ≠ [] ∧
      hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (mid ++ suf) =
        (mid1, mid2 ++ suf) ∧
      hashChainMultiPrepare bc (hashOf newNode) (keyOf newNode) ptrOf hashOf keyOf prev false (mid ++ suf) =
        hashLastPtr prev mid1 ptrOf ∧
      EqualKeysContiguous keyOf (pre ++ (mid1 ++ newNode :: mid2) ++ suf) := by
  have hhashes : ∀ n ∈ mid, keyOf n = keyOf newNode → hashOf n = hashOf newNode := by
    intro n hn hk
    exact hcons n (List.mem_cons_of_mem _ (by simp [hn])) newNode (List.mem_cons_self ..) hk
  have hprops := hashChainMultiSplit_bucket_props bc (hashOf newNode) (keyOf newNode)
    hashOf keyOf mid suf hmid hsuf hhashes false
  dsimp only [] at hprops
  rcases hprops with ⟨mid2, hmidEq, hp2, hne, hkey, _⟩
  generalize hmid1Def : (hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (mid ++ suf)).1 = mid1 at hmidEq hne hkey
  have hmid1Ne : mid1 ≠ [] := hne rfl hmidNe
  have hpair : hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (mid ++ suf) =
      (mid1, mid2 ++ suf) := by
    exact Prod.ext hmid1Def hp2
  have hprep : hashChainMultiPrepare bc (hashOf newNode) (keyOf newNode) ptrOf hashOf keyOf prev false (mid ++ suf) =
      hashLastPtr prev mid1 ptrOf := by
    rw [← hmid1Def]
    exact hashChainMultiPrepare_eq_split bc (hashOf newNode) (keyOf newNode) ptrOf hashOf keyOf prev false (mid ++ suf)
  refine ⟨mid1, mid2, hmidEq, hmid1Ne, hpair, hprep, ?_⟩
  rcases hkey rfl with ⟨hnoMid, hmid1Eq, hmid2Nil⟩ | ⟨last, hlast, hkl⟩
  · subst hmid2Nil
    have hrew : pre ++ (mid1 ++ [newNode]) ++ suf = (pre ++ mid) ++ newNode :: suf := by
      rw [hmid1Eq]; simp [List.append_assoc]
    rw [hrew]
    refine equalKeysContiguous_insert_fresh (by simpa [List.append_assoc] using heqc) ?_ ?_
    · intro n hn hk
      have hhashEq : hashOf n = hashOf newNode :=
        hcons n (List.mem_cons_of_mem _ (by simpa [List.append_assoc] using hn))
          newNode (List.mem_cons_self ..) hk
      rcases List.mem_append.mp hn with h1 | h2
      · rcases List.mem_append.mp h1 with hp | hm
        · exact hpre n hp (by rw [hhashEq])
        · exact hnoMid n hm hk
      · exact hsuf n h2 (by rw [hhashEq])
    · intro u hu v hv hukv
      have hhashUV : hashOf u = hashOf v :=
        hcons u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
          v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)) hukv
      rcases List.mem_append.mp hu with hup | hum
      · cases mid with
        | nil => exact absurd rfl hmidNe
        | cons m ms =>
          have ⟨iu, hiu, hgu⟩ := List.getElem_of_mem hup
          have ⟨iv, hiv, hgv⟩ := List.getElem_of_mem hv
          have hiLt : iu < (pre ++ (m :: ms) ++ suf).length := by simp; omega
          have hjLt : pre.length < (pre ++ (m :: ms) ++ suf).length := by simp
          have hkLt : pre.length + (m :: ms).length + iv < (pre ++ (m :: ms) ++ suf).length := by
            simp; omega
          have hgi : (pre ++ (m :: ms) ++ suf)[iu]'hiLt = u := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hiu, hgu]
          have hgj : (pre ++ (m :: ms) ++ suf)[pre.length]'hjLt = m := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
            simp
          have hgk : (pre ++ (m :: ms) ++ suf)[pre.length + (m :: ms).length + iv]'hkLt = v := by
            rw [List.getElem_append_right (by simp)]
            have hsub : pre.length + (m :: ms).length + iv - (pre ++ (m :: ms)).length = iv := by
              simp
            simp only [hsub, hgv]
          have hmKey : keyOf m = keyOf u := by
            have hstep := heqc iu pre.length (pre.length + (m :: ms).length + iv)
              hiLt hjLt hkLt (by omega) (by omega) (by rw [hgi, hgk, hukv])
            rw [hgj, hgi] at hstep
            exact hstep
          have hhashMV : hashOf m = hashOf v :=
            hcons m (List.mem_cons_of_mem _ (by simp)) v (List.mem_cons_of_mem _ (by simp [hv]))
              (hmKey.trans hukv)
          exact hsuf v hv (by rw [← hhashMV]; exact hmid m (List.mem_cons_self ..))
      · exact hsuf v hv (by rw [← hhashUV]; exact hmid u hum)
  · obtain ⟨init, hinit⟩ := list_exists_append_of_getLast? hlast
    have hrew1 : pre ++ (mid1 ++ newNode :: mid2) ++ suf =
        ((pre ++ init) ++ [last]) ++ newNode :: (mid2 ++ suf) := by
      rw [hinit]; simp [List.append_assoc]
    have hrew0 : pre ++ mid ++ suf = ((pre ++ init) ++ [last]) ++ (mid2 ++ suf) := by
      rw [hmidEq, hinit]; simp [List.append_assoc]
    rw [hrew1]
    rw [hrew0] at heqc
    exact equalKeysContiguous_insert_after_same heqc hkl

public theorem nodeInsertMultiChain_perm {α κ : Type} [DecidableEq κ]
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (keyOf : α → κ) (ns : List α) :
    (newNode :: ns).Perm (nodeInsertMultiChain bc newNode hashOf keyOf ns) := by
  unfold nodeInsertMultiChain
  dsimp only []
  have hsplit := List.takeWhile_append_dropWhile
    (p := fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
    (l := ns)
  cases hdrop : ns.dropWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) with
  | nil => exact List.Perm.refl _
  | cons x xs =>
    rw [hdrop] at hsplit
    dsimp only []
    have hms := hashChainMultiSplit_append bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (x :: xs)
    have heq : ns = (ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) ++
        (hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (x :: xs)).1) ++
        (hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (x :: xs)).2 := by
      rw [List.append_assoc, hms, hsplit]
    have hp := (List.perm_middle (a := newNode)
      (l₁ := ns.takeWhile (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat) ++
        (hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (x :: xs)).1)
      (l₂ := (hashChainMultiSplit bc (hashOf newNode) (keyOf newNode) hashOf keyOf false (x :: xs)).2)).symm
    rw [← heq] at hp
    simpa [List.append_assoc] using hp

public theorem nodeInsertMultiChain_length {α κ : Type} [DecidableEq κ]
    (bc : BitVec 64) (newNode : α) (hashOf : α → BitVec 64) (keyOf : α → κ) (ns : List α) :
    (nodeInsertMultiChain bc newNode hashOf keyOf ns).length = ns.length + 1 := by
  have hp := (nodeInsertMultiChain_perm bc newNode hashOf keyOf ns).length_eq
  simpa using hp.symm

public theorem hashConsistentWith_nodeInsertMulti {α κ : Type} [DecidableEq κ]
    {hashFn : κ → BitVec 64} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {bc : BitVec 64} {newNode : α} {ns : List α}
    (hcons : HashConsistentWith hashFn keyOf hashOf ns)
    (hnew : hashOf newNode = hashFn (keyOf newNode)) :
    HashConsistentWith hashFn keyOf hashOf (nodeInsertMultiChain bc newNode hashOf keyOf ns) := by
  refine hashConsistentWith_perm (nodeInsertMultiChain_perm bc newNode hashOf keyOf ns).symm ?_
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hmem
  · exact hnew
  · exact hcons n hmem

/-- Empty-bucket `HashBucketsWf` preservation for `__node_insert_multi` (`pn = 0`),
    delegating directly to `hashBucketsWf_set_empty_bucket`. -/
public theorem hashBucketsWf_nodeInsertMulti_empty {α : Type}
    {bc sentinel : BitVec 64} {buckets : List (BitVec 64)} {ns : List α} {newNode : α}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hsent : sentinel ≠ 0#64) (hnewNe : ptrOf newNode ≠ 0#64)
    (hb0 : buckets.getD (constrainHash (hashOf newNode) bc).toNat 0#64 = 0#64)
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf)
    (oldNext nextHash : BitVec 64)
    (hold : match ns with
      | [] => oldNext = 0#64
      | n0 :: _ => oldNext = ptrOf n0 ∧ ptrOf n0 ≠ 0#64 ∧ nextHash = hashOf n0) :
    HashBucketsWf bc sentinel
      (nodeInsertMultiBuckets buckets sentinel (ptrOf newNode) 0#64 bc (hashOf newNode) oldNext nextHash)
      (newNode :: ns) ptrOf hashOf := by
  have hbase := hashBucketsWf_set_empty_bucket hbc hsent hnewNe hb0 hwf
  unfold nodeInsertMultiBuckets
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  cases ns with
  | nil =>
    simp only [hold, not_true_eq_false, ↓reduceIte]
    exact hbase
  | cons n0 rest =>
    obtain ⟨rfl, hn0Ne, rfl⟩ := hold
    simp only [hn0Ne, not_false_eq_true, ↓reduceIte]
    exact hbase

/-- Non-empty-bucket `HashBucketsWf` preservation for `__node_insert_multi` (`pn ≠ 0`),
    delegating directly to `hashBucketsWf_insert_after_pred`. -/
public theorem hashBucketsWf_nodeInsertMulti_nonempty {α : Type}
    {bc sentinel pn : BitVec 64} {buckets : List (BitVec 64)}
    {pre mid1 mid2 suf : List α} {newNode : α} {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hpnNe : pn ≠ 0#64) (hnewNe : ptrOf newNode ≠ 0#64)
    (hmidNe : mid1 ++ mid2 ≠ [])
    (hmid : ∀ n ∈ mid1 ++ mid2, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf newNode) bc).toNat)
    (hps : ∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat)
    (hwf : HashBucketsWf bc sentinel buckets (pre ++ (mid1 ++ mid2) ++ suf) ptrOf hashOf)
    (oldNext nextHash : BitVec 64)
    (hold : match mid2 ++ suf with
      | [] => oldNext = 0#64
      | n0 :: _ => oldNext = ptrOf n0 ∧ ptrOf n0 ≠ 0#64 ∧ nextHash = hashOf n0) :
    HashBucketsWf bc sentinel
      (nodeInsertMultiBuckets buckets sentinel (ptrOf newNode) pn bc (hashOf newNode) oldNext nextHash)
      (pre ++ (mid1 ++ newNode :: mid2) ++ suf) ptrOf hashOf := by
  have hbase := hashBucketsWf_insert_after_pred hbc hmidNe hnewNe hmid hps hwf
  unfold nodeInsertMultiBuckets
  simp only [hpnNe, ne_eq, not_false_eq_true, ↓reduceIte]
  cases mid2 with
  | nil =>
    cases suf with
    | nil =>
      simp only [List.nil_append] at hold
      simp only [hold, not_true_eq_false, false_and, ↓reduceIte]
      exact hbase
    | cons n0 rest =>
      simp only [List.nil_append] at hold
      obtain ⟨rfl, hn0Ne, rfl⟩ := hold
      have hneCh : (constrainHash (hashOf n0) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
        hps n0 (List.mem_append_right _ (List.mem_cons_self ..))
      simp only [hn0Ne, not_false_eq_true, hneCh, and_self, ↓reduceIte]
      exact hbase
  | cons m2 ms2 =>
    simp only [List.cons_append] at hold
    obtain ⟨rfl, _, rfl⟩ := hold
    have heqCh : (constrainHash (hashOf m2) bc).toNat = (constrainHash (hashOf newNode) bc).toNat :=
      hmid m2 (List.mem_append_right _ (List.mem_cons_self ..))
    simp only [heqCh, not_true_eq_false, and_false, ↓reduceIte]
    exact hbase

/-- `nodeInsertMultiChain` preserves `EqualKeysContiguous` on any well-bucketed, hash-consistent
    multimap chain. -/
public theorem equalKeysContiguous_nodeInsertMulti {α κ : Type} [DecidableEq κ]
    {bc sentinel : BitVec 64} {buckets : List (BitVec 64)} {ns : List α} {newNode : α}
    {ptrOf hashOf : α → BitVec 64} {keyOf : α → κ}
    (hbc : bc ≠ 0#64)
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf)
    (hcons : HashConsistent keyOf hashOf (newNode :: ns))
    (heqc : EqualKeysContiguous keyOf ns) :
    EqualKeysContiguous keyOf (nodeInsertMultiChain bc newNode hashOf keyOf ns) := by
  have hlookup := hashBucketsWf_bucket_lookup (h := hashOf newNode) hbc hwf
  dsimp only [] at hlookup
  by_cases hzero : buckets.getD (constrainHash (hashOf newNode) bc).toNat 0#64 = 0#64
  · have hnone : ∀ n ∈ ns, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn h => hlookup.1 hzero n hn (BitVec.eq_of_toNat_eq h)
    have htw := takeWhile_dropWhile_of_split
      (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
      ns [] (fun n hn => bne_iff_ne.mpr (hnone n hn)) trivial
    rw [List.append_nil] at htw
    have hchain : nodeInsertMultiChain bc newNode hashOf keyOf ns = newNode :: ns := by
      unfold nodeInsertMultiChain; dsimp only []; rw [htw.2]
    rw [hchain]
    refine equalKeysContiguous_insert_fresh (a := []) (b := ns) (by simpa using heqc) ?_
      (fun _ h => absurd h List.not_mem_nil)
    intro n hn hk
    have hheq : hashOf n = hashOf newNode :=
      hcons n (List.mem_cons_of_mem _ (by simpa using hn)) newNode (List.mem_cons_self ..) hk
    exact hnone n (by simpa using hn) (by rw [hheq])
  · rcases hlookup.2 hzero with ⟨pre, mid, suf, hns, hmidNe, hmidBv, hpsBv, _⟩
    subst hns
    have hpreBv : ∀ n ∈ pre, constrainHash (hashOf n) bc ≠ constrainHash (hashOf newNode) bc :=
      fun n hn => hpsBv n (List.mem_append_left _ hn)
    have hsufBv : ∀ n ∈ suf, constrainHash (hashOf n) bc ≠ constrainHash (hashOf newNode) bc :=
      fun n hn => hpsBv n (List.mem_append_right _ hn)
    have hmid : ∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn => congrArg BitVec.toNat (hmidBv n hn)
    have hpre : ∀ n ∈ pre, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat :=
      fun n hn h => hpreBv n hn (BitVec.eq_of_toNat_eq h)
    obtain ⟨mid1, mid2, hmidEq, _, hpair, _, heqc'⟩ :=
      hashChainMultiPrepare_split (prev := sentinel) (ptrOf := ptrOf)
        hmidNe hmidBv hpreBv hsufBv hcons heqc
    have htw := takeWhile_dropWhile_of_split
      (fun n => (constrainHash (hashOf n) bc).toNat != (constrainHash (hashOf newNode) bc).toNat)
      pre (mid ++ suf) (fun n hn => bne_iff_ne.mpr (hpre n hn))
      (by
        cases mid with
        | nil => exact absurd rfl hmidNe
        | cons m ms =>
          simp only [List.cons_append, bne_eq_false_iff_eq]
          exact hmid m (List.mem_cons_self ..))
    have hchain : nodeInsertMultiChain bc newNode hashOf keyOf (pre ++ mid ++ suf) =
        pre ++ (mid1 ++ newNode :: mid2) ++ suf := by
      unfold nodeInsertMultiChain
      dsimp only []
      rw [List.append_assoc, htw.1, htw.2]
      cases hms : mid ++ suf with
      | nil => exact absurd (List.append_eq_nil_iff.mp hms).1 hmidNe
      | cons x xs =>
        dsimp only []
        rw [← hms, hpair]
        simp [List.append_assoc]
    rw [hchain]
    exact heqc'

public theorem hashLastPtr_nodeInsertMulti_empty {α : Type}
    (sentinel : BitVec 64) (newNode : α) (ns : List α) (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel (newNode :: ns) ptrOf =
      match ns with
      | [] => ptrOf newNode
      | _ => hashLastPtr sentinel ns ptrOf := by
  cases ns with
  | nil => simp
  | cons x xs => exact hashLastPtr_cons_nonempty sentinel newNode (x :: xs) ptrOf (List.cons_ne_nil x xs)

public theorem hashLastPtr_nodeInsertMulti_nonempty {α : Type}
    (sentinel : BitVec 64) (newNode : α) (pre mid1 mid2 suf : List α) (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel (pre ++ (mid1 ++ newNode :: mid2) ++ suf) ptrOf =
      match mid2 ++ suf with
      | [] => ptrOf newNode
      | _ => hashLastPtr sentinel (pre ++ (mid1 ++ mid2) ++ suf) ptrOf := by
  cases htail : mid2 ++ suf with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp htail
    simp [hashLastPtr_append]
  | cons x xs =>
    have h1 : pre ++ (mid1 ++ newNode :: mid2) ++ suf = (pre ++ mid1) ++ (newNode :: (mid2 ++ suf)) := by
      simp [List.append_assoc]
    have h2 : pre ++ (mid1 ++ mid2) ++ suf = (pre ++ mid1) ++ (mid2 ++ suf) := by
      simp [List.append_assoc]
    rw [h1, h2, htail]
    dsimp only []
    rw [hashLastPtr_append, hashLastPtr_append, hashLastPtr_append, hashLastPtr_append]
    exact hashLastPtr_cons_nonempty _ newNode (x :: xs) ptrOf (List.cons_ne_nil x xs)

end VerifiedLibraries.Libcxx.Pure
