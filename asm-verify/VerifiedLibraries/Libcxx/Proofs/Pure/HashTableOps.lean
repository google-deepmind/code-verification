/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable

/-!
# Pure Hash-Table Chain, Bucket, Lookup, & Rehash Operations for LLVM `libc++` `<__hash_table>`

ISA-free pure model layered over `VerifiedLibraries.Libcxx.Proofs.Pure.HashTable` (`constrainHash`):
1. **Minimal Node Descriptors**: `HashNodeMeta`, `HashNodeKey`, and `CxxHashEntry α`, with
   polymorphic operations parameterized by explicit `ptrOf`, `hashOf`, and `keyOf` projections.
2. **Predecessor Pointer & Bucket Invariant**: `hashLastPtr`, `HashBucketsWf`, bucket-lookup
   decomposition, functoriality (`hashBucketsWf_map`), and transition lemmas covering empty-table
   init, same-bucket / new-bucket appends, front/mid/tail splices, and empty-bucket head insertion.
3. **Key Consistency, Equal-Key Contiguity, & Chain Lookup**: `HashConsistent`,
   `HashConsistentWith`, `EqualKeysContiguous`, `hashChainFind`, `hashTableFindResult`, and exact
   equivalence to `List.find?`.
4. **Deterministic Rehash Models (`__do_rehash<true>` & `__do_rehash<false>`)**:
   `rehashUniqueStep` / `rehashUniqueOrderOn` / `rehashUniqueOrder` and
   `rehashMultiStep` / `rehashDetLoopOn` / `rehashDetOrderOn` / `rehashDetOrder`, together with
   permutation, functoriality, `EqualKeysContiguous` preservation, and 1-step matching lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Minimal Node Descriptors & Chain Predecessor Pointer -/

/-- Minimal key-agnostic node descriptor carrying node address and cached hash. -/
structure HashNodeMeta where
  ptr : BitVec 64
  hash : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Byte-slice-keyed node descriptor extending `HashNodeMeta`. -/
structure HashNodeKey extends HashNodeMeta where
  key : List (BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- Generic value-carrying hash-table entry descriptor. -/
structure CxxHashEntry (α : Type) where
  ptr : BitVec 64
  hash : BitVec 64
  val : α
  deriving DecidableEq, Repr, Inhabited

/-- Predecessor pointer after traversing `ns` starting from `sentinel` (`&__p1_`). -/
@[expose] def hashLastPtr {α : Type} (sentinel : BitVec 64) (ns : List α)
    (ptrOf : α → BitVec 64) : BitVec 64 :=
  match ns with
  | [] => sentinel
  | n :: rest => hashLastPtr (ptrOf n) rest ptrOf

@[simp] theorem hashLastPtr_nil {α : Type} (sentinel : BitVec 64) (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel ([] : List α) ptrOf = sentinel := rfl

@[simp] theorem hashLastPtr_cons {α : Type} (sentinel : BitVec 64) (n : α) (rest : List α)
    (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel (n :: rest) ptrOf = hashLastPtr (ptrOf n) rest ptrOf := rfl

@[simp] theorem hashLastPtr_singleton {α : Type} (sentinel : BitVec 64) (n : α)
    (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel [n] ptrOf = ptrOf n := rfl

theorem hashLastPtr_append {α : Type} (sentinel : BitVec 64) (xs ys : List α)
    (ptrOf : α → BitVec 64) :
    hashLastPtr sentinel (xs ++ ys) ptrOf =
      hashLastPtr (hashLastPtr sentinel xs ptrOf) ys ptrOf := by
  induction xs generalizing sentinel with
  | nil => rfl
  | cons x xs ih => exact ih (ptrOf x)

theorem hashLastPtr_map {α β : Type} (sentinel : BitVec 64) (xs : List α) (f : α → β)
    (ptrOf : β → BitVec 64) :
    hashLastPtr sentinel (xs.map f) ptrOf = hashLastPtr sentinel xs (fun x => ptrOf (f x)) := by
  induction xs generalizing sentinel with
  | nil => rfl
  | cons x xs ih => exact ih (ptrOf (f x))

theorem hashLastPtr_congr_ptr {α : Type} (sentinel : BitVec 64) (xs : List α)
    (p1 p2 : α → BitVec 64) (h : ∀ x ∈ xs, p1 x = p2 x) :
    hashLastPtr sentinel xs p1 = hashLastPtr sentinel xs p2 := by
  induction xs generalizing sentinel with
  | nil => rfl
  | cons x xs ih =>
    simp only [hashLastPtr_cons, h x List.mem_cons_self]
    exact ih (p2 x) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem hashLastPtr_cons_nonempty {α : Type} (sentinel : BitVec 64) (x : α) (xs : List α)
    (ptrOf : α → BitVec 64) (hne : xs ≠ []) :
    hashLastPtr sentinel (x :: xs) ptrOf = hashLastPtr sentinel xs ptrOf := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem hashLastPtr_eq_of_nonempty {α : Type} (s1 s2 : BitVec 64) (xs : List α)
    (ptrOf : α → BitVec 64) (hne : xs ≠ []) :
    hashLastPtr s1 xs ptrOf = hashLastPtr s2 xs ptrOf := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem hashLastPtr_of_getLast? {α : Type} (sentinel : BitVec 64) {xs : List α} {last : α}
    {ptrOf : α → BitVec 64} (h : xs.getLast? = some last) :
    hashLastPtr sentinel xs ptrOf = ptrOf last := by
  induction xs generalizing sentinel with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h; rfl
    | cons y ys =>
      simp only [List.getLast?_cons_cons] at h
      exact ih (ptrOf x) h

theorem hashLastPtr_ne_zero_of_nonempty {α : Type} (sentinel : BitVec 64) (xs : List α)
    (ptrOf : α → BitVec 64) (hne : xs ≠ []) (hall : ∀ n ∈ xs, ptrOf n ≠ 0#64) :
    hashLastPtr sentinel xs ptrOf ≠ 0#64 := by
  cases hgl : xs.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
  | some last =>
    rw [hashLastPtr_of_getLast? sentinel hgl]
    exact hall last (List.mem_of_getLast? hgl)

theorem hashLastPtr_mem_or_eq {α : Type} (sentinel : BitVec 64) (xs : List α)
    (ptrOf : α → BitVec 64) :
    (xs = [] ∧ hashLastPtr sentinel xs ptrOf = sentinel) ∨
    (∃ n ∈ xs, hashLastPtr sentinel xs ptrOf = ptrOf n) := by
  cases hgl : xs.getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hgl
    exact Or.inl ⟨hnil, by rw [hnil]; rfl⟩
  | some last => exact Or.inr ⟨last, List.mem_of_getLast? hgl, hashLastPtr_of_getLast? sentinel hgl⟩

/-! ## 2. Bucket-Array Invariant (`HashBucketsWf`) & Transition Lemmas -/

/-- Exact LLVM `libc++` `<__hash_table>` bucket-array well-formedness invariant:
    every empty bucket `b < bc` has no nodes in `ns` hashing to `b`, and every non-empty bucket
    forms a single contiguous non-empty segment `mid` in `ns` whose predecessor pointer
    `hashLastPtr sentinel pre ptrOf` is stored in `buckets[b]`. -/
@[expose] def HashBucketsWf {α : Type} (bc sentinel : BitVec 64) (buckets : List (BitVec 64))
    (ns : List α) (ptrOf hashOf : α → BitVec 64) : Prop :=
  buckets.length = bc.toNat ∧
  ∀ b : Nat, b < bc.toNat →
    (buckets.getD b 0#64 = 0#64 → ∀ n ∈ ns, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
    (buckets.getD b 0#64 ≠ 0#64 →
      ∃ pre mid suf : List α,
        ns = pre ++ mid ++ suf ∧
        mid ≠ [] ∧
        (∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = b) ∧
        (∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
        buckets.getD b 0#64 = hashLastPtr sentinel pre ptrOf)

private theorem getD_replicate_zero {n b : Nat} (hb : b < n) :
    (List.replicate n (0#64 : BitVec 64)).getD b 0#64 = 0#64 := by
  simp [List.getD, hb]

private theorem getD_set_self {l : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v := by
  simp [List.getD, List.getElem?_set_self hi]

private theorem getD_set_ne {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (hne : i ≠ j) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  simp [List.getD, List.getElem?_set_ne hne]

private theorem getLast?_append_cons {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys).getLast? = (y :: ys).getLast? := by
  rw [List.getLast?_append]
  cases h : (y :: ys).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil y ys)
  | some _ => rfl

private theorem list_split_unique {α : Type} {P : α → Prop}
    {a1 b1 c1 a2 b2 c2 : List α}
    (heq : a1 ++ b1 ++ c1 = a2 ++ b2 ++ c2) (hb1 : b1 ≠ []) (hb2 : b2 ≠ [])
    (h1b : ∀ x ∈ b1, P x) (h1ac : ∀ x ∈ a1 ++ c1, ¬ P x)
    (h2b : ∀ x ∈ b2, P x) (h2ac : ∀ x ∈ a2 ++ c2, ¬ P x) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have heq' : a1 ++ (b1 ++ c1) = a2 ++ (b2 ++ c2) := by simpa [List.append_assoc] using heq
  have ha : a1 = a2 := by
    rcases List.append_eq_append_iff.mp heq' with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
    · cases r with
      | nil => simpa using hr1.symm
      | cons x _ =>
        cases b1 with
        | nil => exact absurd rfl hb1
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hr2
          exact absurd (hr2.1 ▸ h1b y List.mem_cons_self)
            (h2ac x (List.mem_append_left _ (by rw [hr1]; simp)))
    · cases r with
      | nil => simpa using hr1
      | cons x _ =>
        cases b2 with
        | nil => exact absurd rfl hb2
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hr2
          exact absurd (hr2.1 ▸ h2b y List.mem_cons_self)
            (h1ac x (List.mem_append_left _ (by rw [hr1]; simp)))
  subst ha
  have hbc : b1 ++ c1 = b2 ++ c2 := List.append_cancel_left heq'
  have hb : b1 = b2 := by
    rcases List.append_eq_append_iff.mp hbc with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
    · cases r with
      | nil => simpa using hr1.symm
      | cons x _ =>
        exact absurd (h2b x (by rw [hr1]; simp)) (h1ac x (List.mem_append_right _ (by rw [hr2]; simp)))
    · cases r with
      | nil => simpa using hr1
      | cons x _ =>
        exact absurd (h1b x (by rw [hr1]; simp)) (h2ac x (List.mem_append_right _ (by rw [hr2]; simp)))
  subst hb
  exact ⟨rfl, rfl, List.append_cancel_left hbc⟩

private theorem list_split_disjoint {α : Type} {P Q : α → Prop}
    {pre mid suf preB midB sufB : List α}
    (heq : pre ++ mid ++ suf = preB ++ midB ++ sufB) (hmidNe : mid ≠ []) (hmidBNe : midB ≠ [])
    (hPmid : ∀ x ∈ mid, P x) (hQmid : ∀ x ∈ midB, Q x) (hdisj : ∀ x, P x → ¬ Q x) :
    (∃ suf1 : List α, pre = preB ++ midB ++ suf1 ∧ sufB = suf1 ++ mid ++ suf) ∨
    (∃ pre1 : List α, suf = pre1 ++ midB ++ sufB ∧ preB = pre ++ mid ++ pre1) := by
  have heq' : pre ++ (mid ++ suf) = preB ++ (midB ++ sufB) := by simpa [List.append_assoc] using heq
  rcases List.append_eq_append_iff.mp heq' with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
  · rcases List.append_eq_append_iff.mp hr2 with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
    · exact Or.inr ⟨u, by simpa [List.append_assoc] using hu2, by rw [hr1, hu1, List.append_assoc]⟩
    · cases u with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hu1 hu2
        exact Or.inr ⟨[], by simpa using hu2.symm, by rw [hr1, ← hu1, List.append_nil]⟩
      | cons x _ =>
        cases midB with
        | nil => exact absurd rfl hmidBNe
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hu2
          exact absurd (hu2.1 ▸ hQmid y List.mem_cons_self) (hdisj x (hPmid x (by rw [hu1]; simp)))
  · rcases List.append_eq_append_iff.mp hr2 with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
    · exact Or.inl ⟨u, by rw [hr1, hu1, List.append_assoc], by simpa [List.append_assoc] using hu2⟩
    · cases u with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hu1 hu2
        exact Or.inl ⟨[], by rw [hr1, ← hu1, List.append_nil], by simpa using hu2.symm⟩
      | cons x _ =>
        cases mid with
        | nil => exact absurd rfl hmidNe
        | cons y _ =>
          simp only [List.cons_append, List.cons.injEq] at hu2
          exact absurd (hQmid x (by rw [hu1]; simp)) (hdisj x (hu2.1 ▸ hPmid y List.mem_cons_self))

private theorem hashBucketsWf_other_bucket_splice {α : Type} {bc sentinel bp : BitVec 64}
    {pre mid mid' suf : List α} {b bC : Nat} {ptrOf hashOf : α → BitVec 64}
    (hne : b ≠ bC) (hmidNe : mid ≠ [])
    (hmid : ∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = bC)
    (hmid' : ∀ n ∈ mid', (constrainHash (hashOf n) bc).toNat = bC)
    (hprev :
      (bp = 0#64 → ∀ n ∈ pre ++ mid ++ suf, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
      (bp ≠ 0#64 → ∃ preB midB sufB, pre ++ mid ++ suf = preB ++ midB ++ sufB ∧ midB ≠ [] ∧
        (∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = b) ∧
        (∀ n ∈ preB ++ sufB, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
        bp = hashLastPtr sentinel preB ptrOf))
    (hptr : ∀ pre1 midB sufB, suf = pre1 ++ midB ++ sufB → midB ≠ [] →
      (∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = b) →
      hashLastPtr (hashLastPtr sentinel pre ptrOf) (mid ++ pre1) ptrOf =
        hashLastPtr (hashLastPtr sentinel pre ptrOf) (mid' ++ pre1) ptrOf) :
    (bp = 0#64 → ∀ n ∈ pre ++ mid' ++ suf, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
    (bp ≠ 0#64 → ∃ preB midB sufB, pre ++ mid' ++ suf = preB ++ midB ++ sufB ∧ midB ≠ [] ∧
      (∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = b) ∧
      (∀ n ∈ preB ++ sufB, (constrainHash (hashOf n) bc).toNat ≠ b) ∧
      bp = hashLastPtr sentinel preB ptrOf) := by
  refine ⟨fun hz n hn => ?_, fun hnz => ?_⟩
  · simp only [List.mem_append] at hn
    rcases hn with (h1 | h2) | h3
    · exact hprev.1 hz n (by simp [h1])
    · rw [hmid' n h2]; exact Ne.symm hne
    · exact hprev.1 hz n (by simp [h3])
  · obtain ⟨preB, midB, sufB, heqB, hmidBNe, hmidB, hpsB, hbpB⟩ := hprev.2 hnz
    rcases list_split_disjoint heqB hmidNe hmidBNe hmid hmidB (fun _ hp hq => hne (hq.symm.trans hp)) with
      ⟨suf1, hpreEq, hsufBEq⟩ | ⟨pre1, hsufEq, hpreBEq⟩
    · refine ⟨preB, midB, suf1 ++ mid' ++ suf, by rw [hpreEq]; simp [List.append_assoc],
        hmidBNe, hmidB, fun n hn => ?_, hbpB⟩
      simp only [List.mem_append] at hn
      rcases hn with h1 | ((h2 | h3) | h4)
      · exact hpsB n (List.mem_append_left _ h1)
      · exact hpsB n (List.mem_append_right _ (by rw [hsufBEq]; simp [h2]))
      · rw [hmid' n h3]; exact Ne.symm hne
      · exact hpsB n (List.mem_append_right _ (by rw [hsufBEq]; simp [h4]))
    · refine ⟨pre ++ mid' ++ pre1, midB, sufB, by rw [hsufEq]; simp [List.append_assoc],
        hmidBNe, hmidB, fun n hn => ?_, ?_⟩
      · simp only [List.mem_append] at hn
        rcases hn with ((h1 | h2) | h3) | h4
        · exact hpsB n (List.mem_append_left _ (by rw [hpreBEq]; simp [h1]))
        · rw [hmid' n h2]; exact Ne.symm hne
        · exact hpsB n (List.mem_append_left _ (by rw [hpreBEq]; simp [h3]))
        · exact hpsB n (List.mem_append_right _ h4)
      · rw [hbpB, hpreBEq, List.append_assoc, List.append_assoc]
        rw [hashLastPtr_append sentinel pre, hashLastPtr_append sentinel pre]
        exact hptr pre1 midB sufB hsufEq hmidBNe hmidB

theorem hashBucketsWf_zero {α : Type} (sentinel : BitVec 64) (ptrOf hashOf : α → BitVec 64) :
    HashBucketsWf 0#64 sentinel [] [] ptrOf hashOf :=
  ⟨rfl, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩

theorem hashBucketsWf_empty {α : Type} (bc sentinel : BitVec 64) (ptrOf hashOf : α → BitVec 64) :
    HashBucketsWf bc sentinel (List.replicate bc.toNat 0#64) [] ptrOf hashOf :=
  ⟨by simp, fun _ hb => ⟨fun _ _ hn => absurd hn List.not_mem_nil, fun hne => absurd (getD_replicate_zero hb) hne⟩⟩

theorem hashBucketsWf_congr_buckets {α : Type} {bc sentinel : BitVec 64}
    {b1 b2 : List (BitVec 64)} {ns : List α} {ptrOf hashOf : α → BitVec 64}
    (hlen : b1.length = b2.length) (hget : ∀ b < bc.toNat, b1.getD b 0#64 = b2.getD b 0#64) :
    HashBucketsWf bc sentinel b1 ns ptrOf hashOf ↔ HashBucketsWf bc sentinel b2 ns ptrOf hashOf := by
  constructor <;> intro ⟨hl, hwf⟩
  · exact ⟨hlen.symm.trans hl, fun b hb => by simpa only [← hget b hb] using hwf b hb⟩
  · exact ⟨hlen.trans hl, fun b hb => by simpa only [hget b hb] using hwf b hb⟩

theorem hashBucketsWf_map {α β : Type} {bc sentinel : BitVec 64} {buckets : List (BitVec 64)}
    {ns : List α} {p1 h1 : α → BitVec 64} {p2 h2 : β → BitVec 64} (f : α → β)
    (hcompat : ∀ x ∈ ns, p2 (f x) = p1 x ∧ h2 (f x) = h1 x)
    (hwf : HashBucketsWf bc sentinel buckets ns p1 h1) :
    HashBucketsWf bc sentinel buckets (ns.map f) p2 h2 := by
  refine ⟨hwf.1, fun b hb => ?_⟩
  obtain ⟨h0, hne⟩ := hwf.2 b hb
  refine ⟨fun hz y hy => ?_, fun hnz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [(hcompat x hx).2]; exact h0 hz x hx
  · obtain ⟨pre, mid, suf, hns, hmidNe, hmid, hps, hbp⟩ := hne hnz
    refine ⟨pre.map f, mid.map f, suf.map f, by simp [hns], by simp [hmidNe], ?_, ?_, ?_⟩
    · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [(hcompat x (by rw [hns]; simp [hx])).2]; exact hmid x hx
    · intro y hy; rw [← List.map_append] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [(hcompat x (by rw [hns]; rcases List.mem_append.mp hx with h | h <;> simp [h])).2]
      exact hps x hx
    · rw [hbp, hashLastPtr_map]
      exact hashLastPtr_congr_ptr sentinel pre p1 (fun x => p2 (f x))
        (fun x hx => (hcompat x (by rw [hns]; simp [hx])).1.symm)

theorem hashBucketsWf_bucket_lookup {α : Type} {bc sentinel h : BitVec 64}
    {buckets : List (BitVec 64)} {ns : List α} {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf) :
    let b := (constrainHash h bc).toNat
    (buckets.getD b 0#64 = 0#64 → ∀ n ∈ ns, constrainHash (hashOf n) bc ≠ constrainHash h bc) ∧
    (buckets.getD b 0#64 ≠ 0#64 →
      ∃ pre mid suf : List α, ns = pre ++ mid ++ suf ∧ mid ≠ [] ∧
        (∀ n ∈ mid, constrainHash (hashOf n) bc = constrainHash h bc) ∧
        (∀ n ∈ pre ++ suf, constrainHash (hashOf n) bc ≠ constrainHash h bc) ∧
        buckets.getD b 0#64 = hashLastPtr sentinel pre ptrOf) := by
  intro b
  obtain ⟨h0, hne⟩ := hwf.2 b (constrainHash_lt hbc)
  refine ⟨fun hz n hn heq => h0 hz n hn (congrArg BitVec.toNat heq), fun hnz => ?_⟩
  obtain ⟨pre, mid, suf, hns, hmidNe, hmid, hps, hbp⟩ := hne hnz
  exact ⟨pre, mid, suf, hns, hmidNe,
    fun n hn => BitVec.eq_of_toNat_eq (hmid n hn),
    fun n hn heq => hps n hn (congrArg BitVec.toNat heq), hbp⟩

theorem hashBucketsWf_append_same_run {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {done run : List α} {last : α}
    {ptrOf hashOf : α → BitVec 64}
    (hd : done.getLast? = some last)
    (hrun : ∀ n ∈ run, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf last) bc).toNat)
    (hwf : HashBucketsWf bc sentinel buckets done ptrOf hashOf) :
    HashBucketsWf bc sentinel buckets (done ++ run) ptrOf hashOf := by
  refine ⟨hwf.1, fun b hb => ?_⟩
  obtain ⟨h0, hne⟩ := hwf.2 b hb
  refine ⟨fun hz n hn => ?_, fun hnz => ?_⟩
  · rcases List.mem_append.mp hn with h1 | h2
    · exact h0 hz n h1
    · rw [hrun n h2]; exact h0 hz last (List.mem_of_getLast? hd)
  · obtain ⟨pre, mid, suf, hdone, hmidNe, hmid, hps, hbp⟩ := hne hnz
    by_cases hbb : (constrainHash (hashOf last) bc).toNat = b
    · have hsufNil : suf = [] := by
        cases hsf : suf with
        | nil => rfl
        | cons s srest =>
          rw [hdone, hsf, getLast?_append_cons] at hd
          exact absurd hbb (hps last (List.mem_append_right _ (by rw [hsf]; exact List.mem_of_getLast? hd)))
      subst hsufNil
      refine ⟨pre, mid ++ run, [], by rw [hdone]; simp [List.append_assoc],
        fun h => hmidNe (List.append_eq_nil_iff.mp h).1, fun n hn => ?_, hps, hbp⟩
      rcases List.mem_append.mp hn with h1 | h2
      · exact hmid n h1
      · exact (hrun n h2).trans hbb
    · refine ⟨pre, mid, suf ++ run, by rw [hdone]; simp [List.append_assoc], hmidNe, hmid, fun n hn => ?_, hbp⟩
      rcases List.mem_append.mp hn with h1 | h2
      · exact hps n (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h2 with h2a | h2b
        · exact hps n (List.mem_append_right _ h2a)
        · rw [hrun n h2b]; exact hbb

theorem hashBucketsWf_append_same {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {done : List α} {curr last : α}
    {ptrOf hashOf : α → BitVec 64}
    (hd : done.getLast? = some last)
    (hbEq : constrainHash (hashOf curr) bc = constrainHash (hashOf last) bc)
    (hwf : HashBucketsWf bc sentinel buckets done ptrOf hashOf) :
    HashBucketsWf bc sentinel buckets (done ++ [curr]) ptrOf hashOf :=
  hashBucketsWf_append_same_run hd
    (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact congrArg BitVec.toNat hbEq) hwf

theorem hashBucketsWf_append_new_run {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {done run : List α} {bC : Nat}
    {ptrOf hashOf : α → BitVec 64}
    (hbCLt : bC < bc.toNat) (hrunNe : run ≠ [])
    (hrun : ∀ n ∈ run, (constrainHash (hashOf n) bc).toNat = bC)
    (hlastNe : hashLastPtr sentinel done ptrOf ≠ 0#64)
    (hzero : buckets.getD bC 0#64 = 0#64)
    (hwf : HashBucketsWf bc sentinel buckets done ptrOf hashOf) :
    HashBucketsWf bc sentinel (buckets.set bC (hashLastPtr sentinel done ptrOf))
      (done ++ run) ptrOf hashOf := by
  have hbCB : bC < buckets.length := by rw [hwf.1]; exact hbCLt
  refine ⟨by simp [hwf.1], fun b hb => ?_⟩
  by_cases hbe : b = bC
  · subst hbe; rw [getD_set_self hbCB]
    exact ⟨fun hz => absurd hz hlastNe, fun _ =>
      ⟨done, run, [], by simp, hrunNe, hrun,
        fun n hn => by simp only [List.append_nil] at hn; exact (hwf.2 b hb).1 hzero n hn, rfl⟩⟩
  · rw [getD_set_ne (Ne.symm hbe)]
    obtain ⟨h0, hne⟩ := hwf.2 b hb
    refine ⟨fun hz n hn => ?_, fun hnz => ?_⟩
    · rcases List.mem_append.mp hn with h1 | h2
      · exact h0 hz n h1
      · rw [hrun n h2]; exact Ne.symm hbe
    · obtain ⟨pre, mid, suf, hdone, hmidNe, hmid, hps, hbp⟩ := hne hnz
      refine ⟨pre, mid, suf ++ run, by rw [hdone]; simp [List.append_assoc], hmidNe, hmid, fun n hn => ?_, hbp⟩
      rcases List.mem_append.mp hn with h1 | h2
      · exact hps n (List.mem_append_left _ h1)
      · rcases List.mem_append.mp h2 with h2a | h2b
        · exact hps n (List.mem_append_right _ h2a)
        · rw [hrun n h2b]; exact Ne.symm hbe

theorem hashBucketsWf_append_new {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {done : List α} {curr : α}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hlastNe : hashLastPtr sentinel done ptrOf ≠ 0#64)
    (hzero : buckets.getD (constrainHash (hashOf curr) bc).toNat 0#64 = 0#64)
    (hwf : HashBucketsWf bc sentinel buckets done ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (buckets.set (constrainHash (hashOf curr) bc).toNat (hashLastPtr sentinel done ptrOf))
      (done ++ [curr]) ptrOf hashOf :=
  hashBucketsWf_append_new_run (constrainHash_lt hbc) (List.cons_ne_nil curr [])
    (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; rfl) hlastNe hzero hwf

theorem hashBucketsWf_init {α : Type} {bc sentinel : BitVec 64} (n0 : α)
    (ptrOf hashOf : α → BitVec 64) (hbc : bc ≠ 0#64) (hsent : sentinel ≠ 0#64) :
    HashBucketsWf bc sentinel
      ((List.replicate bc.toNat 0#64).set (constrainHash (hashOf n0) bc).toNat sentinel)
      [n0] ptrOf hashOf :=
  hashBucketsWf_append_new (done := []) hbc hsent (getD_replicate_zero (constrainHash_lt hbc))
    (hashBucketsWf_empty bc sentinel ptrOf hashOf)

theorem hashBucketsWf_insert_mid_unchanged {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {pre mid1 mid2 suf run : List α} {bC : Nat}
    {ptrOf hashOf : α → BitVec 64}
    (hmidNe : mid1 ++ mid2 ≠ [])
    (hrun : ∀ n ∈ run, (constrainHash (hashOf n) bc).toNat = bC)
    (hmid : ∀ n ∈ mid1 ++ mid2, (constrainHash (hashOf n) bc).toNat = bC)
    (hps : ∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ bC)
    (hkeep : mid2 ≠ [] ∨ suf = [])
    (hwf : HashBucketsWf bc sentinel buckets (pre ++ (mid1 ++ mid2) ++ suf) ptrOf hashOf) :
    HashBucketsWf bc sentinel buckets (pre ++ (mid1 ++ run ++ mid2) ++ suf) ptrOf hashOf := by
  have hmid'Ne : mid1 ++ run ++ mid2 ≠ [] := fun h => by
    simp only [List.append_eq_nil_iff] at h
    exact hmidNe (by simp [h])
  have hmid' : ∀ n ∈ mid1 ++ run ++ mid2, (constrainHash (hashOf n) bc).toNat = bC := fun n hn => by
    simp only [List.mem_append] at hn
    rcases hn with (h1 | h2) | h3
    · exact hmid n (List.mem_append_left _ h1)
    · exact hrun n h2
    · exact hmid n (List.mem_append_right _ h3)
  refine ⟨hwf.1, fun b hb => ?_⟩
  by_cases hbe : b = bC
  · subst hbe
    obtain ⟨h0, hne⟩ := hwf.2 b hb
    refine ⟨fun hz => ?_, fun hnz => ?_⟩
    · cases hmb : mid1 ++ mid2 with
      | nil => exact absurd hmb hmidNe
      | cons m _ => exact absurd (hmid m (by rw [hmb]; simp)) (h0 hz m (by simp [hmb]))
    · obtain ⟨preB, midB, sufB, heqB, hmidBNe, hmidB, hpsB, hbpB⟩ := hne hnz
      have ⟨hpreEq, _, _⟩ := list_split_unique heqB hmidNe hmidBNe hmid hps hmidB hpsB
      exact ⟨pre, mid1 ++ run ++ mid2, suf, rfl, hmid'Ne, hmid', hps, by rw [hbpB, hpreEq]⟩
  · refine hashBucketsWf_other_bucket_splice hbe hmidNe hmid hmid' (hwf.2 b hb)
      (fun pre1 midB _ hsufEq hmidBNe _ => ?_)
    rcases hkeep with hmid2Ne | hsufNil
    · simp only [hashLastPtr_append]
      congr 1; exact hashLastPtr_eq_of_nonempty _ _ mid2 ptrOf hmid2Ne
    · subst hsufNil; cases midB with | nil => exact absurd rfl hmidBNe | cons _ _ => simp at hsufEq

theorem hashBucketsWf_splice_front {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {preB midB sufB eqRun : List α} {bC : Nat}
    {ptrOf hashOf : α → BitVec 64}
    (hmidBNe : midB ≠ [])
    (heqAll : ∀ n ∈ eqRun, (constrainHash (hashOf n) bc).toNat = bC)
    (hmidB : ∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = bC)
    (hpsB : ∀ n ∈ preB ++ sufB, (constrainHash (hashOf n) bc).toNat ≠ bC)
    (hwf : HashBucketsWf bc sentinel buckets (preB ++ midB ++ sufB) ptrOf hashOf) :
    HashBucketsWf bc sentinel buckets (preB ++ (eqRun ++ midB) ++ sufB) ptrOf hashOf := by
  simpa using hashBucketsWf_insert_mid_unchanged (mid1 := []) (mid2 := midB)
    (by simpa using hmidBNe) heqAll (by simpa using hmidB) hpsB (Or.inl hmidBNe) (by simpa using hwf)

theorem hashBucketsWf_insert_nonempty_bucket {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {preB midB sufB : List α} {cur : α}
    {ptrOf hashOf : α → BitVec 64}
    (hmidBNe : midB ≠ [])
    (hmidB : ∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf cur) bc).toNat)
    (hpsB : ∀ n ∈ preB ++ sufB, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf cur) bc).toNat)
    (hwf : HashBucketsWf bc sentinel buckets (preB ++ midB ++ sufB) ptrOf hashOf) :
    HashBucketsWf bc sentinel buckets (preB ++ (cur :: midB) ++ sufB) ptrOf hashOf :=
  hashBucketsWf_splice_front (eqRun := [cur]) hmidBNe
    (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; rfl) hmidB hpsB hwf

theorem hashBucketsWf_set_empty_bucket_run {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {ns run : List α} {bC : Nat}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hbCLt : bC < bc.toNat) (hsent : sentinel ≠ 0#64)
    (hrunNe : run ≠ []) (hrun : ∀ n ∈ run, (constrainHash (hashOf n) bc).toNat = bC)
    (hrunLastNe : hashLastPtr sentinel run ptrOf ≠ 0#64)
    (hzero : buckets.getD bC 0#64 = 0#64)
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (match ns with
        | [] => buckets.set bC sentinel
        | n0 :: _ =>
          (buckets.set bC sentinel).set (constrainHash (hashOf n0) bc).toNat
            (hashLastPtr sentinel run ptrOf))
      (run ++ ns) ptrOf hashOf := by
  have hbCB : bC < buckets.length := by rw [hwf.1]; exact hbCLt
  have hnoBC : ∀ n ∈ ns, (constrainHash (hashOf n) bc).toNat ≠ bC := (hwf.2 bC hbCLt).1 hzero
  cases ns with
  | nil =>
    refine ⟨by simp [hwf.1], fun b hb => ?_⟩
    by_cases hbe : b = bC
    · subst hbe; rw [getD_set_self hbCB]
      exact ⟨fun hz => absurd hz hsent, fun _ =>
        ⟨[], run, [], by simp, hrunNe, hrun, fun _ h => absurd h List.not_mem_nil, rfl⟩⟩
    · rw [getD_set_ne (Ne.symm hbe)]
      obtain ⟨_, hne⟩ := hwf.2 b hb
      refine ⟨fun _ n hn => by simp only [List.append_nil] at hn; rw [hrun n hn]; exact Ne.symm hbe,
        fun hnz => by obtain ⟨pre, mid, _, heq, hmidNe, _⟩ := hne hnz; cases pre <;> cases mid <;> simp at heq hmidNe⟩
  | cons n0 rest =>
    let bNext := (constrainHash (hashOf n0) bc).toNat
    have hbNextLt : bNext < bc.toNat := constrainHash_lt hbc
    have hbNextB : bNext < (buckets.set bC sentinel).length := by simp [hwf.1, hbNextLt]
    have hbNextNe : bNext ≠ bC := hnoBC n0 List.mem_cons_self
    refine ⟨by simp [hwf.1], fun b hb => ?_⟩
    by_cases hbN : b = bNext
    · subst hbN; rw [getD_set_self hbNextB]
      refine ⟨fun hz => absurd hz hrunLastNe, fun _ => ?_⟩
      have hnz : buckets.getD bNext 0#64 ≠ 0#64 := fun hz =>
        (hwf.2 bNext hbNextLt).1 hz n0 List.mem_cons_self rfl
      obtain ⟨pre, mid, suf, heq, hmidNe, hmid, hps, _⟩ := (hwf.2 bNext hbNextLt).2 hnz
      cases pre with
      | nil =>
        refine ⟨run, mid, suf, by simp only [List.nil_append] at heq; rw [heq]; simp [List.append_assoc],
          hmidNe, hmid, fun n hn => ?_, rfl⟩
        rcases List.mem_append.mp hn with h1 | h2
        · rw [hrun n h1]; exact Ne.symm hbNextNe
        · exact hps n (List.mem_append_right _ h2)
      | cons p _ =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact absurd rfl (heq.1 ▸ hps p (List.mem_append_left _ List.mem_cons_self))
    · rw [getD_set_ne (Ne.symm hbN)]
      by_cases hbe : b = bC
      · subst hbe; rw [getD_set_self hbCB]
        exact ⟨fun hz => absurd hz hsent, fun _ => ⟨[], run, n0 :: rest, rfl, hrunNe, hrun, hnoBC, rfl⟩⟩
      · rw [getD_set_ne (Ne.symm hbe)]
        obtain ⟨h0, hne⟩ := hwf.2 b hb
        refine ⟨fun hz n hn => ?_, fun hnz => ?_⟩
        · rcases List.mem_append.mp hn with h1 | h2
          · rw [hrun n h1]; exact Ne.symm hbe
          · exact h0 hz n h2
        · obtain ⟨pre, mid, suf, heq, hmidNe, hmid, hps, hbp⟩ := hne hnz
          have hpreNe : pre ≠ [] := fun hnil => by
            subst hnil; cases mid with
            | nil => exact absurd rfl hmidNe
            | cons m _ =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              exact hbN (heq.1 ▸ hmid m List.mem_cons_self).symm
          refine ⟨run ++ pre, mid, suf, by rw [heq]; simp [List.append_assoc], hmidNe, hmid, fun n hn => ?_, ?_⟩
          · simp only [List.mem_append] at hn
            rcases hn with (h1 | h2) | h3
            · rw [hrun n h1]; exact Ne.symm hbe
            · exact hps n (List.mem_append_left _ h2)
            · exact hps n (List.mem_append_right _ h3)
          · rw [hbp, hashLastPtr_append]; exact hashLastPtr_eq_of_nonempty _ _ pre ptrOf hpreNe

theorem hashBucketsWf_set_empty_bucket {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {ns : List α} {newNode : α}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hsent : sentinel ≠ 0#64) (hnewNe : ptrOf newNode ≠ 0#64)
    (hzero : buckets.getD (constrainHash (hashOf newNode) bc).toNat 0#64 = 0#64)
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (match ns with
        | [] => buckets.set (constrainHash (hashOf newNode) bc).toNat sentinel
        | n0 :: _ =>
          (buckets.set (constrainHash (hashOf newNode) bc).toNat sentinel).set
            (constrainHash (hashOf n0) bc).toNat (ptrOf newNode))
      (newNode :: ns) ptrOf hashOf :=
  hashBucketsWf_set_empty_bucket_run hbc (constrainHash_lt hbc) hsent
    (List.cons_ne_nil newNode []) (fun n hn => by simp at hn; subst hn; rfl) hnewNe hzero hwf

theorem hashBucketsWf_insert_after_pred_run {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {pre mid1 mid2 suf run : List α} {bC : Nat}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hmidNe : mid1 ++ mid2 ≠ []) (hrunNe : run ≠ [])
    (hrun : ∀ n ∈ run, (constrainHash (hashOf n) bc).toNat = bC)
    (hrunLastNe : hashLastPtr sentinel run ptrOf ≠ 0#64)
    (hmid : ∀ n ∈ mid1 ++ mid2, (constrainHash (hashOf n) bc).toNat = bC)
    (hps : ∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ bC)
    (hwf : HashBucketsWf bc sentinel buckets (pre ++ (mid1 ++ mid2) ++ suf) ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (match mid2, suf with
        | [], n0 :: _ =>
          buckets.set (constrainHash (hashOf n0) bc).toNat (hashLastPtr sentinel run ptrOf)
        | _, _ => buckets)
      (pre ++ (mid1 ++ run ++ mid2) ++ suf) ptrOf hashOf := by
  cases mid2 with
  | cons m2 ms2 =>
    exact hashBucketsWf_insert_mid_unchanged hmidNe hrun hmid hps (Or.inl (List.cons_ne_nil m2 ms2)) hwf
  | nil =>
    cases suf with
    | nil => exact hashBucketsWf_insert_mid_unchanged hmidNe hrun hmid hps (Or.inr rfl) hwf
    | cons n0 sufRest =>
      let bNext := (constrainHash (hashOf n0) bc).toNat
      have hbNextLt : bNext < bc.toNat := constrainHash_lt hbc
      have hbNextB : bNext < buckets.length := by rw [hwf.1]; exact hbNextLt
      have hbNextNe : bNext ≠ bC := hps n0 (List.mem_append_right _ List.mem_cons_self)
      have hmid1Ne : mid1 ≠ [] := by simpa using hmidNe
      have hmid'Ne : mid1 ++ run ≠ [] := fun h => hrunNe (List.append_eq_nil_iff.mp h).2
      have hmid' : ∀ n ∈ mid1 ++ run, (constrainHash (hashOf n) bc).toNat = bC := fun n hn => by
        rcases List.mem_append.mp hn with h1 | h2
        · exact hmid n (by simp [h1])
        · exact hrun n h2
      simp only [List.append_nil] at hmid hwf ⊢
      refine ⟨by simp [hwf.1], fun b hb => ?_⟩
      by_cases hbN : b = bNext
      · subst hbN; rw [getD_set_self hbNextB]
        refine ⟨fun hz => absurd hz hrunLastNe, fun _ => ?_⟩
        have hnz : buckets.getD bNext 0#64 ≠ 0#64 := fun hz => (hwf.2 bNext hbNextLt).1 hz n0 (by simp) rfl
        obtain ⟨preB, midB, sufB, heqB, hmidBNe, hmidB, hpsB, _⟩ := (hwf.2 bNext hbNextLt).2 hnz
        rcases list_split_disjoint heqB hmid1Ne hmidBNe hmid hmidB
            (fun _ hp hq => hbNextNe (hq.symm.trans hp)) with
          ⟨_, _, hsufBEq⟩ | ⟨pre1, hsufEq, hpreBEq⟩
        · exact absurd rfl (hpsB n0 (List.mem_append_right _ (by rw [hsufBEq]; simp)))
        · cases pre1 with
          | nil =>
            simp only [List.nil_append] at hsufEq
            refine ⟨pre ++ (mid1 ++ run), midB, sufB, by rw [hsufEq]; simp [List.append_assoc],
              hmidBNe, hmidB, fun n hn => ?_, ?_⟩
            · simp only [List.mem_append] at hn
              rcases hn with (h1 | (h2 | h3)) | h4
              · exact hpsB n (List.mem_append_left _ (by rw [hpreBEq]; simp [h1]))
              · exact hpsB n (List.mem_append_left _ (by rw [hpreBEq]; simp [h2]))
              · rw [hrun n h3]; exact Ne.symm hbNextNe
              · exact hpsB n (List.mem_append_right _ h4)
            · rw [hashLastPtr_append, hashLastPtr_append]
              exact (hashLastPtr_eq_of_nonempty _ _ run ptrOf hrunNe).symm
          | cons p1 _ =>
            simp only [List.cons_append, List.cons.injEq] at hsufEq
            exact absurd rfl (hsufEq.1 ▸ hpsB p1 (List.mem_append_left _ (by rw [hpreBEq]; simp)))
      · rw [getD_set_ne (Ne.symm hbN)]
        by_cases hbe : b = bC
        · subst hbe; obtain ⟨h0, hne⟩ := hwf.2 b hb
          refine ⟨fun hz => ?_, fun hnz => ?_⟩
          · cases mid1 with
            | nil => exact absurd rfl hmid1Ne
            | cons m _ => exact absurd (hmid m List.mem_cons_self) (h0 hz m (by simp))
          · obtain ⟨preB, midB, sufB, heqB, hmidBNe, hmidB, hpsB, hbpB⟩ := hne hnz
            have ⟨hpreEq, _, _⟩ := list_split_unique heqB hmid1Ne hmidBNe hmid hps hmidB hpsB
            exact ⟨pre, mid1 ++ run, n0 :: sufRest, rfl, hmid'Ne, hmid', hps, by rw [hbpB, hpreEq]⟩
        · refine hashBucketsWf_other_bucket_splice hbe hmid1Ne hmid hmid' (hwf.2 b hb)
            (fun pre1 midB _ hsufEq hmidBNe hmidB => ?_)
          have hpre1Ne : pre1 ≠ [] := fun hnil => by
            subst hnil; cases midB with
            | nil => exact absurd rfl hmidBNe
            | cons mB _ =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hsufEq
              exact hbN (hsufEq.1 ▸ hmidB mB List.mem_cons_self).symm
          simp only [hashLastPtr_append]
          exact hashLastPtr_eq_of_nonempty _ _ pre1 ptrOf hpre1Ne

theorem hashBucketsWf_insert_after_pred {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {pre mid1 mid2 suf : List α} {newNode : α}
    {ptrOf hashOf : α → BitVec 64}
    (hbc : bc ≠ 0#64) (hmidNe : mid1 ++ mid2 ≠ []) (hnewNe : ptrOf newNode ≠ 0#64)
    (hmid : ∀ n ∈ mid1 ++ mid2, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashOf newNode) bc).toNat)
    (hps : ∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashOf newNode) bc).toNat)
    (hwf : HashBucketsWf bc sentinel buckets (pre ++ (mid1 ++ mid2) ++ suf) ptrOf hashOf) :
    HashBucketsWf bc sentinel
      (match mid2, suf with
        | [], n0 :: _ => buckets.set (constrainHash (hashOf n0) bc).toNat (ptrOf newNode)
        | _, _ => buckets)
      (pre ++ (mid1 ++ newNode :: mid2) ++ suf) ptrOf hashOf := by
  have h := hashBucketsWf_insert_after_pred_run (run := [newNode]) hbc hmidNe
    (List.cons_ne_nil newNode []) (fun n hn => by simp at hn; subst hn; rfl) hnewNe hmid hps hwf
  have hlist : pre ++ (mid1 ++ [newNode] ++ mid2) ++ suf = pre ++ (mid1 ++ newNode :: mid2) ++ suf := by
    simp [List.append_assoc]
  rw [hlist] at h
  cases mid2 <;> cases suf <;> simpa using h

/-! ## 3. Key Consistency, Equal-Key Contiguity, & Chain Lookup -/

/-- Relational hash consistency across nodes: equal keys have equal cached hashes. -/
@[expose] def HashConsistent {α κ : Type} (keyOf : α → κ) (hashOf : α → BitVec 64)
    (ns : List α) : Prop :=
  ∀ n1 ∈ ns, ∀ n2 ∈ ns, keyOf n1 = keyOf n2 → hashOf n1 = hashOf n2

/-- Functional hash consistency with a fixed hash function `hashFn`. -/
@[expose] def HashConsistentWith {α κ : Type} (hashFn : κ → BitVec 64)
    (keyOf : α → κ) (hashOf : α → BitVec 64) (ns : List α) : Prop :=
  ∀ n ∈ ns, hashOf n = hashFn (keyOf n)

theorem HashConsistentWith.toHashConsistent {α κ : Type} {hashFn : κ → BitVec 64}
    {keyOf : α → κ} {hashOf : α → BitVec 64} {ns : List α}
    (h : HashConsistentWith hashFn keyOf hashOf ns) : HashConsistent keyOf hashOf ns :=
  fun n1 h1 n2 h2 hk => by rw [h n1 h1, h n2 h2, hk]

theorem hashConsistent_perm {α κ : Type} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {xs ys : List α} (hp : ys.Perm xs) (h : HashConsistent keyOf hashOf xs) :
    HashConsistent keyOf hashOf ys :=
  fun n1 h1 n2 h2 hk => h n1 (hp.mem_iff.mp h1) n2 (hp.mem_iff.mp h2) hk

theorem hashConsistentWith_perm {α κ : Type} {hashFn : κ → BitVec 64}
    {keyOf : α → κ} {hashOf : α → BitVec 64} {xs ys : List α}
    (hp : ys.Perm xs) (h : HashConsistentWith hashFn keyOf hashOf xs) :
    HashConsistentWith hashFn keyOf hashOf ys :=
  fun n hn => h n (hp.mem_iff.mp hn)

/-- `std::unordered_multimap` equal-key grouping invariant: whenever two nodes have the same key,
    every node between them has that same key. -/
@[expose] def EqualKeysContiguous {α κ : Type} (keyOf : α → κ) (xs : List α) : Prop :=
  ∀ (i j k : Nat) (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length),
    i ≤ j → j ≤ k → keyOf (xs[i]'hi) = keyOf (xs[k]'hk) → keyOf (xs[j]'hj) = keyOf (xs[i]'hi)

theorem equalKeysContiguous_nil {α κ : Type} (keyOf : α → κ) :
    EqualKeysContiguous keyOf ([] : List α) :=
  fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)

theorem equalKeysContiguous_of_const {α κ : Type} {keyOf : α → κ} {xs : List α} {k : κ}
    (h : ∀ x ∈ xs, keyOf x = k) : EqualKeysContiguous keyOf xs :=
  fun _ _ _ hi hj _ _ _ _ => by rw [h _ (List.getElem_mem hj), h _ (List.getElem_mem hi)]

theorem equalKeysContiguous_sublist_mid {α κ : Type} {keyOf : α → κ} {a b c : List α}
    (h : EqualKeysContiguous keyOf (a ++ b ++ c)) : EqualKeysContiguous keyOf b := by
  intro i j k hi hj hk hij hjk heq
  have hget : ∀ (m : Nat) (hm : m < b.length),
      (a ++ b ++ c)[a.length + m]'(by simp; omega) = b[m]'hm := fun m hm => by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have res := h (a.length + i) (a.length + j) (a.length + k) (by simp; omega) (by simp; omega)
    (by simp; omega) (by omega) (by omega) (by rw [hget i hi, hget k hk]; exact heq)
  rw [hget j hj, hget i hi] at res; exact res

theorem equalKeysContiguous_append_disj {α κ : Type} {keyOf : α → κ} {xs ys : List α}
    (hx : EqualKeysContiguous keyOf xs) (hy : EqualKeysContiguous keyOf ys)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, keyOf x ≠ keyOf y) :
    EqualKeysContiguous keyOf (xs ++ ys) := by
  intro i j k hi hj hk hij hjk heq
  by_cases hkx : k < xs.length
  · have hix : i < xs.length := by omega
    have hjx : j < xs.length := by omega
    simp only [List.getElem_append_left hix, List.getElem_append_left hjx,
      List.getElem_append_left hkx] at heq ⊢
    exact hx i j k hix hjx hkx hij hjk heq
  · by_cases hix : i < xs.length
    · have hky : k - xs.length < ys.length := by simp at hk; omega
      rw [List.getElem_append_left hix, List.getElem_append_right (by omega)] at heq
      exact absurd heq (hdisj xs[i] (List.getElem_mem hix) ys[k - xs.length] (List.getElem_mem hky))
    · have hiy : i - xs.length < ys.length := by simp at hi; omega
      have hjy : j - xs.length < ys.length := by simp at hj; omega
      have hky : k - xs.length < ys.length := by simp at hk; omega
      simp only [List.getElem_append_right (show xs.length ≤ i by omega),
        List.getElem_append_right (show xs.length ≤ j by omega),
        List.getElem_append_right (show xs.length ≤ k by omega)] at heq ⊢
      exact hy (i - xs.length) (j - xs.length) (k - xs.length) hiy hjy hky (by omega) (by omega) heq

/-- Pure model of `std::__1::__hash_table::find`'s bucket-chain scan starting at the first node
    of bucket `constrainHash h bc`. -/
@[expose] def hashChainFind {α κ : Type} [DecidableEq κ] (bc h : BitVec 64) (targetKey : κ)
    (keyOf : α → κ) (hashOf : α → BitVec 64) : List α → Option α
  | [] => none
  | n :: rest =>
    if hashOf n == h then
      if keyOf n == targetKey then some n
      else hashChainFind bc h targetKey keyOf hashOf rest
    else if constrainHash (hashOf n) bc == constrainHash h bc then
      hashChainFind bc h targetKey keyOf hashOf rest
    else none

theorem hashChainFind_eq_find?_of_prefix_closed {α κ : Type} [DecidableEq κ]
    (bc h : BitVec 64) (targetKey : κ) (keyOf : α → κ) (hashOf : α → BitVec 64) :
    ∀ (suffix : List α),
      (∀ n ∈ suffix, keyOf n = targetKey → hashOf n = h) →
      (∀ i j (hi : i < suffix.length) (hj : j < suffix.length), i ≤ j →
        constrainHash (hashOf (suffix[i]'hi)) bc ≠ constrainHash h bc →
        constrainHash (hashOf (suffix[j]'hj)) bc ≠ constrainHash h bc) →
      hashChainFind bc h targetKey keyOf hashOf suffix =
        suffix.find? (fun n => keyOf n == targetKey)
  | [], _, _ => rfl
  | n :: rest, hhashes, hprefix => by
    have hrestH : ∀ m ∈ rest, keyOf m = targetKey → hashOf m = h :=
      fun m hm => hhashes m (List.mem_cons_of_mem _ hm)
    have ih := hashChainFind_eq_find?_of_prefix_closed bc h targetKey keyOf hashOf rest hrestH
      (fun i j hi hj hij => hprefix (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij))
    simp only [hashChainFind, List.find?_cons]
    by_cases hh : hashOf n = h
    · simp only [hh, beq_self_eq_true, ↓reduceIte]
      by_cases hk : keyOf n = targetKey
      · simp [hk]
      · simp [beq_false_of_ne hk, ih]
    · have hneKey : keyOf n ≠ targetKey := fun heq => hh (hhashes n List.mem_cons_self heq)
      simp only [beq_false_of_ne hh, beq_false_of_ne hneKey, Bool.false_eq_true, ↓reduceIte]
      by_cases hch : constrainHash (hashOf n) bc = constrainHash h bc
      · simp [hch, ih]
      · simp only [beq_false_of_ne hch, Bool.false_eq_true, ↓reduceIte]
        symm; rw [List.find?_eq_none]
        intro m hm hmk
        rcases List.getElem_of_mem hm with ⟨j, hj, rfl⟩
        exact hprefix 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.zero_le _) hch
          (congrArg (fun x => constrainHash x bc) (hrestH rest[j] (List.getElem_mem hj) (beq_iff_eq.mp hmk)))

theorem hashChainFind_mid_suf_eq_find? {α κ : Type} [DecidableEq κ]
    {bc h : BitVec 64} {targetKey : κ} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {mid suf : List α}
    (hhashes : ∀ n ∈ mid ++ suf, keyOf n = targetKey → hashOf n = h)
    (hmid : ∀ n ∈ mid, constrainHash (hashOf n) bc = constrainHash h bc)
    (hsuf : ∀ n ∈ suf, constrainHash (hashOf n) bc ≠ constrainHash h bc) :
    hashChainFind bc h targetKey keyOf hashOf (mid ++ suf) =
      (mid ++ suf).find? (fun n => keyOf n == targetKey) := by
  refine hashChainFind_eq_find?_of_prefix_closed bc h targetKey keyOf hashOf (mid ++ suf) hhashes ?_
  intro i j hi hj hij hne
  have hiGe : mid.length ≤ i := Classical.byContradiction fun hlt => by
    have hlt' : i < mid.length := Nat.lt_of_not_ge hlt
    rw [List.getElem_append_left hlt'] at hne
    exact hne (hmid mid[i] (List.getElem_mem hlt'))
  rw [List.getElem_append_right (Nat.le_trans hiGe hij)]
  exact hsuf _ (List.getElem_mem (by simp at hj; omega))

theorem hashChainFind_eq_find? {α κ : Type} [DecidableEq κ]
    {bc h : BitVec 64} {targetKey : κ} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {pre mid suf : List α}
    (hhashes : ∀ n ∈ pre ++ mid ++ suf, keyOf n = targetKey → hashOf n = h)
    (hpre : ∀ n ∈ pre, constrainHash (hashOf n) bc ≠ constrainHash h bc)
    (hmid : ∀ n ∈ mid, constrainHash (hashOf n) bc = constrainHash h bc)
    (hsuf : ∀ n ∈ suf, constrainHash (hashOf n) bc ≠ constrainHash h bc) :
    hashChainFind bc h targetKey keyOf hashOf (mid ++ suf) =
      (pre ++ mid ++ suf).find? (fun n => keyOf n == targetKey) := by
  rw [hashChainFind_mid_suf_eq_find? (fun n hn => hhashes n (by simp [List.append_assoc, hn])) hmid hsuf]
  have hpreNone : pre.find? (fun n => keyOf n == targetKey) = none := by
    rw [List.find?_eq_none]
    intro n hn hk
    exact hpre n hn (congrArg (fun x => constrainHash x bc) (hhashes n (by simp [hn]) (beq_iff_eq.mp hk)))
  have hfind : (pre ++ mid ++ suf).find? (fun n => keyOf n == targetKey) =
      (mid ++ suf).find? (fun n => keyOf n == targetKey) := by
    rw [List.append_assoc, List.find?_append, hpreNone, Option.none_or]
  rw [hfind]

/-- Top-level pure result of `std::__1::__hash_table::find`. -/
@[expose] def hashTableFindResult {α κ : Type} [DecidableEq κ]
    (bc size bptr h : BitVec 64) (targetKey : κ)
    (keyOf : α → κ) (hashOf : α → BitVec 64) (suffix : List α) : Option α :=
  if bc == 0#64 then none
  else if size == 0#64 then none
  else if bptr == 0#64 then none
  else hashChainFind bc h targetKey keyOf hashOf suffix

theorem hashTableFindResult_eq_find? {α κ : Type} [DecidableEq κ]
    {bc sentinel size bptr h : BitVec 64} {targetKey : κ}
    {buckets : List (BitVec 64)} {ns suffix : List α}
    {ptrOf hashOf : α → BitVec 64} {keyOf : α → κ}
    (hbc0 : bc = 0#64 → ns = []) (hsz0 : size = 0#64 → ns = [])
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf)
    (hhashes : ∀ n ∈ ns, keyOf n = targetKey → hashOf n = h)
    (hbptr : bc ≠ 0#64 → bptr = buckets.getD (constrainHash h bc).toNat 0#64)
    (hsuf : bc ≠ 0#64 → size ≠ 0#64 → bptr ≠ 0#64 →
      ∃ pre mid suf, ns = pre ++ mid ++ suf ∧
        (∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = (constrainHash h bc).toNat) ∧
        (∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash h bc).toNat) ∧
        suffix = mid ++ suf) :
    hashTableFindResult bc size bptr h targetKey keyOf hashOf suffix =
      ns.find? (fun n => keyOf n == targetKey) := by
  unfold hashTableFindResult
  by_cases hbc : bc = 0#64
  · simp [hbc, hbc0 hbc]
  · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte]
    by_cases hsz : size = 0#64
    · simp [hsz, hsz0 hsz]
    · simp only [beq_false_of_ne hsz, Bool.false_eq_true, ↓reduceIte]
      by_cases hbp : bptr = 0#64
      · simp only [hbp, beq_self_eq_true, ↓reduceIte]
        have hbz : buckets.getD (constrainHash h bc).toNat 0#64 = 0#64 := (hbptr hbc).symm.trans hbp
        symm; rw [List.find?_eq_none]
        intro n hn hk
        exact (hashBucketsWf_bucket_lookup hbc hwf).1 hbz n hn
          (congrArg (fun x => constrainHash x bc) (hhashes n hn (beq_iff_eq.mp hk)))
      · simp only [beq_false_of_ne hbp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨pre, mid, suf, hns, hmid, hps, rfl⟩ := hsuf hbc hsz hbp
        subst hns
        exact hashChainFind_eq_find? hhashes
          (fun n hn heq => hps n (List.mem_append_left _ hn) (congrArg BitVec.toNat heq))
          (fun n hn => BitVec.eq_of_toNat_eq (hmid n hn))
          (fun n hn heq => hps n (List.mem_append_right _ hn) (congrArg BitVec.toNat heq))

theorem hashTableFindResult_eq_find?_of_hashConsistentWith {α κ : Type} [DecidableEq κ]
    {hashFn : κ → BitVec 64} {bc sentinel size bptr : BitVec 64} {targetKey : κ}
    {buckets : List (BitVec 64)} {ns suffix : List α}
    {ptrOf hashOf : α → BitVec 64} {keyOf : α → κ}
    (hbc0 : bc = 0#64 → ns = []) (hsz0 : size = 0#64 → ns = [])
    (hwf : HashBucketsWf bc sentinel buckets ns ptrOf hashOf)
    (hcons : HashConsistentWith hashFn keyOf hashOf ns)
    (hbptr : bc ≠ 0#64 → bptr = buckets.getD (constrainHash (hashFn targetKey) bc).toNat 0#64)
    (hsuf : bc ≠ 0#64 → size ≠ 0#64 → bptr ≠ 0#64 →
      ∃ pre mid suf, ns = pre ++ mid ++ suf ∧
        (∀ n ∈ mid, (constrainHash (hashOf n) bc).toNat = (constrainHash (hashFn targetKey) bc).toNat) ∧
        (∀ n ∈ pre ++ suf, (constrainHash (hashOf n) bc).toNat ≠ (constrainHash (hashFn targetKey) bc).toNat) ∧
        suffix = mid ++ suf) :
    hashTableFindResult bc size bptr (hashFn targetKey) targetKey keyOf hashOf suffix =
      ns.find? (fun n => keyOf n == targetKey) :=
  hashTableFindResult_eq_find? hbc0 hsz0 hwf (fun n hn hk => by rw [hcons n hn, hk]) hbptr hsuf

/-! ## 4. Deterministic Rehash Models (`__do_rehash<true>` & `__do_rehash<false>`) -/

theorem takeWhile_dropWhile_of_split {α : Type} (p : α → Bool) :
    ∀ (pre suf : List α), (∀ x ∈ pre, p x = true) →
      (match suf with | [] => True | y :: _ => p y = false) →
      (pre ++ suf).takeWhile p = pre ∧ (pre ++ suf).dropWhile p = suf
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], y :: _, _, hy => by simp [hy]
  | x :: xs, suf, hx, hy => by
    have hpx : p x = true := hx x List.mem_cons_self
    obtain ⟨ht, hd⟩ := takeWhile_dropWhile_of_split p xs suf
      (fun a ha => hx a (List.mem_cons_of_mem _ ha)) hy
    simp [hpx, ht, hd]

theorem perm_map_exists {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (hp : ys.Perm (xs.map f)) : ∃ xs' : List α, xs'.Perm xs ∧ xs'.map f = ys := by
  generalize h : xs.map f = zs at hp
  induction hp generalizing xs with
  | nil => cases xs with | nil => exact ⟨[], .nil, rfl⟩ | cons _ _ => simp at h
  | cons _ _ ih =>
    cases xs with
    | nil => simp at h
    | cons x xs' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨l', hpl', hmap'⟩ := ih hrest
      exact ⟨x :: l', hpl'.cons x, by simp [hmap']⟩
  | swap _ _ _ =>
    cases xs with
    | nil => simp at h
    | cons x1 xs1 =>
      cases xs1 with
      | nil => simp at h
      | cons x2 xs2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨x2 :: x1 :: xs2, (List.Perm.swap x2 x1 xs2).symm, rfl⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs1, hpx1, hm1⟩ := ih2 h
    obtain ⟨xs2, hpx2, hm2⟩ := ih1 hm1
    exact ⟨xs2, hpx2.trans hpx1, hm2⟩

private theorem length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | a :: xs => by
    simp only [List.dropWhile_cons]
    cases p a
    · exact Nat.le_refl _
    · exact Nat.le_trans (length_dropWhile_le p xs) (Nat.le_succ _)

private theorem list_any_map_congr {α β : Type} (f : α → β) (p1 : α → Bool) (p2 : β → Bool)
    (xs : List α) (hp : ∀ x ∈ xs, p2 (f x) = p1 x) : (xs.map f).any p2 = xs.any p1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [hp a List.mem_cons_self, ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

private theorem list_takeWhile_map_congr {α β : Type} (f : α → β) (p1 : α → Bool) (p2 : β → Bool)
    (xs : List α) (hp : ∀ x ∈ xs, p2 (f x) = p1 x) :
    (xs.map f).takeWhile p2 = (xs.takeWhile p1).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.takeWhile_cons, hp a List.mem_cons_self]
    cases p1 a with | false => rfl | true => simp [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

private theorem list_dropWhile_map_congr {α β : Type} (f : α → β) (p1 : α → Bool) (p2 : β → Bool)
    (xs : List α) (hp : ∀ x ∈ xs, p2 (f x) = p1 x) :
    (xs.map f).dropWhile p2 = (xs.dropWhile p1).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.dropWhile_cons, hp a List.mem_cons_self]
    cases p1 a with | false => rfl | true => exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))

/-- Single outer-loop step of `std::__1::__hash_table::__do_rehash<true>` (unique keys). -/
@[expose] def rehashUniqueStep {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (done : List α) (cur : α) : List α :=
  let bCur := (constrainHash (hashOf cur) targetBc).toNat
  let bLast? := done.getLast?.map (fun l => (constrainHash (hashOf l) targetBc).toNat)
  if bLast? = some bCur then done ++ [cur]
  else if done.any (fun n => (constrainHash (hashOf n) targetBc).toNat == bCur) then
    let preB := done.takeWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
    let remB := done.dropWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
    preB ++ (cur :: remB)
  else done ++ [cur]

@[expose] def rehashUniqueLoop {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (done : List α) : List α → List α
  | [] => done
  | cur :: rest => rehashUniqueLoop hashOf targetBc (rehashUniqueStep hashOf targetBc done cur) rest

@[expose] def rehashUniqueOrderOn {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (xs : List α) : List α :=
  if targetBc = 0#64 then xs
  else match xs with
  | [] => []
  | n0 :: rest => rehashUniqueLoop hashOf targetBc [n0] rest

@[expose] def rehashUniqueOrder (targetBc : BitVec 64) (xs : List HashNodeMeta) :
    List HashNodeMeta :=
  rehashUniqueOrderOn HashNodeMeta.hash targetBc xs

theorem rehashUniqueStep_perm {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (done : List α) (cur : α) :
    (rehashUniqueStep hashOf targetBc done cur).Perm (done ++ [cur]) := by
  unfold rehashUniqueStep; dsimp only []
  split
  · exact List.Perm.refl _
  · split
    · let p := fun n => (constrainHash (hashOf n) targetBc).toNat !=
        (constrainHash (hashOf cur) targetBc).toNat
      have hdone : done = done.takeWhile p ++ done.dropWhile p :=
        (List.takeWhile_append_dropWhile ..).symm
      conv => rhs; rw [hdone, List.append_assoc]
      exact (List.perm_append_comm (l₁ := [cur]) (l₂ := done.dropWhile p)).append_left _
    · exact List.Perm.refl _

theorem rehashUniqueLoop_perm {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (done todo : List α) :
    (rehashUniqueLoop hashOf targetBc done todo).Perm (done ++ todo) := by
  induction todo generalizing done with
  | nil => simp [rehashUniqueLoop]
  | cons cur rest ih =>
    refine (ih (rehashUniqueStep hashOf targetBc done cur)).trans ?_
    simpa [List.append_assoc] using (rehashUniqueStep_perm hashOf targetBc done cur).append_right rest

theorem rehashUniqueOrderOn_perm {α : Type} (hashOf : α → BitVec 64)
    (targetBc : BitVec 64) (xs : List α) :
    (rehashUniqueOrderOn hashOf targetBc xs).Perm xs := by
  unfold rehashUniqueOrderOn; split
  · exact List.Perm.refl _
  · cases xs with
    | nil => exact List.Perm.refl _
    | cons n0 rest => simpa using rehashUniqueLoop_perm hashOf targetBc [n0] rest

theorem rehashUniqueOrder_perm (targetBc : BitVec 64) (xs : List HashNodeMeta) :
    (rehashUniqueOrder targetBc xs).Perm xs :=
  rehashUniqueOrderOn_perm HashNodeMeta.hash targetBc xs

theorem rehashUniqueStep_map {α β : Type} (h1 : α → BitVec 64) (h2 : β → BitVec 64) (f : α → β)
    (targetBc : BitVec 64) (done : List α) (cur : α)
    (hcompat : ∀ x ∈ cur :: done, h2 (f x) = h1 x) :
    (rehashUniqueStep h1 targetBc done cur).map f =
      rehashUniqueStep h2 targetBc (done.map f) (f cur) := by
  have hcur : h2 (f cur) = h1 cur := hcompat cur List.mem_cons_self
  have hdone : ∀ x ∈ done, h2 (f x) = h1 x := fun x hx => hcompat x (List.mem_cons_of_mem _ hx)
  have hlast : (done.map f).getLast?.map (fun l => (constrainHash (h2 l) targetBc).toNat) =
      done.getLast?.map (fun l => (constrainHash (h1 l) targetBc).toNat) := by
    cases hgl : done.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp hgl]; rfl
    | some l => rw [List.getLast?_map, hgl]; simp [hdone l (List.mem_of_getLast? hgl)]
  unfold rehashUniqueStep; dsimp only []; rw [hcur, hlast]
  split
  · simp [List.map_append]
  · rw [list_any_map_congr f _ _ done (fun x hx => by rw [hdone x hx])]
    split
    · rw [list_takeWhile_map_congr f _ _ done (fun x hx => by rw [hdone x hx]),
          list_dropWhile_map_congr f _ _ done (fun x hx => by rw [hdone x hx])]
      simp [List.map_append]
    · simp [List.map_append]

theorem rehashUniqueOrderOn_map {α β : Type} (h1 : α → BitVec 64) (h2 : β → BitVec 64) (f : α → β)
    (targetBc : BitVec 64) (xs : List α) (hcompat : ∀ x ∈ xs, h2 (f x) = h1 x) :
    (rehashUniqueOrderOn h1 targetBc xs).map f = rehashUniqueOrderOn h2 targetBc (xs.map f) := by
  have hloop : ∀ (done todo : List α), (∀ x ∈ done ++ todo, h2 (f x) = h1 x) →
      (rehashUniqueLoop h1 targetBc done todo).map f =
        rehashUniqueLoop h2 targetBc (done.map f) (todo.map f) := by
    intro done todo
    induction todo generalizing done with
    | nil => intro _; rfl
    | cons cur rest ih =>
      intro hc
      simp only [rehashUniqueLoop, List.map_cons]
      rw [← rehashUniqueStep_map h1 h2 f targetBc done cur (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx <;> exact hc _ (by simp [hx]))]
      exact ih _ (fun x hx => by
        rcases List.mem_append.mp hx with hx1 | hx2
        · have hm := (rehashUniqueStep_perm h1 targetBc done cur).mem_iff.mp hx1
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hc x (by simp [hm])
          · exact hc x (by simp)
        · exact hc x (by simp [hx2]))
  unfold rehashUniqueOrderOn; split
  · rfl
  · cases xs with
    | nil => rfl
    | cons n0 rest => simpa using hloop [n0] rest (fun x hx => hcompat x (by simpa using hx))

theorem rehashUniqueStep_eq_append_same {α : Type} {hashOf : α → BitVec 64}
    {targetBc : BitVec 64} {done : List α} {cur last : α}
    (hlast : done.getLast? = some last)
    (hsame : (constrainHash (hashOf cur) targetBc).toNat = (constrainHash (hashOf last) targetBc).toNat) :
    rehashUniqueStep hashOf targetBc done cur = done ++ [cur] := by
  unfold rehashUniqueStep; simp [hlast, hsame]

theorem rehashUniqueStep_eq_append_new {α : Type} {hashOf : α → BitVec 64}
    {targetBc : BitVec 64} {done : List α} {cur : α}
    (hnone : ∀ n ∈ done, (constrainHash (hashOf n) targetBc).toNat ≠
      (constrainHash (hashOf cur) targetBc).toNat) :
    rehashUniqueStep hashOf targetBc done cur = done ++ [cur] := by
  unfold rehashUniqueStep; dsimp only []
  split
  · rfl
  · have hany : done.any (fun n => (constrainHash (hashOf n) targetBc).toNat ==
        (constrainHash (hashOf cur) targetBc).toNat) = false := by
      rw [List.any_eq_false]; intro n hn; simp [hnone n hn]
    simp [hany]

theorem rehashUniqueStep_eq_splice {α : Type} {hashOf : α → BitVec 64}
    {targetBc : BitVec 64} {preB midB sufB : List α} {cur last : α}
    (hlast : (preB ++ midB ++ sufB).getLast? = some last)
    (hbNe : (constrainHash (hashOf cur) targetBc).toNat ≠ (constrainHash (hashOf last) targetBc).toNat)
    (hmidNe : midB ≠ [])
    (hmid : ∀ n ∈ midB, (constrainHash (hashOf n) targetBc).toNat = (constrainHash (hashOf cur) targetBc).toNat)
    (hpre : ∀ n ∈ preB, (constrainHash (hashOf n) targetBc).toNat ≠ (constrainHash (hashOf cur) targetBc).toNat) :
    rehashUniqueStep hashOf targetBc (preB ++ midB ++ sufB) cur = preB ++ (cur :: midB) ++ sufB := by
  unfold rehashUniqueStep; dsimp only []
  rw [hlast]; simp only [Option.map_some, Option.some.injEq, Ne.symm hbNe, ↓reduceIte]
  cases hm : midB with
  | nil => exact absurd hm hmidNe
  | cons m0 mRest =>
    have hm0 : (constrainHash (hashOf m0) targetBc).toNat = (constrainHash (hashOf cur) targetBc).toNat :=
      hmid m0 (by rw [hm]; exact List.mem_cons_self)
    have hany : (preB ++ (m0 :: mRest) ++ sufB).any
        (fun n => (constrainHash (hashOf n) targetBc).toNat == (constrainHash (hashOf cur) targetBc).toNat) = true :=
      List.any_eq_true.mpr ⟨m0, by simp, beq_iff_eq.mpr hm0⟩
    simp only [hany, ↓reduceIte]
    have hsplit := takeWhile_dropWhile_of_split
      (fun n => (constrainHash (hashOf n) targetBc).toNat != (constrainHash (hashOf cur) targetBc).toNat)
      preB ((m0 :: mRest) ++ sufB) (fun x hx => by simp [hpre x hx]) (by simp [hm0])
    have hassoc : preB ++ (m0 :: mRest) ++ sufB = preB ++ ((m0 :: mRest) ++ sufB) := List.append_assoc ..
    rw [hassoc, hsplit.1, hsplit.2]; simp [List.append_assoc]

/-- Single outer-loop step of `std::__1::__hash_table::__do_rehash<false>` (multi keys),
    returning `(done', tail)`. -/
@[expose] def rehashMultiStep {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) (done : List α) (cur : α) (rest : List α) :
    List α × List α :=
  let bCur := (constrainHash (hashOf cur) targetBc).toNat
  let bLast? := done.getLast?.map (fun l => (constrainHash (hashOf l) targetBc).toNat)
  if bLast? = some bCur then (done ++ [cur], rest)
  else if done.any (fun n => (constrainHash (hashOf n) targetBc).toNat == bCur) then
    let preB := done.takeWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
    let remB := done.dropWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
    let eqRest := rest.takeWhile (fun n => decide (keyOf n = keyOf cur))
    let tail := rest.dropWhile (fun n => decide (keyOf n = keyOf cur))
    (preB ++ (cur :: eqRest) ++ remB, tail)
  else (done ++ [cur], rest)

/-- Pure deterministic outer-loop model of `std::__1::__hash_table::__do_rehash<false>`. -/
@[expose] def rehashDetLoopOn {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) (done todo : List α) : List α :=
  match todo with
  | [] => done
  | cur :: rest =>
    let bCur := (constrainHash (hashOf cur) targetBc).toNat
    let bLast? := done.getLast?.map (fun l => (constrainHash (hashOf l) targetBc).toNat)
    if bLast? = some bCur then
      rehashDetLoopOn hashOf keyOf targetBc (done ++ [cur]) rest
    else if done.any (fun n => (constrainHash (hashOf n) targetBc).toNat == bCur) then
      let preB := done.takeWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
      let remB := done.dropWhile (fun n => (constrainHash (hashOf n) targetBc).toNat != bCur)
      let eqRest := rest.takeWhile (fun n => decide (keyOf n = keyOf cur))
      let tail := rest.dropWhile (fun n => decide (keyOf n = keyOf cur))
      rehashDetLoopOn hashOf keyOf targetBc (preB ++ (cur :: eqRest) ++ remB) tail
    else
      rehashDetLoopOn hashOf keyOf targetBc (done ++ [cur]) rest
termination_by todo.length
decreasing_by
  · simp_wf
  · simp_wf
    have := length_dropWhile_le (fun n => decide (keyOf n = keyOf cur)) rest
    omega
  · simp_wf

theorem rehashDetLoopOn_cons {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) (done : List α) (cur : α) (rest : List α) :
    rehashDetLoopOn hashOf keyOf targetBc done (cur :: rest) =
      let res := rehashMultiStep hashOf keyOf targetBc done cur rest
      rehashDetLoopOn hashOf keyOf targetBc res.1 res.2 := by
  rw [rehashDetLoopOn]; unfold rehashMultiStep; dsimp only []
  split
  · rfl
  · split <;> rfl

@[expose] def rehashDetOrderOn {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) (xs : List α) : List α :=
  if targetBc = 0#64 then xs
  else match xs with
  | [] => []
  | n0 :: rest => rehashDetLoopOn hashOf keyOf targetBc [n0] rest

@[expose] def rehashDetOrder (targetBc : BitVec 64) (xs : List HashNodeKey) : List HashNodeKey :=
  rehashDetOrderOn (fun n : HashNodeKey => n.hash) HashNodeKey.key targetBc xs

theorem rehashDetLoopOn_perm {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) :
    ∀ (n : Nat) (done todo : List α), todo.length ≤ n →
      (rehashDetLoopOn hashOf keyOf targetBc done todo).Perm (done ++ todo)
  | 0, done, todo, hlen => by
    have hnil : todo = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; rw [rehashDetLoopOn]; simp
  | _ + 1, done, [], _ => by rw [rehashDetLoopOn]; simp
  | n + 1, done, cur :: rest, hlen => by
    rw [rehashDetLoopOn]; dsimp only []
    split
    · simpa [List.append_assoc] using rehashDetLoopOn_perm hashOf keyOf targetBc n (done ++ [cur])
        rest (by simp only [List.length_cons] at hlen; omega)
    · split
      · let bCur := (constrainHash (hashOf cur) targetBc).toNat
        let preB := done.takeWhile (fun x => (constrainHash (hashOf x) targetBc).toNat != bCur)
        let remB := done.dropWhile (fun x => (constrainHash (hashOf x) targetBc).toNat != bCur)
        let eqRest := rest.takeWhile (fun x => decide (keyOf x = keyOf cur))
        let tail := rest.dropWhile (fun x => decide (keyOf x = keyOf cur))
        have htailLe : tail.length ≤ n := by
          have : tail.length ≤ rest.length := length_dropWhile_le (fun x => decide (keyOf x = keyOf cur)) rest
          simp only [List.length_cons] at hlen; omega
        refine (rehashDetLoopOn_perm hashOf keyOf targetBc n
          (preB ++ (cur :: eqRest) ++ remB) tail htailLe).trans ?_
        have hdoneEq : done = preB ++ remB := (List.takeWhile_append_dropWhile ..).symm
        have hrestEq : rest = eqRest ++ tail := (List.takeWhile_append_dropWhile ..).symm
        rw [hdoneEq, hrestEq]
        have h1 : (preB ++ (cur :: eqRest) ++ remB) ++ tail = preB ++ ((cur :: eqRest) ++ remB) ++ tail := by
          simp [List.append_assoc]
        have h2 : (preB ++ remB) ++ (cur :: (eqRest ++ tail)) = preB ++ (remB ++ (cur :: eqRest)) ++ tail := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact (List.perm_append_comm.append_left preB).append_right tail
      · simpa [List.append_assoc] using rehashDetLoopOn_perm hashOf keyOf targetBc n (done ++ [cur])
          rest (by simp only [List.length_cons] at hlen; omega)

theorem rehashDetOrderOn_perm {α κ : Type} [DecidableEq κ] (hashOf : α → BitVec 64)
    (keyOf : α → κ) (targetBc : BitVec 64) (xs : List α) :
    (rehashDetOrderOn hashOf keyOf targetBc xs).Perm xs := by
  unfold rehashDetOrderOn; split
  · exact List.Perm.refl _
  · cases xs with
    | nil => exact List.Perm.refl _
    | cons n0 rest =>
      simpa using rehashDetLoopOn_perm hashOf keyOf targetBc rest.length [n0] rest (Nat.le_refl _)

theorem rehashDetOrder_perm (targetBc : BitVec 64) (xs : List HashNodeKey) :
    (rehashDetOrder targetBc xs).Perm xs :=
  rehashDetOrderOn_perm (fun n : HashNodeKey => n.hash) HashNodeKey.key targetBc xs

theorem rehashDetLoopOn_map {α β κ : Type} [DecidableEq κ]
    (h1 : α → BitVec 64) (k1 : α → κ) (h2 : β → BitVec 64) (k2 : β → κ)
    (f : α → β) (targetBc : BitVec 64) :
    ∀ (n : Nat) (done todo : List α), todo.length ≤ n →
      (∀ x ∈ done ++ todo, h2 (f x) = h1 x ∧ k2 (f x) = k1 x) →
      (rehashDetLoopOn h1 k1 targetBc done todo).map f =
        rehashDetLoopOn h2 k2 targetBc (done.map f) (todo.map f)
  | 0, done, todo, hlen, _ => by
    have hnil : todo = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; rw [rehashDetLoopOn, List.map_nil, rehashDetLoopOn]
  | _ + 1, done, [], _, _ => by rw [rehashDetLoopOn, List.map_nil, rehashDetLoopOn]
  | n + 1, done, cur :: rest, hlen, hcompat => by
    have hcur := hcompat cur (by simp)
    have hdoneC : ∀ x ∈ done, h2 (f x) = h1 x ∧ k2 (f x) = k1 x := fun x hx => hcompat x (by simp [hx])
    have hrestC : ∀ x ∈ rest, h2 (f x) = h1 x ∧ k2 (f x) = k1 x := fun x hx => hcompat x (by simp [hx])
    have hlast : (done.map f).getLast?.map (fun l => (constrainHash (h2 l) targetBc).toNat) =
        done.getLast?.map (fun l => (constrainHash (h1 l) targetBc).toNat) := by
      cases hgl : done.getLast? with
      | none => rw [List.getLast?_eq_none_iff.mp hgl]; rfl
      | some l => rw [List.getLast?_map, hgl]; simp [(hdoneC l (List.mem_of_getLast? hgl)).1]
    rw [rehashDetLoopOn, List.map_cons, rehashDetLoopOn]; dsimp only []; rw [hcur.1, hlast]
    split
    · simpa [List.map_append] using rehashDetLoopOn_map h1 k1 h2 k2 f targetBc n (done ++ [cur])
        rest (by simp only [List.length_cons] at hlen; omega)
        (fun x hx => hcompat x (by simpa [List.append_assoc] using hx))
    · rw [list_any_map_congr f _ _ done (fun x hx => by rw [(hdoneC x hx).1])]
      split
      · rw [list_takeWhile_map_congr f _ _ done (fun x hx => by rw [(hdoneC x hx).1]),
            list_dropWhile_map_congr f _ _ done (fun x hx => by rw [(hdoneC x hx).1]),
            list_takeWhile_map_congr f _ _ rest (fun x hx => by rw [(hrestC x hx).2, hcur.2]),
            list_dropWhile_map_congr f _ _ rest (fun x hx => by rw [(hrestC x hx).2, hcur.2])]
        have htailLe : (rest.dropWhile (fun x => decide (k1 x = k1 cur))).length ≤ n := by
          have := length_dropWhile_le (fun x => decide (k1 x = k1 cur)) rest
          simp only [List.length_cons] at hlen; omega
        have hcompat' : ∀ x ∈
            (done.takeWhile (fun x => (constrainHash (h1 x) targetBc).toNat != (constrainHash (h1 cur) targetBc).toNat) ++
              (cur :: rest.takeWhile (fun x => decide (k1 x = k1 cur))) ++
              done.dropWhile (fun x => (constrainHash (h1 x) targetBc).toNat != (constrainHash (h1 cur) targetBc).toNat)) ++
            rest.dropWhile (fun x => decide (k1 x = k1 cur)),
            h2 (f x) = h1 x ∧ k2 (f x) = k1 x := by
          intro x hx
          have hdoneEq : done = done.takeWhile (fun x => (constrainHash (h1 x) targetBc).toNat != (constrainHash (h1 cur) targetBc).toNat) ++
              done.dropWhile (fun x => (constrainHash (h1 x) targetBc).toNat != (constrainHash (h1 cur) targetBc).toNat) :=
            (List.takeWhile_append_dropWhile ..).symm
          have hrestEq : rest = rest.takeWhile (fun x => decide (k1 x = k1 cur)) ++
              rest.dropWhile (fun x => decide (k1 x = k1 cur)) :=
            (List.takeWhile_append_dropWhile ..).symm
          apply hcompat x; rw [hdoneEq, hrestEq]
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ((h | h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr (Or.inr h))
        simpa [List.map_append, List.map_cons] using rehashDetLoopOn_map h1 k1 h2 k2 f targetBc n _ _ htailLe hcompat'
      · simpa [List.map_append] using rehashDetLoopOn_map h1 k1 h2 k2 f targetBc n (done ++ [cur])
          rest (by simp only [List.length_cons] at hlen; omega)
          (fun x hx => hcompat x (by simpa [List.append_assoc] using hx))

theorem rehashDetOrderOn_map {α β κ : Type} [DecidableEq κ]
    (h1 : α → BitVec 64) (k1 : α → κ) (h2 : β → BitVec 64) (k2 : β → κ)
    (f : α → β) (targetBc : BitVec 64) (xs : List α)
    (hcompat : ∀ x ∈ xs, h2 (f x) = h1 x ∧ k2 (f x) = k1 x) :
    (rehashDetOrderOn h1 k1 targetBc xs).map f = rehashDetOrderOn h2 k2 targetBc (xs.map f) := by
  unfold rehashDetOrderOn; split
  · rfl
  · cases xs with
    | nil => rfl
    | cons n0 rest =>
      simpa using rehashDetLoopOn_map h1 k1 h2 k2 f targetBc rest.length [n0] rest (Nat.le_refl _)
        (fun x hx => hcompat x (by simpa using hx))

theorem rehashDetOrder_map (f : HashNodeKey → HashNodeKey) (targetBc : BitVec 64)
    (xs : List HashNodeKey) (hcompat : ∀ x ∈ xs, (f x).hash = x.hash ∧ (f x).key = x.key) :
    (rehashDetOrder targetBc xs).map f = rehashDetOrder targetBc (xs.map f) :=
  rehashDetOrderOn_map (fun n : HashNodeKey => n.hash) HashNodeKey.key
    (fun n : HashNodeKey => n.hash) HashNodeKey.key f targetBc xs hcompat

private theorem exists_append_of_getLast? {α : Type} {xs : List α} {last : α}
    (h : xs.getLast? = some last) : ∃ init : List α, xs = init ++ [last] := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h; exact ⟨[], rfl⟩
    | cons y ys =>
      simp only [List.getLast?_cons_cons] at h
      obtain ⟨init, hi⟩ := ih h
      exact ⟨x :: init, by rw [hi]; rfl⟩

private theorem equalKeysContiguous_no_sandwich {α κ : Type} {keyOf : α → κ} {a b c : List α}
    (h : EqualKeysContiguous keyOf (a ++ b ++ c))
    {x y z : α} (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) (hxz : keyOf x = keyOf z) :
    keyOf y = keyOf x := by
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
  have hi : ix < (a ++ b ++ c).length := by simp; omega
  have hj : a.length + iy < (a ++ b ++ c).length := by simp; omega
  have hk : a.length + b.length + iz < (a ++ b ++ c).length := by simp; omega
  have gx : (a ++ b ++ c)[ix]'hi = a[ix]'hix := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hix]
  have gy : (a ++ b ++ c)[a.length + iy]'hj = b[iy]'hiy := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have gz : (a ++ b ++ c)[a.length + b.length + iz]'hk = c[iz]'hiz := by
    rw [List.getElem_append_right (by simp)]
    have hsub : a.length + b.length + iz - (a ++ b).length = iz := by simp
    simp []
  have res := h ix (a.length + iy) (a.length + b.length + iz) hi hj hk (by omega) (by omega)
    (by rw [gx, gz]; exact hxz)
  rw [gy, gx] at res; exact res

/-- Splice-step preservation of `EqualKeysContiguous` for `__do_rehash<false>`. -/
theorem equalKeysContiguous_splice {α κ : Type} {hashOf : α → BitVec 64} {keyOf : α → κ}
    {targetBc : BitVec 64} {bIdx : Nat}
    {preB midB sufB eqRest tail : List α} {lastDone cur : α}
    (hlast : (preB ++ midB ++ sufB).getLast? = some lastDone)
    (hmidNe : midB ≠ [])
    (hmidB : ∀ n ∈ midB, (constrainHash (hashOf n) targetBc).toNat = bIdx)
    (hpreB : ∀ n ∈ preB, (constrainHash (hashOf n) targetBc).toNat ≠ bIdx)
    (hallKey : ∀ n ∈ cur :: eqRest, keyOf n = keyOf cur)
    (htailNe : match tail with | [] => True | t :: _ => keyOf t ≠ keyOf cur)
    (hbNe : constrainHash (hashOf cur) targetBc ≠ constrainHash (hashOf lastDone) targetBc)
    (hcons : HashConsistent keyOf hashOf ((preB ++ midB ++ sufB) ++ ((cur :: eqRest) ++ tail)))
    (heqc : EqualKeysContiguous keyOf ((preB ++ midB ++ sufB) ++ ((cur :: eqRest) ++ tail))) :
    EqualKeysContiguous keyOf ((preB ++ ((cur :: eqRest) ++ midB) ++ sufB) ++ tail) := by
  let done := preB ++ midB ++ sufB
  let grp := cur :: eqRest
  obtain ⟨init, hdoneInit⟩ := exists_append_of_getLast? hlast
  have hdoneFresh : ∀ d ∈ done, keyOf d ≠ keyOf cur := fun d hd hdk => by
    have hlastKey : keyOf lastDone = keyOf cur := by
      rw [show done = init ++ [lastDone] from hdoneInit] at hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hInit | rfl
      · have hEq : done ++ (grp ++ tail) = init ++ [lastDone] ++ (grp ++ tail) := by
          rw [show done = init ++ [lastDone] from hdoneInit]
        exact (equalKeysContiguous_no_sandwich (hEq ▸ heqc) hInit List.mem_cons_self
          (List.mem_append_left _ List.mem_cons_self) hdk).trans hdk
      · exact hdk
    exact hbNe (congrArg (fun h => constrainHash h targetBc)
      (hcons cur (by simp []) lastDone (List.mem_append_left _ (List.mem_of_getLast? hlast)) hlastKey.symm))
  have htailFresh : ∀ t ∈ tail, keyOf t ≠ keyOf cur := by
    cases tail with
    | nil => intro _ ht; cases ht
    | cons t0 tRest =>
      intro t ht htk
      rcases List.mem_cons.mp ht with rfl | htRest
      · exact htailNe htk
      · have hEq : done ++ (grp ++ (t0 :: tRest)) = (done ++ grp) ++ [t0] ++ tRest := by
          simp [List.append_assoc]
        exact htailNe (equalKeysContiguous_no_sandwich (hEq ▸ heqc)
          (List.mem_append_right _ List.mem_cons_self) List.mem_cons_self htRest htk.symm)
  have hpreDisj : ∀ x ∈ preB, ∀ y ∈ midB ++ sufB ++ tail, keyOf x ≠ keyOf y := fun x hx y hy hxy => by
    cases hm : midB with
    | nil => exact absurd hm hmidNe
    | cons m0 _ =>
      have hm0 : m0 ∈ midB := by rw [hm]; exact List.mem_cons_self
      simp only [List.mem_append] at hy
      rcases hy with (hyMid | hySuf) | hyTail
      · exact hpreB x hx (by rw [hcons x (by simp [hx]) y (by simp [hyMid]) hxy]; exact hmidB y hyMid)
      · have hEq : done ++ (grp ++ tail) = preB ++ midB ++ (sufB ++ grp ++ tail) := by
          simp [done, List.append_assoc]
        have hm0Key := equalKeysContiguous_no_sandwich (hEq ▸ heqc) hx hm0 (by simp [hySuf]) hxy
        exact hpreB x hx (by rw [hcons x (by simp [hx]) m0 (by simp [hm0]) hm0Key.symm]; exact hmidB m0 hm0)
      · have hEq : done ++ (grp ++ tail) = preB ++ midB ++ (sufB ++ grp ++ tail) := by
          simp [done, List.append_assoc]
        have hm0Key := equalKeysContiguous_no_sandwich (hEq ▸ heqc) hx hm0 (by simp [hyTail]) hxy
        exact hpreB x hx (by rw [hcons x (by simp [hx]) m0 (by simp [hm0]) hm0Key.symm]; exact hmidB m0 hm0)
  have hmidSufTailDisj : ∀ x ∈ midB ++ sufB, ∀ y ∈ tail, keyOf x ≠ keyOf y := fun x hx y hy hxy => by
    have hxDone : x ∈ done := by rcases List.mem_append.mp hx with h | h <;> simp [done, h]
    have hEq : done ++ (grp ++ tail) = done ++ grp ++ tail := by simp [List.append_assoc]
    have hcurKey := equalKeysContiguous_no_sandwich (hEq ▸ heqc) hxDone List.mem_cons_self hy hxy
    exact hdoneFresh x hxDone hcurKey.symm
  have hpreEqc := equalKeysContiguous_sublist_mid (a := []) (b := preB) (c := midB ++ sufB ++ grp ++ tail)
    (by simpa [done, grp, List.append_assoc] using heqc)
  have hgrpEqc := equalKeysContiguous_of_const hallKey
  have hmsEqc := equalKeysContiguous_sublist_mid (a := preB) (b := midB ++ sufB) (c := grp ++ tail)
    (by simpa [done, grp, List.append_assoc] using heqc)
  have htailEqc := equalKeysContiguous_sublist_mid (a := done ++ grp) (b := tail) (c := [])
    (by simpa [done, grp, List.append_assoc] using heqc)
  have hmsTail := equalKeysContiguous_append_disj hmsEqc htailEqc hmidSufTailDisj
  have hgrpMsTail := equalKeysContiguous_append_disj hgrpEqc hmsTail fun g hg z hz => by
    rw [hallKey g hg]; simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact (hdoneFresh z (by simp [done, hz])).symm
    · exact (hdoneFresh z (by simp [done, hz])).symm
    · exact (htailFresh z hz).symm
  have hall := equalKeysContiguous_append_disj hpreEqc hgrpMsTail fun x hx z hz => by
    simp only [List.mem_append] at hz
    rcases hz with hz | (hz | hz) | hz
    · rw [hallKey z hz]; exact hdoneFresh x (by simp [done, hx])
    · exact hpreDisj x hx z (by simp [hz])
    · exact hpreDisj x hx z (by simp [hz])
    · exact hpreDisj x hx z (by simp [hz])
  simpa [grp, List.append_assoc] using hall

private theorem takeWhile_all_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α), ∀ x ∈ xs.takeWhile p, p x = true
  | [], _, hx => absurd hx List.not_mem_nil
  | a :: xs, x, hx => by
    simp only [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hpa
      · exact takeWhile_all_true p xs x hx'

private theorem dropWhile_head_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), match xs.dropWhile p with | [] => True | y :: _ => p y = false
  | [] => trivial
  | a :: xs => by
    simp only [List.dropWhile_cons]
    cases hpa : p a with
    | false => exact hpa
    | true => exact dropWhile_head_false p xs

theorem rehashDetLoopOn_equalKeysContiguous {α κ : Type} [DecidableEq κ]
    (hashOf : α → BitVec 64) (keyOf : α → κ) (targetBc : BitVec 64) :
    ∀ (n : Nat) (done todo : List α), todo.length ≤ n → done ≠ [] →
      HashConsistent keyOf hashOf (done ++ todo) →
      EqualKeysContiguous keyOf (done ++ todo) →
      EqualKeysContiguous keyOf (rehashDetLoopOn hashOf keyOf targetBc done todo)
  | 0, done, todo, hlen, _, _, heqc => by
    have hnil : todo = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; rw [rehashDetLoopOn]; simpa using heqc
  | _ + 1, done, [], _, _, _, heqc => by rw [rehashDetLoopOn]; simpa using heqc
  | n + 1, done, cur :: rest, hlen, hdoneNe, hcons, heqc => by
    rw [rehashDetLoopOn]; dsimp only []
    split
    · exact rehashDetLoopOn_equalKeysContiguous hashOf keyOf targetBc n (done ++ [cur]) rest
        (by simp only [List.length_cons] at hlen; omega) (by simp)
        (by simpa [List.append_assoc] using hcons) (by simpa [List.append_assoc] using heqc)
    · rename_i hlastNe
      split
      · rename_i hany
        let bCur := (constrainHash (hashOf cur) targetBc).toNat
        let pB := fun x => (constrainHash (hashOf x) targetBc).toNat != bCur
        let pK := fun x => decide (keyOf x = keyOf cur)
        have hdoneEq : done = done.takeWhile pB ++ done.dropWhile pB :=
          (List.takeWhile_append_dropWhile ..).symm
        have hrestEq : rest = rest.takeWhile pK ++ rest.dropWhile pK :=
          (List.takeWhile_append_dropWhile ..).symm
        cases hrem : done.dropWhile pB with
        | nil =>
          rw [hrem, List.append_nil] at hdoneEq
          obtain ⟨m, hm, hmb⟩ := List.any_eq_true.mp hany
          have hpb := takeWhile_all_true pB done m (by rw [← hdoneEq]; exact hm)
          simp [pB, bCur, beq_iff_eq.mp hmb] at hpb
        | cons m0 remRest =>
          have hm0B : (constrainHash (hashOf m0) targetBc).toNat = bCur := by
            have hfalse := dropWhile_head_false pB done
            rw [hrem] at hfalse; simpa [pB] using hfalse
          have hpreB : ∀ x ∈ done.takeWhile pB, (constrainHash (hashOf x) targetBc).toNat ≠ bCur :=
            fun x hx => by simpa [pB] using takeWhile_all_true pB done x hx
          cases hgl : done.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hdoneNe
          | some lastDone =>
            have hbNe : constrainHash (hashOf cur) targetBc ≠ constrainHash (hashOf lastDone) targetBc :=
              fun hEq => hlastNe (by rw [hgl]; simp [hEq])
            have hdoneSplit : done = done.takeWhile pB ++ [m0] ++ remRest := by
              conv => lhs; rw [hdoneEq, hrem]
              simp
            have htailNe : match rest.dropWhile pK with | [] => True | t :: _ => keyOf t ≠ keyOf cur := by
              have h := dropWhile_head_false pK rest
              cases hdw : rest.dropWhile pK with
              | nil => trivial
              | cons y _ => rw [hdw] at h; exact of_decide_eq_false h
            have heqc' := equalKeysContiguous_splice
              (hlast := by rw [← hdoneSplit]; exact hgl)
              (hmidNe := List.cons_ne_nil m0 [])
              (hmidB := fun x hx => by simp at hx; subst hx; exact hm0B)
              (hpreB := hpreB)
              (hallKey := fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · rfl
                · exact of_decide_eq_true (takeWhile_all_true pK rest x hx'))
              (htailNe := htailNe) (hbNe := hbNe)
              (hcons := by rw [← hdoneSplit, List.cons_append, ← hrestEq]; exact hcons)
              (heqc := by rw [← hdoneSplit, List.cons_append, ← hrestEq]; exact heqc)
            have hpermStep : ((done.takeWhile pB ++ (cur :: rest.takeWhile pK) ++ (m0 :: remRest)) ++
                rest.dropWhile pK).Perm (done ++ (cur :: rest)) := by
              conv => rhs; rw [hdoneEq, hrem, hrestEq]
              have h1 : (done.takeWhile pB ++ (cur :: rest.takeWhile pK) ++ (m0 :: remRest)) ++ rest.dropWhile pK =
                  done.takeWhile pB ++ ((cur :: rest.takeWhile pK) ++ (m0 :: remRest)) ++ rest.dropWhile pK := by
                simp [List.append_assoc]
              have h2 : (done.takeWhile pB ++ (m0 :: remRest)) ++ (cur :: (rest.takeWhile pK ++ rest.dropWhile pK)) =
                  done.takeWhile pB ++ ((m0 :: remRest) ++ (cur :: rest.takeWhile pK)) ++ rest.dropWhile pK := by
                simp [List.append_assoc]
              rw [h1, h2]
              exact (List.perm_append_comm.append_left _).append_right _
            have htailLe : (rest.dropWhile pK).length ≤ n := by
              have := length_dropWhile_le pK rest; simp only [List.length_cons] at hlen; omega
            have hres := rehashDetLoopOn_equalKeysContiguous hashOf keyOf targetBc n
              (done.takeWhile pB ++ (cur :: rest.takeWhile pK) ++ (m0 :: remRest))
              (rest.dropWhile pK) htailLe (by simp [List.append_eq_nil_iff])
              (hashConsistent_perm hpermStep hcons) (by simpa [List.append_assoc] using heqc')
            simpa [pB, bCur, pK, hrem] using hres
      · exact rehashDetLoopOn_equalKeysContiguous hashOf keyOf targetBc n (done ++ [cur]) rest
          (by simp only [List.length_cons] at hlen; omega) (by simp)
          (by simpa [List.append_assoc] using hcons) (by simpa [List.append_assoc] using heqc)

theorem rehashDetOrderOn_equalKeysContiguous {α κ : Type} [DecidableEq κ]
    (hashOf : α → BitVec 64) (keyOf : α → κ) (targetBc : BitVec 64) (xs : List α)
    (hcons : HashConsistent keyOf hashOf xs) (heqc : EqualKeysContiguous keyOf xs) :
    EqualKeysContiguous keyOf (rehashDetOrderOn hashOf keyOf targetBc xs) := by
  unfold rehashDetOrderOn; split
  · exact heqc
  · cases xs with
    | nil => exact equalKeysContiguous_nil keyOf
    | cons n0 rest =>
      exact rehashDetLoopOn_equalKeysContiguous hashOf keyOf targetBc rest.length [n0] rest
        (Nat.le_refl _) (List.cons_ne_nil n0 []) (by simpa using hcons) (by simpa using heqc)

theorem rehashDetOrder_equalKeysContiguous (targetBc : BitVec 64) (xs : List HashNodeKey)
    (hcons : HashConsistent HashNodeKey.key (fun n : HashNodeKey => n.hash) xs)
    (heqc : EqualKeysContiguous HashNodeKey.key xs) :
    EqualKeysContiguous HashNodeKey.key (rehashDetOrder targetBc xs) :=
  rehashDetOrderOn_equalKeysContiguous (fun n : HashNodeKey => n.hash) HashNodeKey.key targetBc xs hcons heqc

theorem rehashMultiStep_eq_append_same {α κ : Type} [DecidableEq κ]
    {hashOf : α → BitVec 64} {keyOf : α → κ} {targetBc : BitVec 64}
    {done rest : List α} {cur last : α}
    (hlast : done.getLast? = some last)
    (hsame : (constrainHash (hashOf cur) targetBc).toNat = (constrainHash (hashOf last) targetBc).toNat) :
    rehashMultiStep hashOf keyOf targetBc done cur rest = (done ++ [cur], rest) := by
  unfold rehashMultiStep; simp [hlast, hsame]

theorem rehashMultiStep_eq_append_new {α κ : Type} [DecidableEq κ]
    {hashOf : α → BitVec 64} {keyOf : α → κ} {targetBc : BitVec 64}
    {done rest : List α} {cur : α}
    (hnone : ∀ n ∈ done, (constrainHash (hashOf n) targetBc).toNat ≠
      (constrainHash (hashOf cur) targetBc).toNat) :
    rehashMultiStep hashOf keyOf targetBc done cur rest = (done ++ [cur], rest) := by
  unfold rehashMultiStep; dsimp only []
  split
  · rfl
  · have hany : done.any (fun n => (constrainHash (hashOf n) targetBc).toNat ==
        (constrainHash (hashOf cur) targetBc).toNat) = false := by
      rw [List.any_eq_false]; intro n hn; simp [hnone n hn]
    simp [hany]

theorem rehashMultiStep_eq_splice {α κ : Type} [DecidableEq κ]
    {hashOf : α → BitVec 64} {keyOf : α → κ} {targetBc : BitVec 64}
    {preB midB sufB eqRest tail : List α} {cur last : α}
    (hlast : (preB ++ midB ++ sufB).getLast? = some last)
    (hbNe : (constrainHash (hashOf cur) targetBc).toNat ≠ (constrainHash (hashOf last) targetBc).toNat)
    (hmidNe : midB ≠ [])
    (hmid : ∀ n ∈ midB, (constrainHash (hashOf n) targetBc).toNat = (constrainHash (hashOf cur) targetBc).toNat)
    (hpre : ∀ n ∈ preB, (constrainHash (hashOf n) targetBc).toNat ≠ (constrainHash (hashOf cur) targetBc).toNat)
    (heqRest : ∀ n ∈ eqRest, keyOf n = keyOf cur)
    (htail : match tail with | [] => True | t :: _ => keyOf t ≠ keyOf cur) :
    rehashMultiStep hashOf keyOf targetBc (preB ++ midB ++ sufB) cur (eqRest ++ tail) =
      (preB ++ ((cur :: eqRest) ++ midB) ++ sufB, tail) := by
  unfold rehashMultiStep; dsimp only []
  rw [hlast]; simp only [Option.map_some, Option.some.injEq, Ne.symm hbNe, ↓reduceIte]
  cases hm : midB with
  | nil => exact absurd hm hmidNe
  | cons m0 mRest =>
    have hm0 : (constrainHash (hashOf m0) targetBc).toNat = (constrainHash (hashOf cur) targetBc).toNat :=
      hmid m0 (by rw [hm]; exact List.mem_cons_self)
    have hany : (preB ++ (m0 :: mRest) ++ sufB).any
        (fun n => (constrainHash (hashOf n) targetBc).toNat == (constrainHash (hashOf cur) targetBc).toNat) = true :=
      List.any_eq_true.mpr ⟨m0, by simp, beq_iff_eq.mpr hm0⟩
    simp only [hany, ↓reduceIte]
    have hsplitB := takeWhile_dropWhile_of_split
      (fun n => (constrainHash (hashOf n) targetBc).toNat != (constrainHash (hashOf cur) targetBc).toNat)
      preB ((m0 :: mRest) ++ sufB) (fun x hx => by simp [hpre x hx]) (by simp [hm0])
    have hsplitK := takeWhile_dropWhile_of_split
      (fun n => decide (keyOf n = keyOf cur)) eqRest tail
      (fun x hx => decide_eq_true (heqRest x hx))
      (by cases tail with | nil => trivial | cons _ _ => exact decide_eq_false htail)
    have hassoc : preB ++ (m0 :: mRest) ++ sufB = preB ++ ((m0 :: mRest) ++ sufB) := List.append_assoc ..
    rw [hassoc, hsplitB.1, hsplitB.2, hsplitK.1, hsplitK.2]; simp [List.append_assoc]

end VerifiedLibraries.Libcxx.Pure

end
