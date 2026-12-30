/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree

/-!
# Byte-Slice Lexicographical Order & Sorted `RbPtrTree` Model (`VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice`)

ISA-free pure model for LLVM `libc++` `std::__tree` instances keyed by unsigned byte slices
(`List (BitVec 8)`, modeling `std::string_view` / `{ptr, len}` 16-byte slices):
- `lexLtBytes` / `lexCmpBytes`: unsigned bytewise lexicographical order, with irreflexivity,
  asymmetry, transitivity, trichotomy, `StrictWeakOrder`, and index/prefix-stepping lemmas
  aligned with AArch64 byte-comparison loops.
- `SortedStrictBy` and `RbEntriesSorted` / `RbPtrTreeSorted`: strict key-sortedness over
  `RbPtrTree (List (BitVec 8) × V)`.
- `rbLookupKey`, `rbContainsKey`: entry-list and tree key lookup/membership.
- `RbZipperBounds`, zipper-based insertion sortedness, size, `leftmostPtr`, lookup, and
  `RbBalPost`-compatible preservation lemmas.
- `RbPtrTree.leftDepth`: maximum left-descent recursion depth for `__tree_deleter` stack bounds.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree` (zero
`ProofLib.Sep` imports).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Unsigned Bytewise Lexicographical Order (`lexLtBytes`) -/

/-- Unsigned bytewise lexicographical strict less-than on `List (BitVec 8)`:
    compares the first differing byte unsigned (`a[i] < b[i]`), breaking prefix ties by
    `a.length < b.length`. Matches `std::lexicographical_compare` / `std::string_view::operator<`. -/
@[expose] def lexLtBytes : List (BitVec 8) → List (BitVec 8) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else lexLtBytes as bs

/-- Three-way unsigned lexicographical comparison derived from `lexLtBytes`. -/
@[expose] def lexCmpBytes (a b : List (BitVec 8)) : Ordering :=
  if lexLtBytes a b then .lt
  else if lexLtBytes b a then .gt
  else .eq

@[simp] theorem lexLtBytes_nil_nil : lexLtBytes [] [] = false := rfl

@[simp] theorem lexLtBytes_nil_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    lexLtBytes [] (b :: bs) = true := rfl

@[simp] theorem lexLtBytes_cons_nil (a : BitVec 8) (as : List (BitVec 8)) :
    lexLtBytes (a :: as) [] = false := rfl

@[simp] theorem lexLtBytes_nil_left (b : List (BitVec 8)) :
    lexLtBytes [] b = decide (0 < b.length) := by
  cases b <;> rfl

@[simp] theorem lexLtBytes_nil_right (a : List (BitVec 8)) :
    lexLtBytes a [] = false := by
  cases a <;> rfl

theorem lexLtBytes_irrefl : ∀ (a : List (BitVec 8)), lexLtBytes a a = false
  | [] => rfl
  | a :: as => by
    simp only [lexLtBytes]
    have hlt : ¬ (a < a) := by
      intro h
      exact Nat.lt_irrefl a.toNat h
    simp [hlt, lexLtBytes_irrefl as]

theorem lexLtBytes_asymm : ∀ {a b : List (BitVec 8)},
    lexLtBytes a b = true → lexLtBytes b a = false
  | [], [], h => by simp at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [lexLtBytes] at h ⊢
    by_cases h1 : a < b
    · have h2 : ¬ (b < a) := by
        intro hba
        exact Nat.lt_asymm h1 hba
      simp [h1, h2]
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : b < a
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        simp [h1, h2, lexLtBytes_asymm h]

theorem lexLtBytes_trans : ∀ {a b c : List (BitVec 8)},
    lexLtBytes a b = true → lexLtBytes b c = true → lexLtBytes a c = true
  | [], [], _, h1, _ => by simp at h1
  | [], _ :: _, [], _, h2 => by simp at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLtBytes] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have hac : a < c := Nat.lt_trans hab hbc
        simp [hac]
      · simp only [hbc, ↓reduceIte] at h2
        by_cases hcb : c < b
        · simp [hcb] at h2
        · have heq : b = c := BitVec.eq_of_toNat_eq (by
            have h1' : ¬ b.toNat < c.toNat := hbc
            have h2' : ¬ c.toNat < b.toNat := hcb
            omega)
          subst heq
          simp [hab]
    · simp only [hab, ↓reduceIte] at h1
      by_cases hba : b < a
      · simp [hba] at h1
      · have heq : a = b := BitVec.eq_of_toNat_eq (by
          have h1' : ¬ a.toNat < b.toNat := hab
          have h2' : ¬ b.toNat < a.toNat := hba
          omega)
        subst heq
        simp only [hba, ↓reduceIte] at h1
        by_cases hac : a < c
        · simp [hac]
        · simp only [hac, ↓reduceIte] at h2 ⊢
          by_cases hca : c < a
          · simp [hca] at h2
          · simp only [hca, ↓reduceIte] at h2 ⊢
            exact lexLtBytes_trans h1 h2

theorem lexLtBytes_trichotomy : ∀ {a b : List (BitVec 8)},
    lexLtBytes a b = false → lexLtBytes b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hab, _ => by simp at hab
  | _ :: _, [], _, hba => by simp at hba
  | a :: as, b :: bs, hab, hba => by
    simp only [lexLtBytes] at hab hba
    by_cases h1 : a < b
    · simp [h1] at hab
    · simp only [h1, ↓reduceIte] at hab
      by_cases h2 : b < a
      · simp [h2] at hba
      · simp only [h2, ↓reduceIte] at hab hba
        have heq : a = b := BitVec.eq_of_toNat_eq (by
          have h1' : ¬ a.toNat < b.toNat := h1
          have h2' : ¬ b.toNat < a.toNat := h2
          omega)
        simp only [h1, ↓reduceIte] at hba
        rw [heq, lexLtBytes_trichotomy hab hba]

theorem lexLtBytes_total (a b : List (BitVec 8)) :
    lexLtBytes a b = true ∨ a = b ∨ lexLtBytes b a = true := by
  cases hab : lexLtBytes a b
  · cases hba : lexLtBytes b a
    · exact Or.inr (Or.inl (lexLtBytes_trichotomy hab hba))
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

theorem lexCmpBytes_eq_of_eq {a b : List (BitVec 8)} (h : lexCmpBytes a b = .eq) : a = b := by
  unfold lexCmpBytes at h
  cases hab : lexLtBytes a b
  · rw [hab] at h
    cases hba : lexLtBytes b a
    · exact lexLtBytes_trichotomy hab hba
    · simp [hba] at h
  · simp [hab] at h

theorem lexLtBytes_strictWeakOrder :
    RbTree.StrictWeakOrder (fun a b => lexLtBytes a b = true) lexCmpBytes where
  cmp_lt_iff a b := by
    simp only [lexCmpBytes]
    cases lexLtBytes a b
    · cases lexLtBytes b a <;> simp
    · simp
  cmp_gt_iff a b := by
    simp only [lexCmpBytes]
    cases hab : lexLtBytes a b
    · cases hba : lexLtBytes b a <;> simp
    · simp [lexLtBytes_asymm hab]
  irrefl a h := by simp [lexLtBytes_irrefl] at h
  trans h1 h2 := lexLtBytes_trans h1 h2
  equiv_subst_left heq hlt := (lexCmpBytes_eq_of_eq heq) ▸ hlt
  equiv_subst_right heq hlt := (lexCmpBytes_eq_of_eq heq) ▸ hlt

/-! ## 2. Step-by-Step Prefix & Index Lemmas for Byte-Comparison Loops -/

theorem lexLtBytes_append_prefix (p a b : List (BitVec 8)) :
    lexLtBytes (p ++ a) (p ++ b) = lexLtBytes a b := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, lexLtBytes]
    have hlt : ¬ (x < x) := fun h => Nat.lt_irrefl x.toNat h
    simp [hlt, ih]

theorem lexLtBytes_drop_step {a b : List (BitVec 8)} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    lexLtBytes (a.drop i) (b.drop i) =
      if a[i] < b[i] then true
      else if b[i] < a[i] then false
      else lexLtBytes (a.drop (i + 1)) (b.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
  rfl

theorem lexLtBytes_drop_lt {a b : List (BitVec 8)} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (hlt : a[i] < b[i]) :
    lexLtBytes (a.drop i) (b.drop i) = true := by
  rw [lexLtBytes_drop_step ha hb]
  simp [hlt]

theorem lexLtBytes_drop_gt {a b : List (BitVec 8)} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (hgt : b[i] < a[i]) :
    lexLtBytes (a.drop i) (b.drop i) = false := by
  rw [lexLtBytes_drop_step ha hb]
  have hna : ¬ (a[i] < b[i]) := fun h => Nat.lt_asymm h hgt
  simp [hna, hgt]

theorem lexLtBytes_drop_eq {a b : List (BitVec 8)} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (heq : a[i] = b[i]) :
    lexLtBytes (a.drop i) (b.drop i) = lexLtBytes (a.drop (i + 1)) (b.drop (i + 1)) := by
  rw [lexLtBytes_drop_step ha hb, heq]
  have hlt : ¬ (b[i] < b[i]) := fun h => Nat.lt_irrefl b[i].toNat h
  simp [hlt]

theorem lexLtBytes_drop_left_done {a b : List (BitVec 8)} {i : Nat}
    (ha : a.length ≤ i) :
    lexLtBytes (a.drop i) (b.drop i) = decide (i < b.length) := by
  rw [List.drop_eq_nil_of_le ha, lexLtBytes_nil_left, List.length_drop]
  by_cases h : i < b.length
  · simp [h, Nat.sub_pos_of_lt h]
  · simp [h, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]

theorem lexLtBytes_drop_right_done {a b : List (BitVec 8)} {i : Nat}
    (hb : b.length ≤ i) :
    lexLtBytes (a.drop i) (b.drop i) = false := by
  rw [List.drop_eq_nil_of_le hb, lexLtBytes_nil_right]

theorem lexLtBytes_eq_drop_of_prefix_eq {a b : List (BitVec 8)} :
    ∀ (i : Nat), i ≤ a.length → i ≤ b.length →
      (∀ (j : Nat) (hja : j < a.length) (hjb : j < b.length), j < i → a[j] = b[j]) →
      lexLtBytes a b = lexLtBytes (a.drop i) (b.drop i)
  | 0, _, _, _ => by simp
  | i + 1, ha, hb, hpre => by
    have ih := lexLtBytes_eq_drop_of_prefix_eq i (by omega) (by omega)
      (fun j hja hjb hj => hpre j hja hjb (by omega))
    rw [ih]
    exact lexLtBytes_drop_eq (by omega) (by omega) (hpre i (by omega) (by omega) (by omega))

theorem lexLtBytes_eq_of_prefix_and_drop {a b : List (BitVec 8)} {i : Nat}
    (heq : a.take i = b.take i) :
    lexLtBytes a b = lexLtBytes (a.drop i) (b.drop i) := by
  have h1 := lexLtBytes_append_prefix (a.take i) (a.drop i) (b.drop i)
  rw [List.take_append_drop] at h1
  rw [heq, List.take_append_drop] at h1
  exact h1

/-! ## 3. Strict Sortedness (`SortedStrictBy`, `RbEntriesSorted`) & Key Lookup -/

/-- Strictly increasing list predicate with respect to a strict boolean order `lt`. -/
@[expose] def SortedStrictBy {α : Type} (lt : α → α → Bool) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, lt x y = true) ∧ SortedStrictBy lt xs

@[simp] theorem sortedStrictBy_nil {α : Type} (lt : α → α → Bool) :
    SortedStrictBy lt [] := trivial

@[simp] theorem sortedStrictBy_singleton {α : Type} (lt : α → α → Bool) (x : α) :
    SortedStrictBy lt [x] := ⟨fun _ h => absurd h (by simp), trivial⟩

theorem sortedStrictBy_append {α : Type} {lt : α → α → Bool} {xs ys : List α}
    (hx : SortedStrictBy lt xs) (hy : SortedStrictBy lt ys)
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, lt x y = true) :
    SortedStrictBy lt (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rcases hx with ⟨hhead, htail⟩
    refine ⟨?_, ih htail (fun a ha b hb => hxy a (List.mem_cons_of_mem x ha) b hb)⟩
    intro y hyMem
    rcases List.mem_append.1 hyMem with hy1 | hy2
    · exact hhead y hy1
    · exact hxy x (List.mem_cons_self ..) y hy2

theorem sortedStrictBy_append_inv {α : Type} {lt : α → α → Bool} {xs ys : List α}
    (h : SortedStrictBy lt (xs ++ ys)) :
    SortedStrictBy lt xs ∧ SortedStrictBy lt ys ∧
      (∀ x ∈ xs, ∀ y ∈ ys, lt x y = true) := by
  induction xs with
  | nil => exact ⟨trivial, h, fun _ hm => absurd hm (by simp)⟩
  | cons x xs ih =>
    rcases h with ⟨hhead, htail⟩
    rcases ih htail with ⟨hxs, hys, hxy⟩
    refine ⟨⟨fun y hy => hhead y (List.mem_append_left ys hy), hxs⟩, hys, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact hhead b (List.mem_append_right xs hb)
    · exact hxy a ha' b hb

/-- Strict key-sortedness for pointer-labeled red-black tree entry lists keyed by byte slices. -/
@[expose] def RbEntriesSorted {V : Type}
    (entries : List (BitVec 64 × (List (BitVec 8) × V))) : Prop :=
  SortedStrictBy (fun e1 e2 => lexLtBytes e1.2.1 e2.2.1) entries

/-- Strict key-sortedness of an `RbPtrTree` keyed by byte slices. -/
@[expose] def RbPtrTreeSorted {V : Type}
    (t : RbPtrTree (List (BitVec 8) × V)) : Prop :=
  RbEntriesSorted t.toEntries

@[simp] theorem rbEntriesSorted_nil {V : Type} :
    RbEntriesSorted ([] : List (BitVec 64 × (List (BitVec 8) × V))) := trivial

@[simp] theorem rbPtrTreeSorted_empty {V : Type} :
    RbPtrTreeSorted (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)) := trivial

theorem rbEntriesSorted_node_iff {V : Type} {n : BitVec 64} {b : Bool}
    {k : List (BitVec 8)} {v : V} {l r : RbPtrTree (List (BitVec 8) × V)} :
    RbEntriesSorted (RbPtrTree.node n b (k, v) l r).toEntries ↔
      RbEntriesSorted l.toEntries ∧
      RbEntriesSorted r.toEntries ∧
      (∀ e ∈ l.toEntries, lexLtBytes e.2.1 k = true) ∧
      (∀ e ∈ r.toEntries, lexLtBytes k e.2.1 = true) := by
  simp only [RbEntriesSorted, RbPtrTree.toEntries]
  constructor
  · intro h
    rcases sortedStrictBy_append_inv h with ⟨hlMid, hr, hMidR⟩
    rcases sortedStrictBy_append_inv hlMid with ⟨hl, _, hLMid⟩
    refine ⟨hl, hr, ?_, ?_⟩
    · intro e he
      exact hLMid e he (n, (k, v)) (List.mem_singleton_self _)
    · intro e he
      exact hMidR (n, (k, v)) (List.mem_append_right _ (List.mem_singleton_self _)) e he
  · rintro ⟨hl, hr, hL, hR⟩
    have hlMid : SortedStrictBy (fun e1 e2 => lexLtBytes e1.2.1 e2.2.1)
        (l.toEntries ++ [(n, (k, v))]) := by
      refine sortedStrictBy_append hl (sortedStrictBy_singleton _ _) ?_
      intro e1 he1 e2 he2
      rcases List.mem_singleton.1 he2 with rfl
      exact hL e1 he1
    refine sortedStrictBy_append hlMid hr ?_
    intro e1 he1 e2 he2
    rcases List.mem_append.1 he1 with he1L | he1M
    · exact lexLtBytes_trans (hL e1 he1L) (hR e2 he2)
    · rcases List.mem_singleton.1 he1M with rfl
      exact hR e2 he2

/-- Look up `key` in a pointer-labeled entry list, returning `(nodePtr, value)`. -/
@[expose] def rbLookupKey {V : Type} (key : List (BitVec 8))
    (entries : List (BitVec 64 × (List (BitVec 8) × V))) : Option (BitVec 64 × V) :=
  (entries.find? (fun e => e.2.1 == key)).map (fun e => (e.1, e.2.2))

/-- Boolean membership test for `key` in a pointer-labeled entry list. -/
@[expose] def rbContainsKey {V : Type} (key : List (BitVec 8))
    (entries : List (BitVec 64 × (List (BitVec 8) × V))) : Bool :=
  (rbLookupKey key entries).isSome

@[simp] theorem rbLookupKey_nil {V : Type} (key : List (BitVec 8)) :
    rbLookupKey key ([] : List (BitVec 64 × (List (BitVec 8) × V))) = none := rfl

@[simp] theorem rbContainsKey_nil {V : Type} (key : List (BitVec 8)) :
    rbContainsKey key ([] : List (BitVec 64 × (List (BitVec 8) × V))) = false := rfl

theorem rbLookupKey_append {V : Type} (key : List (BitVec 8))
    (xs ys : List (BitVec 64 × (List (BitVec 8) × V))) :
    rbLookupKey key (xs ++ ys) = (rbLookupKey key xs).or (rbLookupKey key ys) := by
  induction xs with
  | nil => simp [rbLookupKey]
  | cons x xs ih =>
    simp only [List.cons_append, rbLookupKey, List.find?_cons] at ih ⊢
    cases (x.2.1 == key)
    · simp only [ih]
    · rfl

theorem rbLookupKey_none_of_forall_ne {V : Type} {key : List (BitVec 8)}
    {entries : List (BitVec 64 × (List (BitVec 8) × V))}
    (hne : ∀ e ∈ entries, e.2.1 ≠ key) :
    rbLookupKey key entries = none := by
  induction entries with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.2.1 ≠ key := hne x (List.mem_cons_self ..)
    have hbeq : (x.2.1 == key) = false := beq_false_of_ne hx
    simp only [rbLookupKey, List.find?_cons, hbeq]
    exact ih (fun e he => hne e (List.mem_cons_of_mem x he))

theorem rbLookupKey_none_of_all_lt {V : Type} {key : List (BitVec 8)}
    {entries : List (BitVec 64 × (List (BitVec 8) × V))}
    (hlt : ∀ e ∈ entries, lexLtBytes e.2.1 key = true) :
    rbLookupKey key entries = none :=
  rbLookupKey_none_of_forall_ne fun e he hEq => by
    have := hlt e he
    rw [hEq, lexLtBytes_irrefl] at this
    exact Bool.false_ne_true this

theorem rbLookupKey_none_of_all_gt {V : Type} {key : List (BitVec 8)}
    {entries : List (BitVec 64 × (List (BitVec 8) × V))}
    (hgt : ∀ e ∈ entries, lexLtBytes key e.2.1 = true) :
    rbLookupKey key entries = none :=
  rbLookupKey_none_of_forall_ne fun e he hEq => by
    have := hgt e he
    rw [hEq, lexLtBytes_irrefl] at this
    exact Bool.false_ne_true this

theorem rbLookupKey_singleton_self {V : Type} (n : BitVec 64) (key : List (BitVec 8)) (v : V) :
    rbLookupKey key [(n, (key, v))] = some (n, v) := by
  simp [rbLookupKey]

theorem rbLookupKey_singleton_ne {V : Type} {n : BitVec 64} {k key : List (BitVec 8)} {v : V}
    (hne : k ≠ key) :
    rbLookupKey key [(n, (k, v))] = none := by
  simp [rbLookupKey, beq_false_of_ne hne]

theorem rbLookupKey_node_eq {V : Type} {n : BitVec 64} {b : Bool}
    {k : List (BitVec 8)} {v : V} {l r : RbPtrTree (List (BitVec 8) × V)}
    (hsort : RbEntriesSorted (RbPtrTree.node n b (k, v) l r).toEntries) :
    rbLookupKey k (RbPtrTree.node n b (k, v) l r).toEntries = some (n, v) := by
  rcases rbEntriesSorted_node_iff.1 hsort with ⟨_, _, hL, _⟩
  rw [RbPtrTree.toEntries_node, rbLookupKey_append, rbLookupKey_append,
    rbLookupKey_none_of_all_lt hL, rbLookupKey_singleton_self]
  rfl

theorem rbLookupKey_node_lt {V : Type} {n : BitVec 64} {b : Bool}
    {key k : List (BitVec 8)} {v : V} {l r : RbPtrTree (List (BitVec 8) × V)}
    (hsort : RbEntriesSorted (RbPtrTree.node n b (k, v) l r).toEntries)
    (hlt : lexLtBytes key k = true) :
    rbLookupKey key (RbPtrTree.node n b (k, v) l r).toEntries = rbLookupKey key l.toEntries := by
  rcases rbEntriesSorted_node_iff.1 hsort with ⟨_, _, _, hR⟩
  have hne : k ≠ key := fun hEq => by
    rw [hEq, lexLtBytes_irrefl] at hlt; exact Bool.false_ne_true hlt
  have hRgt : ∀ e ∈ r.toEntries, lexLtBytes key e.2.1 = true :=
    fun e he => lexLtBytes_trans hlt (hR e he)
  rw [RbPtrTree.toEntries_node, rbLookupKey_append, rbLookupKey_append,
    rbLookupKey_singleton_ne hne, rbLookupKey_none_of_all_gt hRgt]
  cases rbLookupKey key l.toEntries <;> rfl

theorem rbLookupKey_node_gt {V : Type} {n : BitVec 64} {b : Bool}
    {key k : List (BitVec 8)} {v : V} {l r : RbPtrTree (List (BitVec 8) × V)}
    (hsort : RbEntriesSorted (RbPtrTree.node n b (k, v) l r).toEntries)
    (hgt : lexLtBytes k key = true) :
    rbLookupKey key (RbPtrTree.node n b (k, v) l r).toEntries = rbLookupKey key r.toEntries := by
  rcases rbEntriesSorted_node_iff.1 hsort with ⟨_, _, hL, _⟩
  have hne : k ≠ key := fun hEq => by
    rw [hEq, lexLtBytes_irrefl] at hgt; exact Bool.false_ne_true hgt
  have hLlt : ∀ e ∈ l.toEntries, lexLtBytes e.2.1 key = true :=
    fun e he => lexLtBytes_trans (hL e he) hgt
  rw [RbPtrTree.toEntries_node, rbLookupKey_append, rbLookupKey_append,
    rbLookupKey_none_of_all_lt hLlt, rbLookupKey_singleton_ne hne]
  rfl

/-! ## 4. Upward Zipper Sortedness, Insertion, & Rebalance Preservation -/

/-- Bounds predicate stating that `key` strictly respects every ancestor step along an upward
    zipper `zctx` (`key < p.key` for every `.left` step, `p.key < key` for every `.right` step). -/
@[expose] def RbZipperBounds {V : Type} :
    List (RbPtrStep (List (BitVec 8) × V)) → List (BitVec 8) → Prop
  | [], _ => True
  | .left _ _ kv _ :: rest, key => lexLtBytes key kv.1 = true ∧ RbZipperBounds rest key
  | .right _ _ kv _ :: rest, key => lexLtBytes kv.1 key = true ∧ RbZipperBounds rest key

/-- Insert a single entry `e` at the hole of an upward zipper `zctx` on entry lists. -/
@[expose] def rbInsertAtZipper {α : Type} (zctx : List (RbPtrStep α))
    (n : BitVec 64) (isBlack : Bool) (a : α) : RbPtrTree α :=
  rbPlugZipper zctx (.node n isBlack a .empty .empty)

theorem rbPlugZipper_sorted_split {V : Type} :
    ∀ (zctx : List (RbPtrStep (List (BitVec 8) × V))) (sub : RbPtrTree (List (BitVec 8) × V)),
      RbEntriesSorted (rbPlugZipper zctx sub).toEntries →
      RbEntriesSorted sub.toEntries ∧
        ∀ e ∈ sub.toEntries, RbZipperBounds zctx e.2.1
  | [], sub, h => ⟨h, fun _ _ => trivial⟩
  | .left p b kv r :: rest, sub, h => by
    rcases rbPlugZipper_sorted_split rest (.node p b kv sub r) h with ⟨hnode, hrest⟩
    rcases rbEntriesSorted_node_iff.1 hnode with ⟨hsub, _, hL, _⟩
    refine ⟨hsub, fun e he => ⟨hL e he, hrest e ?_⟩⟩
    simp only [RbPtrTree.toEntries_node, List.mem_append]
    exact Or.inl (Or.inl he)
  | .right p b kv l :: rest, sub, h => by
    rcases rbPlugZipper_sorted_split rest (.node p b kv l sub) h with ⟨hnode, hrest⟩
    rcases rbEntriesSorted_node_iff.1 hnode with ⟨_, hsub, _, hR⟩
    refine ⟨hsub, fun e he => ⟨hR e he, hrest e ?_⟩⟩
    simp only [RbPtrTree.toEntries_node, List.mem_append]
    exact Or.inr he

theorem rbPlugZipper_sorted_replace {V : Type} :
    ∀ (zctx : List (RbPtrStep (List (BitVec 8) × V)))
      (sub1 sub2 : RbPtrTree (List (BitVec 8) × V)),
      RbEntriesSorted (rbPlugZipper zctx sub1).toEntries →
      RbEntriesSorted sub2.toEntries →
      (∀ e ∈ sub2.toEntries, RbZipperBounds zctx e.2.1) →
      RbEntriesSorted (rbPlugZipper zctx sub2).toEntries
  | [], _, _, _, hsub2, _ => hsub2
  | .left p b kv r :: rest, sub1, sub2, h1, hsub2, hb2 => by
    have h1' : RbEntriesSorted (rbPlugZipper rest (.node p b kv sub1 r)).toEntries := h1
    rcases rbPlugZipper_sorted_split rest (.node p b kv sub1 r) h1' with ⟨hnode1, hrest1⟩
    rcases rbEntriesSorted_node_iff.1 hnode1 with ⟨_, hr, _, hR⟩
    have hnode2 : RbEntriesSorted (RbPtrTree.node p b kv sub2 r).toEntries :=
      rbEntriesSorted_node_iff.2 ⟨hsub2, hr, fun e he => (hb2 e he).1, hR⟩
    refine rbPlugZipper_sorted_replace rest (.node p b kv sub1 r) (.node p b kv sub2 r)
      h1' hnode2 ?_
    intro e he
    simp only [RbPtrTree.toEntries_node, List.mem_append, List.mem_singleton] at he
    rcases he with (heL | rfl) | heR
    · exact (hb2 e heL).2
    · exact hrest1 (p, kv) (by simp [RbPtrTree.toEntries_node])
    · exact hrest1 e (by simp [RbPtrTree.toEntries_node, heR])
  | .right p b kv l :: rest, sub1, sub2, h1, hsub2, hb2 => by
    have h1' : RbEntriesSorted (rbPlugZipper rest (.node p b kv l sub1)).toEntries := h1
    rcases rbPlugZipper_sorted_split rest (.node p b kv l sub1) h1' with ⟨hnode1, hrest1⟩
    rcases rbEntriesSorted_node_iff.1 hnode1 with ⟨hl, _, hL, _⟩
    have hnode2 : RbEntriesSorted (RbPtrTree.node p b kv l sub2).toEntries :=
      rbEntriesSorted_node_iff.2 ⟨hl, hsub2, hL, fun e he => (hb2 e he).1⟩
    refine rbPlugZipper_sorted_replace rest (.node p b kv l sub1) (.node p b kv l sub2)
      h1' hnode2 ?_
    intro e he
    simp only [RbPtrTree.toEntries_node, List.mem_append, List.mem_singleton] at he
    rcases he with (heL | rfl) | heR
    · exact hrest1 e (by simp [RbPtrTree.toEntries_node, heL])
    · exact hrest1 (p, kv) (by simp [RbPtrTree.toEntries_node])
    · exact (hb2 e heR).2

/-- Inserting a fresh leaf `(n, (k, v))` at an empty zipper hole whose ancestor bounds hold
    produces a strictly sorted tree. -/
theorem rbInsertAtZipper_sorted {V : Type}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))}
    {n : BitVec 64} {b : Bool} {k : List (BitVec 8)} {v : V}
    (hsort : RbEntriesSorted (rbPlugZipper zctx .empty).toEntries)
    (hbnd : RbZipperBounds zctx k) :
    RbEntriesSorted (rbInsertAtZipper zctx n b (k, v)).toEntries := by
  refine rbPlugZipper_sorted_replace zctx .empty (.node n b (k, v) .empty .empty) hsort
    (by simp [RbEntriesSorted, RbPtrTree.toEntries]) ?_
  intro e he
  simp only [RbPtrTree.toEntries_node, RbPtrTree.toEntries_empty, List.nil_append,
    List.append_nil, List.mem_singleton] at he
  rcases he with rfl
  exact hbnd

theorem rbPlugZipper_size_add {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (sub1 sub2 : RbPtrTree α),
      (rbPlugZipper zctx sub2).size + sub1.size = (rbPlugZipper zctx sub1).size + sub2.size
  | [], _, _ => by simp [rbPlugZipper]; omega
  | .left p b a r :: rest, sub1, sub2 => by
    have ih := rbPlugZipper_size_add rest (.node p b a sub1 r) (.node p b a sub2 r)
    simp only [rbPlugZipper, RbPtrStep.plug, RbPtrTree.size] at ih ⊢
    omega
  | .right p b a l :: rest, sub1, sub2 => by
    have ih := rbPlugZipper_size_add rest (.node p b a l sub1) (.node p b a l sub2)
    simp only [rbPlugZipper, RbPtrStep.plug, RbPtrTree.size] at ih ⊢
    omega

/-- Inserting a single node at an empty zipper hole increases `size` by `1`. -/
theorem rbInsertAtZipper_size {α : Type} (zctx : List (RbPtrStep α))
    (n : BitVec 64) (b : Bool) (a : α) :
    (rbInsertAtZipper zctx n b a).size = (rbPlugZipper zctx .empty).size + 1 := by
  have h := rbPlugZipper_size_add zctx .empty (.node n b a .empty .empty)
  simp only [RbPtrTree.size] at h
  unfold rbInsertAtZipper
  omega

/-- If every step in `zctx` is `.left`, inserting `(n, a)` makes `n` the new `leftmostPtr`. -/
theorem rbInsertAtZipper_leftmostPtr_allLeft {α : Type}
    {zctx : List (RbPtrStep α)} (endNode n : BitVec 64) (b : Bool) (a : α)
    (hall : RbZipperAllLeft zctx) :
    (rbInsertAtZipper zctx n b a).leftmostPtr endNode = n := by
  unfold rbInsertAtZipper
  rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq]
  have hsub : (RbPtrTree.node n b a .empty .empty).toEntries = [(n, a)] := by
    simp [RbPtrTree.toEntries]
  rw [hsub, rbPlugEntries_allLeft_cons zctx hall (n, a) []]
  rfl

/-- If `zctx` contains at least one `.right` step, plugging any subtree into `zctx` yields the
    same `leftmostPtr` (the leftmost element lies strictly to the left of the hole). -/
theorem rbPlugZipper_leftmostPtr_not_allLeft {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (endNode : BitVec 64) (sub1 sub2 : RbPtrTree α),
      ¬ RbZipperAllLeft zctx →
      (rbPlugZipper zctx sub1).leftmostPtr endNode =
        (rbPlugZipper zctx sub2).leftmostPtr endNode
  | [], _, _, _, hnot => absurd trivial hnot
  | .left p b a r :: rest, endNode, sub1, sub2, hnot => by
    have hnot' : ¬ RbZipperAllLeft rest := fun h => hnot h
    exact rbPlugZipper_leftmostPtr_not_allLeft rest endNode
      (.node p b a sub1 r) (.node p b a sub2 r) hnot'
  | .right p b a l :: rest, endNode, sub1, sub2, _ => by
    have hhead :
        ∀ (z : List (RbPtrStep α)) (t1 t2 : RbPtrTree α),
          t1.toEntries.head? = t2.toEntries.head? →
          t1.toEntries ≠ [] →
          (rbPlugZipper z t1).leftmostPtr endNode = (rbPlugZipper z t2).leftmostPtr endNode := by
      intro z
      induction z with
      | nil =>
        intro t1 t2 hhd _
        simp only [rbPlugZipper, RbPtrTree.leftmostPtr_eq_head?, hhd]
      | cons s rs ih =>
        intro t1 t2 hhd hne
        apply ih
        · cases s with
          | left sp sb sa sr =>
            simp only [RbPtrStep.plug, RbPtrTree.toEntries_node, List.append_assoc]
            cases h1 : t1.toEntries with
            | nil => exact absurd h1 hne
            | cons x xs =>
              rw [h1] at hhd
              cases h2 : t2.toEntries with
              | nil => simp [h2] at hhd
              | cons y ys =>
                simp only [h2, List.head?_cons, Option.some.injEq] at hhd
                simp [hhd]
          | right sp sb sa sl =>
            simp only [RbPtrStep.plug, RbPtrTree.toEntries_node, List.append_assoc]
            cases hL : sl.toEntries <;> simp
        · cases s with
          | left sp sb sa sr =>
            simp [RbPtrStep.plug, RbPtrTree.toEntries_node]
          | right sp sb sa sl =>
            simp [RbPtrStep.plug, RbPtrTree.toEntries_node]
    apply hhead rest (.node p b a l sub1) (.node p b a l sub2)
    · simp only [RbPtrTree.toEntries_node, List.append_assoc]
      cases l.toEntries <;> simp
    · simp [RbPtrTree.toEntries_node]

/-- If `zctx` is not all-left, inserting `(n, a)` preserves `leftmostPtr`. -/
theorem rbInsertAtZipper_leftmostPtr_not_allLeft {α : Type}
    {zctx : List (RbPtrStep α)} (endNode n : BitVec 64) (b : Bool) (a : α)
    (hnot : ¬ RbZipperAllLeft zctx) :
    (rbInsertAtZipper zctx n b a).leftmostPtr endNode =
      (rbPlugZipper zctx .empty).leftmostPtr endNode :=
  rbPlugZipper_leftmostPtr_not_allLeft zctx endNode (.node n b a .empty .empty) .empty hnot

theorem rbPlugZipper_lookup_focus {V : Type} :
    ∀ (zctx : List (RbPtrStep (List (BitVec 8) × V)))
      (sub : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8)),
      RbEntriesSorted (rbPlugZipper zctx sub).toEntries →
      RbZipperBounds zctx key →
      rbLookupKey key (rbPlugZipper zctx sub).toEntries = rbLookupKey key sub.toEntries
  | [], _, _, _, _ => rfl
  | .left p b kv r :: rest, sub, key, hsort, ⟨hlt, hrest⟩ => by
    have ih := rbPlugZipper_lookup_focus rest (.node p b kv sub r) key hsort hrest
    rcases rbPlugZipper_sorted_split rest (.node p b kv sub r) hsort with ⟨hnode, _⟩
    change rbLookupKey key (rbPlugZipper rest (.node p b kv sub r)).toEntries = _
    rw [ih, rbLookupKey_node_lt hnode hlt]
  | .right p b kv l :: rest, sub, key, hsort, ⟨hgt, hrest⟩ => by
    have ih := rbPlugZipper_lookup_focus rest (.node p b kv l sub) key hsort hrest
    rcases rbPlugZipper_sorted_split rest (.node p b kv l sub) hsort with ⟨hnode, _⟩
    change rbLookupKey key (rbPlugZipper rest (.node p b kv l sub)).toEntries = _
    rw [ih, rbLookupKey_node_gt hnode hgt]

/-- Looking up `key` after reaching an empty zipper hole returns `none`. -/
theorem rbPlugZipper_empty_lookup {V : Type}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))} {key : List (BitVec 8)}
    (hsort : RbEntriesSorted (rbPlugZipper zctx .empty).toEntries)
    (hbnd : RbZipperBounds zctx key) :
    rbLookupKey key (rbPlugZipper zctx .empty).toEntries = none := by
  rw [rbPlugZipper_lookup_focus zctx .empty key hsort hbnd]
  rfl

/-- Looking up the newly inserted key `k` returns `some (n, v)`. -/
theorem rbInsertAtZipper_lookup_self {V : Type}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))}
    {n : BitVec 64} {b : Bool} {k : List (BitVec 8)} {v : V}
    (hsort : RbEntriesSorted (rbPlugZipper zctx .empty).toEntries)
    (hbnd : RbZipperBounds zctx k) :
    rbLookupKey k (rbInsertAtZipper zctx n b (k, v)).toEntries = some (n, v) := by
  have hsort' := rbInsertAtZipper_sorted (n := n) (b := b) (v := v) hsort hbnd
  unfold rbInsertAtZipper at hsort' ⊢
  rw [rbPlugZipper_lookup_focus zctx (.node n b (k, v) .empty .empty) k hsort' hbnd]
  simp [RbPtrTree.toEntries, rbLookupKey]

/-- Looking up any other key `q ≠ k` is unchanged by inserting `(n, (k, v))`. -/
theorem rbInsertAtZipper_lookup_ne {V : Type}
    (zctx : List (RbPtrStep (List (BitVec 8) × V)))
    (n : BitVec 64) (b : Bool) (k q : List (BitVec 8)) (v : V)
    (hne : k ≠ q) :
    rbLookupKey q (rbInsertAtZipper zctx n b (k, v)).toEntries =
      rbLookupKey q (rbPlugZipper zctx .empty).toEntries := by
  unfold rbInsertAtZipper
  rw [rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]
  have hsub : (RbPtrTree.node n b (k, v) .empty .empty).toEntries = [(n, (k, v))] := by
    simp [RbPtrTree.toEntries]
  rw [hsub, RbPtrTree.toEntries_empty]
  have hgen :
      ∀ (z : List (RbPtrStep (List (BitVec 8) × V)))
        (m1 m2 : List (BitVec 64 × (List (BitVec 8) × V))),
        rbLookupKey q m1 = rbLookupKey q m2 →
        rbLookupKey q (rbPlugEntries z m1) = rbLookupKey q (rbPlugEntries z m2) := by
    intro z
    induction z with
    | nil => intro _ _ h; exact h
    | cons s rs ih =>
      intro m1 m2 h
      cases s with
      | left p pb pk r =>
        apply ih
        simp only [rbLookupKey_append, h]
      | right p pb pk l =>
        apply ih
        simp only [rbLookupKey_append, h]
  apply hgen
  simp [rbLookupKey_singleton_ne hne]

theorem rbInsertAtZipper_containsKey {V : Type}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))}
    {n : BitVec 64} {b : Bool} {k q : List (BitVec 8)} {v : V}
    (hsort : RbEntriesSorted (rbPlugZipper zctx .empty).toEntries)
    (hbnd : RbZipperBounds zctx k) :
    rbContainsKey q (rbInsertAtZipper zctx n b (k, v)).toEntries =
      (decide (q = k) || rbContainsKey q (rbPlugZipper zctx .empty).toEntries) := by
  by_cases hqk : q = k
  · subst hqk
    simp [rbContainsKey, rbInsertAtZipper_lookup_self hsort hbnd]
  · have hne : k ≠ q := Ne.symm hqk
    simp [rbContainsKey, hqk, rbInsertAtZipper_lookup_ne zctx n b k q v hne]

/-! ## 5. `RbBalPost`-Compatible Entries-Equality Preservation Lemmas -/

theorem rbEntriesSorted_of_toEntries_eq {V : Type}
    {t1 t2 : RbPtrTree (List (BitVec 8) × V)}
    (heq : t2.toEntries = t1.toEntries) (h : RbEntriesSorted t1.toEntries) :
    RbEntriesSorted t2.toEntries :=
  heq ▸ h

theorem rbPtrTreeSorted_of_toEntries_eq {V : Type}
    {t1 t2 : RbPtrTree (List (BitVec 8) × V)}
    (heq : t2.toEntries = t1.toEntries) (h : RbPtrTreeSorted t1) :
    RbPtrTreeSorted t2 := by
  unfold RbPtrTreeSorted at h ⊢
  exact heq ▸ h

theorem size_of_toEntries_eq {α : Type} {t1 t2 : RbPtrTree α}
    (heq : t2.toEntries = t1.toEntries) :
    t2.size = t1.size := by
  rw [RbPtrTree.size_eq_toEntries_length, RbPtrTree.size_eq_toEntries_length, heq]

theorem leftmostPtr_of_toEntries_eq {α : Type} (endNode : BitVec 64) {t1 t2 : RbPtrTree α}
    (heq : t2.toEntries = t1.toEntries) :
    t2.leftmostPtr endNode = t1.leftmostPtr endNode := by
  rw [RbPtrTree.leftmostPtr_eq_head?, RbPtrTree.leftmostPtr_eq_head?, heq]

theorem rbLookupKey_of_toEntries_eq {V : Type} (key : List (BitVec 8))
    {t1 t2 : RbPtrTree (List (BitVec 8) × V)}
    (heq : t2.toEntries = t1.toEntries) :
    rbLookupKey key t2.toEntries = rbLookupKey key t1.toEntries := by
  rw [heq]

theorem rbContainsKey_of_toEntries_eq {V : Type} (key : List (BitVec 8))
    {t1 t2 : RbPtrTree (List (BitVec 8) × V)}
    (heq : t2.toEntries = t1.toEntries) :
    rbContainsKey key t2.toEntries = rbContainsKey key t1.toEntries := by
  rw [heq]

/-! ## 6. Left-Recursion Depth for `__tree_deleter` Stack Bounds -/

/-- Maximum left-child recursion depth of an `RbPtrTree` (the exact recursive call depth of
    LLVM `libc++` `std::__1::__tree::__tree_deleter::operator()`, which recurses on `left` and
    iterates on `right`). -/
@[expose] def RbPtrTree.leftDepth {α : Type} : RbPtrTree α → Nat
  | .empty => 0
  | .node _ _ _ l r => max (l.leftDepth + 1) r.leftDepth

@[simp] theorem RbPtrTree.leftDepth_empty {α : Type} :
    (RbPtrTree.empty : RbPtrTree α).leftDepth = 0 := rfl

@[simp] theorem RbPtrTree.leftDepth_node {α : Type} (n : BitVec 64) (b : Bool) (a : α)
    (l r : RbPtrTree α) :
    (RbPtrTree.node n b a l r).leftDepth = max (l.leftDepth + 1) r.leftDepth := rfl

theorem RbPtrTree.leftDepth_le_size {α : Type} :
    ∀ (t : RbPtrTree α), t.leftDepth ≤ t.size
  | .empty => Nat.le_refl 0
  | .node _ _ _ l r => by
    have hl := l.leftDepth_le_size
    have hr := r.leftDepth_le_size
    simp only [leftDepth, size]
    omega

end VerifiedLibraries.Libcxx.Pure

end
