/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Zero-`Decidable` Sparse `Nat`-Keyed Radix Tree (`ProofLib.Core.V4.Core.NatOffsetMap`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, `0 TCB`,
  zero target-ISA imports).
- **Design**:
  Leaf-compressed binary radix trie (`NatOffsetMap α`) keyed by arbitrary `Nat` offsets using
  exclusively kernel-primitive `Nat.beq`, `Nat.land`, `Nat.shiftRight`, `Nat.sub`, `Nat.add`, and
  `Nat.mul` (zero `Decidable`, zero `DecidableEq`, zero `BEq`, zero `HashMap`, zero `dite`).
  - Key bijection per level:
    - `k = 0` → root `val` slot.
    - `k > 0`: let `k' = k - 1`, `b = k' &&& 1`, `q = k' >>> 1`:
      - `b = 0` (`k = 2 * q + 1`) → left child `l` at key `q`.
      - `b = 1` (`k = 2 * q + 2`) → right child `r` at key `q`.
  - `get?`, `erase`, `isEmpty`, `all`, `disjoint`, and `submap` are structurally recursive with
    zero `WellFounded.fix`.
  - `set` uses a 64-step structural-fuel fast path (`setFuel 64`) covering all keys `< 2^64 - 1`
    with zero `WellFounded.fix`, falling back to total `setSlow` only for `k ≥ 2^64 - 1` so every
    lookup theorem holds unconditionally for all `k : Nat`.
- **Key API**:
  - `empty`, `isEmpty`, `get?`, `set`, `erase`, `setMany`, `ofList`, `all`, `disjoint`, `submap`,
    `force`.
  - Soundness theorems: `get?_empty`, `get?_set`, `get?_set_self`, `get?_set_ne`, `get?_erase`,
    `get?_erase_self`, `get?_erase_ne`, `get?_setMany`, `get?_ofList`, `all_iff`, `disjoint_iff`,
    `submap_iff`.
-/

set_option autoImplicit false

namespace ProofLib.V4

public section

/-- Leaf-compressed binary radix tree keyed by `Nat` for `O(log M)` kernel-reducible lookups and
    updates without `Decidable` or `BEq` instances. -/
inductive NatOffsetMap (α : Type) where
  | empty
  | leaf (k : Nat) (v : α)
  | node (val : Option α) (l r : NatOffsetMap α)
  deriving Repr, Inhabited

namespace NatOffsetMap

/-! ## 1. Kernel-Primitive `Nat` & Option Helpers -/

private theorem nat_beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  Nat.beq_eq.to_iff

private theorem nat_beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab
    subst hab
    have ht : Nat.beq a a = true := nat_beq_iff.mpr rfl
    rw [ht] at h; cases h
  · intro hne
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact False.elim (hne (nat_beq_iff.mp hb))

private theorem nat_land_one_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& 1 = n % 2
  rw [Nat.and_one_is_mod]

private theorem nat_shiftRight_one_eq_div2 (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2
  exact Nat.shiftRight_eq_div_pow n 1

private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private theorem shiftRight_pred_lt {k : Nat} (_hne : k ≠ 0) :
    Nat.shiftRight (Nat.sub k 1) 1 < k := by
  rw [nat_shiftRight_one_eq_div2, nat_sub_eq]; omega

private theorem left_key_props (q : Nat) :
    Nat.beq (2 * q + 1) 0 = false ∧
    Nat.beq (Nat.land (Nat.sub (2 * q + 1) 1) 1) 0 = true ∧
    Nat.shiftRight (Nat.sub (2 * q + 1) 1) 1 = q := by
  refine ⟨nat_beq_false_iff.mpr (by omega), ?_, ?_⟩
  · rw [nat_beq_iff, nat_land_one_eq_mod2, nat_sub_eq]; omega
  · rw [nat_shiftRight_one_eq_div2, nat_sub_eq]; omega

private theorem right_key_props (q : Nat) :
    Nat.beq (2 * q + 2) 0 = false ∧
    Nat.beq (Nat.land (Nat.sub (2 * q + 2) 1) 1) 0 = false ∧
    Nat.shiftRight (Nat.sub (2 * q + 2) 1) 1 = q := by
  refine ⟨nat_beq_false_iff.mpr (by omega), ?_, ?_⟩
  · rw [nat_beq_false_iff, nat_land_one_eq_mod2, nat_sub_eq]; omega
  · rw [nat_shiftRight_one_eq_div2, nat_sub_eq]; omega

/-- Root-slot predicate helper for `allAux`. -/
@[expose] def optAll {α : Type} (p : α → Bool) : Option α → Bool
  | none => true
  | some v => p v

/-- Root-slot disjointness helper for `disjoint`. -/
@[expose] def optDisjoint {α β : Type} : Option α → Option β → Bool
  | some _, some _ => false
  | _, _ => true

/-- Root-slot relation helper for `submap`. -/
@[expose] def optSubmap {α β : Type} (rel : α → β → Bool) : Option α → Option β → Bool
  | none, _ => true
  | some x, some y => rel x y
  | some _, none => false

/-! ## 2. Core Operations -/

/-- Smart node constructor collapsing empty or root-only nodes so emptied subtrees do not linger. -/
@[expose] def mkNode {α : Type} (val : Option α) (l r : NatOffsetMap α) : NatOffsetMap α :=
  match val, l, r with
  | none, .empty, .empty => .empty
  | some v, .empty, .empty => .leaf 0 v
  | _, _, _ => .node val l r

/-- Returns `true` iff the map contains no bindings (`O(1)` for maps built via `empty`/`set`/`erase`). -/
@[expose] def isEmpty {α : Type} : NatOffsetMap α → Bool
  | .empty => true
  | .leaf _ _ => false
  | .node val l r =>
      match val with
      | some _ => false
      | none =>
          match isEmpty l with
          | false => false
          | true => isEmpty r

/-- `O(log M)` lookup using only kernel-primitive `Nat` ops (structurally recursive on the tree). -/
@[expose] def get? {α : Type} : NatOffsetMap α → Nat → Option α
  | .empty, _ => none
  | .leaf k0 v0, k =>
      match Nat.beq k k0 with
      | true => some v0
      | false => none
  | .node val l r, k =>
      match Nat.beq k 0 with
      | true => val
      | false =>
          let k' := Nat.sub k 1
          let q := Nat.shiftRight k' 1
          match Nat.beq (Nat.land k' 1) 0 with
          | true => l.get? q
          | false => r.get? q

/-- Expand a single leaf one radix level into `(val, l, r)` fields. -/
@[expose] def splitLeaf {α : Type} (k0 : Nat) (v0 : α) :
    Option α × NatOffsetMap α × NatOffsetMap α :=
  match Nat.beq k0 0 with
  | true => (some v0, .empty, .empty)
  | false =>
      let k0' := Nat.sub k0 1
      let q0 := Nat.shiftRight k0' 1
      match Nat.beq (Nat.land k0' 1) 0 with
      | true => (none, .leaf q0 v0, .empty)
      | false => (none, .empty, .leaf q0 v0)

/-- Total fallback insertion for keys `≥ 2^64 - 1` (never entered by `set` on `< 2^64 - 1` keys). -/
@[expose] def setSlow {α : Type} (t : NatOffsetMap α) (k : Nat) (v : α) : NatOffsetMap α :=
  match t with
  | .empty => .leaf k v
  | .leaf k0 v0 =>
      match Nat.beq k k0 with
      | true => .leaf k0 v
      | false =>
          let (val0, l0, r0) := splitLeaf k0 v0
          match _h0 : Nat.beq k 0 with
          | true => .node (some v) l0 r0
          | false =>
              let k' := Nat.sub k 1
              let q := Nat.shiftRight k' 1
              match Nat.beq (Nat.land k' 1) 0 with
              | true => .node val0 (setSlow l0 q v) r0
              | false => .node val0 l0 (setSlow r0 q v)
  | .node val l r =>
      match _h0 : Nat.beq k 0 with
      | true => .node (some v) l r
      | false =>
          let k' := Nat.sub k 1
          let q := Nat.shiftRight k' 1
          match Nat.beq (Nat.land k' 1) 0 with
          | true => .node val (setSlow l q v) r
          | false => .node val l (setSlow r q v)
termination_by k
decreasing_by
  · exact shiftRight_pred_lt (nat_beq_false_iff.mp _h0)
  · exact shiftRight_pred_lt (nat_beq_false_iff.mp _h0)
  · exact shiftRight_pred_lt (nat_beq_false_iff.mp _h0)
  · exact shiftRight_pred_lt (nat_beq_false_iff.mp _h0)

/-- Structural-fuel fast insertion (zero `WellFounded.fix` for all keys `< 2^fuel - 1`). -/
@[expose] def setFuel {α : Type} : Nat → NatOffsetMap α → Nat → α → NatOffsetMap α
  | 0, t, k, v => setSlow t k v
  | _ + 1, .empty, k, v => .leaf k v
  | fuel + 1, .leaf k0 v0, k, v =>
      match Nat.beq k k0 with
      | true => .leaf k0 v
      | false =>
          let (val0, l0, r0) := splitLeaf k0 v0
          match Nat.beq k 0 with
          | true => .node (some v) l0 r0
          | false =>
              let k' := Nat.sub k 1
              let q := Nat.shiftRight k' 1
              match Nat.beq (Nat.land k' 1) 0 with
              | true => .node val0 (setFuel fuel l0 q v) r0
              | false => .node val0 l0 (setFuel fuel r0 q v)
  | fuel + 1, .node val l r, k, v =>
      match Nat.beq k 0 with
      | true => .node (some v) l r
      | false =>
          let k' := Nat.sub k 1
          let q := Nat.shiftRight k' 1
          match Nat.beq (Nat.land k' 1) 0 with
          | true => .node val (setFuel fuel l q v) r
          | false => .node val l (setFuel fuel r q v)

/-- `O(log M)` insertion / update (total for all `k : Nat`, zero `WellFounded.fix` for `k < 2^64 - 1`). -/
@[expose] def set {α : Type} (t : NatOffsetMap α) (k : Nat) (v : α) : NatOffsetMap α :=
  setFuel 64 t k v

/-- `O(log M)` deletion (structurally recursive, collapses emptied subtrees via `mkNode`). -/
@[expose] def erase {α : Type} : NatOffsetMap α → Nat → NatOffsetMap α
  | .empty, _ => .empty
  | .leaf k0 v0, k =>
      match Nat.beq k k0 with
      | true => .empty
      | false => .leaf k0 v0
  | .node val l r, k =>
      match Nat.beq k 0 with
      | true => mkNode none l r
      | false =>
          let k' := Nat.sub k 1
          let q := Nat.shiftRight k' 1
          match Nat.beq (Nat.land k' 1) 0 with
          | true => mkNode val (erase l q) r
          | false => mkNode val l (erase r q)

/-- Tail-recursive batch insertion (later entries overwrite earlier ones, forcing each step). -/
@[expose] def setMany {α : Type} : NatOffsetMap α → List (Nat × α) → NatOffsetMap α
  | acc, [] => acc
  | acc, (k, v) :: rest =>
      match acc.set k v with
      | .empty => setMany .empty rest
      | .leaf k' v' => setMany (.leaf k' v') rest
      | .node val l r => setMany (.node val l r) rest

/-- Build a `NatOffsetMap` from an association list (first entry wins, matching `List.lookup`). -/
@[expose] def ofList {α : Type} (xs : List (Nat × α)) : NatOffsetMap α :=
  setMany .empty xs.reverse

/-- Affine-key traversal helper for `all` (`k_global = base + step * k_local`). -/
@[expose] def allAux {α : Type} (p : Nat → α → Bool) (base step : Nat) : NatOffsetMap α → Bool
  | .empty => true
  | .leaf k v => p (Nat.add base (Nat.mul step k)) v
  | .node val l r =>
      match optAll (p base) val with
      | false => false
      | true =>
          let step2 := Nat.add step step
          match allAux p (Nat.add base step) step2 l with
          | false => false
          | true => allAux p (Nat.add base step2) step2 r

/-- Returns `true` iff `p k v = true` for every binding `(k, v)` in the map. -/
@[expose] def all {α : Type} (p : Nat → α → Bool) (m : NatOffsetMap α) : Bool :=
  allAux p 0 1 m

/-- Returns `true` iff `m1` and `m2` share no keys (`O(min(|m1|, |m2|))` parallel traversal). -/
@[expose] def disjoint {α β : Type} : NatOffsetMap α → NatOffsetMap β → Bool
  | .empty, _ => true
  | _, .empty => true
  | .leaf k _, m2 =>
      match m2.get? k with
      | none => true
      | some _ => false
  | m1, .leaf k _ =>
      match m1.get? k with
      | none => true
      | some _ => false
  | .node v1 l1 r1, .node v2 l2 r2 =>
      match optDisjoint v1 v2 with
      | false => false
      | true =>
          match disjoint l1 l2 with
          | false => false
          | true => disjoint r1 r2

/-- Returns `true` iff every binding `(k, v1)` in `m1` has a binding `(k, v2)` in `m2` with
    `rel v1 v2 = true`. -/
@[expose] def submap {α β : Type} (rel : α → β → Bool) :
    NatOffsetMap α → NatOffsetMap β → Bool
  | .empty, _ => true
  | .leaf k v1, m2 =>
      match m2.get? k with
      | some v2 => rel v1 v2
      | none => false
  | .node v1 l1 r1, .empty =>
      isEmpty (.node v1 l1 r1)
  | .node v1 l1 r1, .leaf k2 v2 =>
      let (val2, l2, r2) := splitLeaf k2 v2
      match optSubmap rel v1 val2 with
      | false => false
      | true =>
          match submap rel l1 l2 with
          | false => false
          | true => submap rel r1 r2
  | .node v1 l1 r1, .node v2 l2 r2 =>
      match optSubmap rel v1 v2 with
      | false => false
      | true =>
          match submap rel l1 l2 with
          | false => false
          | true => submap rel r1 r2

/-- CPS weak-head forcer on `NatOffsetMap` for use with `StrictEval` combinators. -/
@[expose] def force {α γ : Type} (m : NatOffsetMap α) (k : NatOffsetMap α → γ) : γ :=
  match m with
  | .empty => k .empty
  | .leaf key v => k (.leaf key v)
  | .node val l r => k (.node val l r)

/-! ## 3. Soundness & Lookup Theorems -/

@[simp] theorem force_eq {α γ : Type} (m : NatOffsetMap α) (k : NatOffsetMap α → γ) :
    force m k = k m := by
  cases m <;> rfl

@[simp] theorem get?_empty {α : Type} (k : Nat) :
    (NatOffsetMap.empty : NatOffsetMap α).get? k = none := rfl

private theorem get?_leaf {α : Type} (k0 k : Nat) (v0 : α) :
    (NatOffsetMap.leaf k0 v0).get? k = if k = k0 then some v0 else none := by
  simp only [get?]
  cases h : Nat.beq k k0 with
  | true => simp [nat_beq_iff.mp h]
  | false => simp [nat_beq_false_iff.mp h]

private theorem get?_node_zero {α : Type} (val : Option α) (l r : NatOffsetMap α) :
    (NatOffsetMap.node val l r).get? 0 = val := rfl

private theorem get?_node_left {α : Type} (val : Option α) (l r : NatOffsetMap α) (q : Nat) :
    (NatOffsetMap.node val l r).get? (2 * q + 1) = l.get? q := by
  have ⟨h0, hb, hs⟩ := left_key_props q
  simp only [get?, h0, hb, hs]

private theorem get?_node_right {α : Type} (val : Option α) (l r : NatOffsetMap α) (q : Nat) :
    (NatOffsetMap.node val l r).get? (2 * q + 2) = r.get? q := by
  have ⟨h0, hb, hs⟩ := right_key_props q
  simp only [get?, h0, hb, hs]

private theorem nat_key_cases (k : Nat) :
    k = 0 ∨ (∃ q, k = 2 * q + 1) ∨ (∃ q, k = 2 * q + 2) := by
  cases k with
  | zero => exact Or.inl rfl
  | succ m =>
      by_cases h : m % 2 = 0
      · exact Or.inr (Or.inl ⟨m / 2, by omega⟩)
      · exact Or.inr (Or.inr ⟨m / 2, by omega⟩)

theorem get?_mkNode {α : Type} (val : Option α) (l r : NatOffsetMap α) (k : Nat) :
    (mkNode val l r).get? k = (NatOffsetMap.node val l r).get? k := by
  rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · cases val <;> cases l <;> cases r <;> rfl
  · cases val <;> cases l <;> cases r <;>
      simp only [mkNode, get?_node_left, get?_empty, get?_leaf] <;> simp
  · cases val <;> cases l <;> cases r <;>
      simp only [mkNode, get?_node_right, get?_empty, get?_leaf] <;> simp

private theorem get?_splitLeaf {α : Type} (k0 k : Nat) (v0 : α) :
    let (val0, l0, r0) := splitLeaf k0 v0
    (NatOffsetMap.node val0 l0 r0).get? k = (NatOffsetMap.leaf k0 v0).get? k := by
  rcases nat_key_cases k0 with rfl | ⟨q0, rfl⟩ | ⟨q0, rfl⟩
  · rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      simp [splitLeaf, get?_node_zero, get?_node_left, get?_node_right, get?_leaf]
  · have ⟨h0, hb, hs⟩ := left_key_props q0
    simp only [splitLeaf, h0, hb, hs]
    rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp [get?_node_zero, get?_leaf]
    · simp only [get?_node_left, get?_leaf]
      by_cases h : q = q0 <;> simp [h] <;> omega
    · simp only [get?_node_right, get?_empty, get?_leaf]
      split
      · omega
      · rfl
  · have ⟨h0, hb, hs⟩ := right_key_props q0
    simp only [splitLeaf, h0, hb, hs]
    rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp [get?_node_zero, get?_leaf]
    · simp only [get?_node_left, get?_empty, get?_leaf]
      split
      · omega
      · rfl
    · simp only [get?_node_right, get?_leaf]
      by_cases h : q = q0 <;> simp [h] <;> omega

theorem isEmpty_iff {α : Type} (m : NatOffsetMap α) :
    m.isEmpty = true ↔ ∀ k, m.get? k = none := by
  induction m with
  | empty => simp [isEmpty]
  | leaf k0 v0 =>
      simp only [isEmpty, Bool.false_eq_true, false_iff]
      intro h
      have hk := h k0
      simp [get?_leaf] at hk
  | node val l r ihl ihr =>
      cases val with
      | some v =>
          simp only [isEmpty, Bool.false_eq_true, false_iff]
          intro h; have h0 := h 0; cases h0
      | none =>
          simp only [isEmpty]
          constructor
          · intro h k
            cases hl : l.isEmpty with
            | false => rw [hl] at h; cases h
            | true =>
                rw [hl] at h
                rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
                · rfl
                · rw [get?_node_left]; exact ihl.mp hl q
                · rw [get?_node_right]; exact ihr.mp h q
          · intro h
            have hL : l.isEmpty = true := ihl.mpr fun q => by
              simpa [get?_node_left] using h (2 * q + 1)
            have hR : r.isEmpty = true := ihr.mpr fun q => by
              simpa [get?_node_right] using h (2 * q + 2)
            rw [hL, hR]

private theorem get?_node_modify {α : Type} (val : Option α) (l r l' r' : NatOffsetMap α)
    (k k' : Nat) (newVal : Option α)
    (hl : ∀ q, l'.get? q = if q = Nat.shiftRight (Nat.sub k 1) 1 then newVal else l.get? q)
    (hr : ∀ q, r'.get? q = if q = Nat.shiftRight (Nat.sub k 1) 1 then newVal else r.get? q) :
    (match Nat.beq k 0 with
     | true => NatOffsetMap.node newVal l r
     | false =>
         match Nat.beq (Nat.land (Nat.sub k 1) 1) 0 with
         | true => NatOffsetMap.node val l' r
         | false => NatOffsetMap.node val l r').get? k' =
      if k' = k then newVal else (NatOffsetMap.node val l r).get? k' := by
  rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rcases nat_key_cases k' with rfl | ⟨q', rfl⟩ | ⟨q', rfl⟩ <;>
      simp [get?_node_zero, get?_node_left, get?_node_right]
  · have ⟨h0, hb, hs⟩ := left_key_props q
    simp only [h0, hb]
    rcases nat_key_cases k' with rfl | ⟨q', rfl⟩ | ⟨q', rfl⟩
    · simp [get?_node_zero]
    · simp only [get?_node_left, hl, hs]
      by_cases h : q' = q <;> simp [h] <;> omega
    · simp only [get?_node_right]
      have hne : 2 * q' + 2 ≠ 2 * q + 1 := by omega
      simp [hne]
  · have ⟨h0, hb, hs⟩ := right_key_props q
    simp only [h0, hb]
    rcases nat_key_cases k' with rfl | ⟨q', rfl⟩ | ⟨q', rfl⟩
    · simp [get?_node_zero]
    · simp only [get?_node_left]
      split
      · omega
      · rfl
    · simp only [get?_node_right, hr, hs]
      by_cases h : q' = q <;> simp [h] <;> omega

private theorem get?_setSlow {α : Type} (t : NatOffsetMap α) (k k' : Nat) (v : α) :
    (setSlow t k v).get? k' = if k' = k then some v else t.get? k' := by
  induction k using Nat.strongRecOn generalizing t k' with
  | _ k ih =>
      rw [setSlow.eq_def]
      cases t with
      | empty => simp [get?_leaf]
      | leaf k0 v0 =>
          dsimp only
          cases heq : Nat.beq k k0 with
          | true =>
              have hk0 := nat_beq_iff.mp heq
              subst hk0
              by_cases h : k' = k <;> simp [get?_leaf, h]
          | false =>
              have hSplit := get?_splitLeaf k0 k' v0
              rcases hsp : splitLeaf k0 v0 with ⟨val0, l0, r0⟩
              rw [hsp] at hSplit
              dsimp only at hSplit ⊢
              cases hk : Nat.beq k 0 with
              | true =>
                  have hkZ := nat_beq_iff.mp hk
                  subst hkZ
                  rw [← hSplit]
                  rcases nat_key_cases k' with rfl | ⟨q', rfl⟩ | ⟨q', rfl⟩
                  · rfl
                  · simp [get?_node_left]
                  · simp [get?_node_right]
              | false =>
                  have hqLt := shiftRight_pred_lt (nat_beq_false_iff.mp hk)
                  have hMod := get?_node_modify val0 l0 r0
                    (setSlow l0 (Nat.shiftRight (Nat.sub k 1) 1) v)
                    (setSlow r0 (Nat.shiftRight (Nat.sub k 1) 1) v) k k' (some v)
                    (fun q => ih _ hqLt l0 q) (fun q => ih _ hqLt r0 q)
                  simp only [hk] at hMod ⊢
                  rw [hMod, hSplit]
      | node val l r =>
          dsimp only
          cases hk : Nat.beq k 0 with
          | true =>
              have hkZ := nat_beq_iff.mp hk
              subst hkZ
              rcases nat_key_cases k' with rfl | ⟨q', rfl⟩ | ⟨q', rfl⟩
              · rfl
              · simp [get?_node_left]
              · simp [get?_node_right]
          | false =>
              have hqLt := shiftRight_pred_lt (nat_beq_false_iff.mp hk)
              have hMod := get?_node_modify val l r
                (setSlow l (Nat.shiftRight (Nat.sub k 1) 1) v)
                (setSlow r (Nat.shiftRight (Nat.sub k 1) 1) v) k k' (some v)
                (fun q => ih _ hqLt l q) (fun q => ih _ hqLt r q)
              simp only [hk] at hMod ⊢
              exact hMod

private theorem setFuel_eq_setSlow {α : Type} (fuel : Nat) (t : NatOffsetMap α) (k : Nat) (v : α) :
    setFuel fuel t k v = setSlow t k v := by
  induction fuel generalizing t k with
  | zero => rfl
  | succ fuel ih =>
      rw [setSlow.eq_def]
      cases t with
      | empty => rfl
      | leaf k0 v0 =>
          simp only [setFuel]
          cases Nat.beq k k0 <;> dsimp only
          · cases Nat.beq k 0 <;> dsimp only
            · cases Nat.beq (Nat.land (Nat.sub k 1) 1) 0 <;> dsimp only <;> rw [ih]
      | node val l r =>
          simp only [setFuel]
          cases Nat.beq k 0 <;> dsimp only
          · cases Nat.beq (Nat.land (Nat.sub k 1) 1) 0 <;> dsimp only <;> rw [ih]

theorem get?_set {α : Type} (m : NatOffsetMap α) (k k' : Nat) (v : α) :
    (m.set k v).get? k' = if k' = k then some v else m.get? k' := by
  rw [set, setFuel_eq_setSlow, get?_setSlow]

@[simp] theorem get?_set_self {α : Type} (m : NatOffsetMap α) (k : Nat) (v : α) :
    (m.set k v).get? k = some v := by
  simp [get?_set]

theorem get?_set_ne {α : Type} (m : NatOffsetMap α) {k k' : Nat} (h : k' ≠ k) (v : α) :
    (m.set k v).get? k' = m.get? k' := by
  simp [get?_set, h]

theorem get?_erase {α : Type} (m : NatOffsetMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' := by
  induction m generalizing k k' with
  | empty => simp [erase]
  | leaf k0 v0 =>
      simp only [erase]
      cases heq : Nat.beq k k0 with
      | true =>
          have hk0 := nat_beq_iff.mp heq
          subst hk0; simp [get?_leaf]
      | false =>
          have hne := nat_beq_false_iff.mp heq
          by_cases h : k' = k
          · subst h; simp [get?_leaf, hne]
          · simp [h]
  | node val l r ihl ihr =>
      simp only [erase]
      have hMod := get?_node_modify val l r
        (l.erase (Nat.shiftRight (Nat.sub k 1) 1))
        (r.erase (Nat.shiftRight (Nat.sub k 1) 1)) k k' none
        (fun q => ihl _ q) (fun q => ihr _ q)
      cases hk : Nat.beq k 0 with
      | true =>
          rw [hk] at hMod
          rw [get?_mkNode, hMod]
      | false =>
          rw [hk] at hMod
          cases hb : Nat.beq (Nat.land (Nat.sub k 1) 1) 0 with
          | true => rw [hb] at hMod; rw [get?_mkNode, hMod]
          | false => rw [hb] at hMod; rw [get?_mkNode, hMod]

@[simp] theorem get?_erase_self {α : Type} (m : NatOffsetMap α) (k : Nat) :
    (m.erase k).get? k = none := by
  simp [get?_erase]

theorem get?_erase_ne {α : Type} (m : NatOffsetMap α) {k k' : Nat} (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' := by
  simp [get?_erase, h]

private theorem setMany_step {α : Type} (acc : NatOffsetMap α) (k : Nat) (v : α)
    (rest : List (Nat × α)) :
    setMany acc ((k, v) :: rest) = setMany (acc.set k v) rest := by
  simp only [setMany]
  cases acc.set k v <;> rfl

theorem get?_setMany {α : Type} (m : NatOffsetMap α) (xs : List (Nat × α)) (k : Nat) :
    (setMany m xs).get? k = (xs.reverse.lookup k).or (m.get? k) := by
  induction xs generalizing m with
  | nil => simp [setMany]
  | cons p rest ih =>
      rcases p with ⟨k0, v0⟩
      rw [setMany_step, ih, get?_set, List.reverse_cons]
      have hApp : (rest.reverse ++ [(k0, v0)]).lookup k =
          (rest.reverse.lookup k).or ([(k0, v0)].lookup k) := by
        induction rest.reverse with
        | nil => simp [List.lookup]
        | cons q qs ihq =>
            rcases q with ⟨kq, vq⟩
            simp only [List.cons_append, List.lookup]
            cases (k == kq) with
            | true => rfl
            | false => exact ihq
      rw [hApp]
      cases rest.reverse.lookup k with
      | some w => simp
      | none =>
          simp only [Option.none_or, List.lookup]
          by_cases h : k = k0
          · subst h; simp
          · have hbeq : (k == k0) = false := nat_beq_false_iff.mpr h
            simp [h, hbeq]

theorem get?_ofList {α : Type} (xs : List (Nat × α)) (k : Nat) :
    (ofList xs).get? k = xs.lookup k := by
  rw [ofList, get?_setMany, List.reverse_reverse, get?_empty, Option.or_none]

private theorem optAll_iff {α : Type} (p : α → Bool) (val : Option α) :
    optAll p val = true ↔ ∀ v, val = some v → p v = true := by
  cases val <;> simp [optAll]

private theorem affine_left (base step q : Nat) :
    base + step + (step + step) * q = base + step * (2 * q + 1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm step 2,
      Nat.two_mul, Nat.add_mul]
  omega

private theorem affine_right (base step q : Nat) :
    base + (step + step) + (step + step) * q = base + step * (2 * q + 2) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_two, Nat.two_mul, Nat.mul_add]
  omega

private theorem allAux_iff {α : Type} (p : Nat → α → Bool) (base step : Nat)
    (m : NatOffsetMap α) :
    allAux p base step m = true ↔
      ∀ k v, m.get? k = some v → p (base + step * k) v = true := by
  induction m generalizing base step with
  | empty => simp [allAux]
  | leaf k0 v0 =>
      simp only [allAux, nat_add_eq, nat_mul_eq, get?_leaf]
      constructor
      · intro hp k v hget
        split at hget
        · rename_i heq; subst heq; cases hget; exact hp
        · cases hget
      · intro h; exact h k0 v0 (by simp)
  | node val l r ihl ihr =>
      simp only [allAux, nat_add_eq]
      constructor
      · intro h k v hget
        cases hv : optAll (p base) val with
        | false => rw [hv] at h; cases h
        | true =>
            rw [hv] at h
            cases hl : allAux p (base + step) (step + step) l with
            | false => rw [hl] at h; cases h
            | true =>
                rw [hl] at h
                rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
                · simpa using (optAll_iff (p base) val).mp hv v hget
                · rw [get?_node_left] at hget
                  have hRes := (ihl (base + step) (step + step)).mp hl q v hget
                  rwa [affine_left] at hRes
                · rw [get?_node_right] at hget
                  have hRes := (ihr (base + (step + step)) (step + step)).mp h q v hget
                  rwa [affine_right] at hRes
      · intro h
        have hOkVal : optAll (p base) val = true :=
          (optAll_iff (p base) val).mpr fun v0 hv0 => by simpa using h 0 v0 hv0
        have hL : allAux p (base + step) (step + step) l = true :=
          (ihl (base + step) (step + step)).mpr fun q v hget => by
            have hq := h (2 * q + 1) v (by rw [get?_node_left]; exact hget)
            rwa [affine_left]
        have hR : allAux p (base + (step + step)) (step + step) r = true :=
          (ihr (base + (step + step)) (step + step)).mpr fun q v hget => by
            have hq := h (2 * q + 2) v (by rw [get?_node_right]; exact hget)
            rwa [affine_right]
        rw [hOkVal, hL, hR]

theorem all_iff {α : Type} (p : Nat → α → Bool) (m : NatOffsetMap α) :
    m.all p = true ↔ ∀ k v, m.get? k = some v → p k v = true := by
  have h := allAux_iff p 0 1 m
  simpa [all] using h

private theorem optDisjoint_iff {α β : Type} (v1 : Option α) (v2 : Option β) :
    optDisjoint v1 v2 = true ↔ v1 = none ∨ v2 = none := by
  cases v1 <;> cases v2 <;> simp [optDisjoint]

private theorem optSubmap_iff {α β : Type} (rel : α → β → Bool) (v1 : Option α) (v2 : Option β) :
    optSubmap rel v1 v2 = true ↔ ∀ x, v1 = some x → ∃ y, v2 = some y ∧ rel x y = true := by
  cases v1 <;> cases v2 <;> simp [optSubmap]

theorem disjoint_iff {α β : Type} (m1 : NatOffsetMap α) (m2 : NatOffsetMap β) :
    disjoint m1 m2 = true ↔ ∀ k, m1.get? k = none ∨ m2.get? k = none := by
  induction m1 generalizing m2 with
  | empty => simp [disjoint]
  | leaf k1 v1 =>
      cases m2 with
      | empty => simp [disjoint]
      | leaf k2 v2 =>
          simp only [disjoint, get?_leaf]
          by_cases h12 : k1 = k2
          · subst h12
            simp only [↓reduceIte, Bool.false_eq_true, false_iff]
            intro h
            cases h k1 <;> simp_all
          · simp only [h12, ↓reduceIte, true_iff]
            intro k
            by_cases hk : k = k1
            · subst hk; right; simp [h12]
            · left; simp [hk]
      | node v2 l2 r2 =>
          simp only [disjoint]
          constructor
          · intro h k
            cases hget : (NatOffsetMap.node v2 l2 r2).get? k1 with
            | some _ => rw [hget] at h; cases h
            | none =>
                by_cases hk : k = k1
                · subst hk; right; exact hget
                · left; simp [get?_leaf, hk]
          · intro h
            cases h k1 with
            | inl h1 => simp [get?_leaf] at h1
            | inr h2 => rw [h2]
  | node v1 l1 r1 ihl ihr =>
      cases m2 with
      | empty => simp [disjoint]
      | leaf k2 v2 =>
          simp only [disjoint]
          constructor
          · intro h k
            cases hget : (NatOffsetMap.node v1 l1 r1).get? k2 with
            | some _ => rw [hget] at h; cases h
            | none =>
                by_cases hk : k = k2
                · subst hk; left; exact hget
                · right; simp [get?_leaf, hk]
          · intro h
            cases h k2 with
            | inl h1 => rw [h1]
            | inr h2 => simp [get?_leaf] at h2
      | node v2 l2 r2 =>
          simp only [disjoint]
          constructor
          · intro h k
            cases hr : optDisjoint v1 v2 with
            | false => rw [hr] at h; cases h
            | true =>
                rw [hr] at h
                cases hl : disjoint l1 l2 with
                | false => rw [hl] at h; cases h
                | true =>
                    rw [hl] at h
                    rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
                    · exact (optDisjoint_iff v1 v2).mp hr
                    · simpa [get?_node_left] using (ihl l2).mp hl q
                    · simpa [get?_node_right] using (ihr r2).mp h q
          · intro h
            have hRoot : optDisjoint v1 v2 = true := (optDisjoint_iff v1 v2).mpr (h 0)
            have hL : disjoint l1 l2 = true := (ihl l2).mpr fun q => by
              simpa [get?_node_left] using h (2 * q + 1)
            have hR : disjoint r1 r2 = true := (ihr r2).mpr fun q => by
              simpa [get?_node_right] using h (2 * q + 2)
            rw [hRoot, hL, hR]

private theorem submap_node_iff {α β : Type} (rel : α → β → Bool)
    (v1 : Option α) (l1 r1 : NatOffsetMap α) (v2 : Option β) (l2 r2 : NatOffsetMap β)
    (ihl : submap rel l1 l2 = true ↔
      ∀ k x, l1.get? k = some x → ∃ y, l2.get? k = some y ∧ rel x y = true)
    (ihr : submap rel r1 r2 = true ↔
      ∀ k x, r1.get? k = some x → ∃ y, r2.get? k = some y ∧ rel x y = true) :
    (match optSubmap rel v1 v2 with
     | false => false
     | true =>
         match submap rel l1 l2 with
         | false => false
         | true => submap rel r1 r2) = true ↔
      ∀ k x, (NatOffsetMap.node v1 l1 r1).get? k = some x →
        ∃ y, (NatOffsetMap.node v2 l2 r2).get? k = some y ∧ rel x y = true := by
  constructor
  · intro h k x hget
    cases hr : optSubmap rel v1 v2 with
    | false => rw [hr] at h; cases h
    | true =>
        rw [hr] at h
        cases hl : submap rel l1 l2 with
        | false => rw [hl] at h; cases h
        | true =>
            rw [hl] at h
            rcases nat_key_cases k with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
            · exact (optSubmap_iff rel v1 v2).mp hr x hget
            · simpa [get?_node_left] using ihl.mp hl q x (by simpa [get?_node_left] using hget)
            · simpa [get?_node_right] using ihr.mp h q x (by simpa [get?_node_right] using hget)
  · intro h
    have hRoot : optSubmap rel v1 v2 = true := (optSubmap_iff rel v1 v2).mpr fun x hx =>
      h 0 x hx
    have hL : submap rel l1 l2 = true := ihl.mpr fun q x hget => by
      simpa [get?_node_left] using h (2 * q + 1) x (by simpa [get?_node_left] using hget)
    have hR : submap rel r1 r2 = true := ihr.mpr fun q x hget => by
      simpa [get?_node_right] using h (2 * q + 2) x (by simpa [get?_node_right] using hget)
    rw [hRoot, hL, hR]

theorem submap_iff {α β : Type} (rel : α → β → Bool)
    (m1 : NatOffsetMap α) (m2 : NatOffsetMap β) :
    submap rel m1 m2 = true ↔
      ∀ k v1, m1.get? k = some v1 → ∃ v2, m2.get? k = some v2 ∧ rel v1 v2 = true := by
  induction m1 generalizing m2 with
  | empty => simp [submap]
  | leaf k1 v1 =>
      simp only [submap]
      constructor
      · intro h k x hget
        rw [get?_leaf] at hget
        split at hget
        · rename_i heq; subst heq; cases hget
          cases hm2 : m2.get? k with
          | none => rw [hm2] at h; cases h
          | some v2 => rw [hm2] at h; exact ⟨v2, rfl, h⟩
        · cases hget
      · intro h
        rcases h k1 v1 (by simp [get?_leaf]) with ⟨v2, hm2, hrel⟩
        rw [hm2]; exact hrel
  | node v1 l1 r1 ihl ihr =>
      cases m2 with
      | empty =>
          simp only [submap, get?_empty]
          rw [isEmpty_iff]
          constructor
          · intro h k x hget; rw [h k] at hget; cases hget
          · intro h k
            cases hget : (NatOffsetMap.node v1 l1 r1).get? k with
            | none => rfl
            | some x => rcases h k x hget with ⟨_, hnone, _⟩; cases hnone
      | leaf k2 v2 =>
          simp only [submap]
          rcases hsp : splitLeaf k2 v2 with ⟨val2, l2, r2⟩
          have hNode := submap_node_iff rel v1 l1 r1 val2 l2 r2 (ihl l2) (ihr r2)
          dsimp only
          rw [hNode]
          constructor
          · intro h k x hget
            have hSplit := get?_splitLeaf k2 k v2
            rw [hsp] at hSplit; dsimp only at hSplit
            rw [← hSplit]; exact h k x hget
          · intro h k x hget
            have hSplit := get?_splitLeaf k2 k v2
            rw [hsp] at hSplit; dsimp only at hSplit
            rw [hSplit]; exact h k x hget
      | node v2 l2 r2 =>
          simp only [submap]
          exact submap_node_iff rel v1 l1 r1 v2 l2 r2 (ihl l2) (ihr r2)

end NatOffsetMap

end

end ProofLib.V4
