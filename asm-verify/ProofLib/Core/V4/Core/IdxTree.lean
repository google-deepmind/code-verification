/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Balanced Index Tree (`ProofLib.Core.V4.Core.IdxTree`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, `0 TCB`,
  zero target-ISA imports).
- **Design**:
  Balanced binary index tree (`IdxTree α`) providing `O(log N)` positional lookup over a static
  list using only kernel-primitive `Nat.beq`, `Nat.blt`, `Nat.sub`, `Nat.div`, and `Nat.add`
  (zero `Decidable`, zero `BEq`, zero `HashMap`).
- **Key API**:
  - `IdxTree.ofList`: builds a balanced `IdxTree` from a `List α` in `O(N)`.
  - `IdxTree.get?`: `O(log N)` index lookup with `IdxTree.get?_ofList : (ofList xs).get? i = xs[i]?`.
  - `IdxTree.size`: `O(log N)` right-spine length query with `IdxTree.size_ofList`.
  - `IdxTree.toList`: in-order flattening with `IdxTree.toList_ofList`.
-/

set_option autoImplicit false

namespace ProofLib.V4

public section

/-- Balanced binary index tree supporting `O(log N)` positional lookups inside kernel reduction. -/
inductive IdxTree (α : Type) where
  | empty
  | leaf (x : α)
  | node (leftSz : Nat) (l r : IdxTree α)
  deriving Repr, Inhabited

namespace IdxTree

private theorem nat_lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_le_of_blt_eq_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  have hnot : ¬ a < b := fun hlt => by
    have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
    rw [ht] at h
    cases h
  omega

private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

/-- `O(log N)` positional lookup using only kernel-primitive `Nat.beq`, `Nat.blt`, and `Nat.sub`. -/
@[expose] def get? {α : Type} : IdxTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, i => match Nat.beq i 0 with | true => some x | false => none
  | .node lsz l r, i =>
      match Nat.blt i lsz with
      | true => l.get? i
      | false => r.get? (Nat.sub i lsz)

/-- `O(log N)` size query along the right spine (exact for trees constructed via `ofList`). -/
@[expose] def size {α : Type} : IdxTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node lsz _ r => Nat.add lsz r.size

/-- Build a balanced `IdxTree` from the first `n` elements of `xs`, returning `(tree, rest)`. -/
@[expose] def buildAux {α : Type} (n : Nat) (xs : List α) : IdxTree α × List α :=
  match n with
  | 0 => (.empty, xs)
  | 1 =>
      match xs with
      | x :: rest => (.leaf x, rest)
      | [] => (.empty, [])
  | k + 2 =>
      let half := Nat.div (k + 2) 2
      let (l, xs1) := buildAux half xs
      let (r, xs2) := buildAux (Nat.sub (k + 2) half) xs1
      (.node half l r, xs2)
termination_by n
decreasing_by
  · change (k + 2) / 2 < k + 2; omega
  · change (k + 2) - (k + 2) / 2 < k + 2; omega

/-- Build a balanced `IdxTree` from `xs`. -/
@[expose] def ofList {α : Type} (xs : List α) : IdxTree α :=
  (buildAux xs.length xs).1

/-- Flatten an `IdxTree` to a list in left-to-right order (accumulator-based). -/
@[expose] def toListAux {α : Type} : IdxTree α → List α → List α
  | .empty, acc => acc
  | .leaf x, acc => x :: acc
  | .node _ l r, acc => toListAux l (toListAux r acc)

/-- Flatten an `IdxTree` to a list in left-to-right order. -/
@[expose] def toList {α : Type} (t : IdxTree α) : List α :=
  toListAux t []

@[simp] theorem get?_empty {α : Type} (i : Nat) :
    (IdxTree.empty : IdxTree α).get? i = none := rfl

@[simp] theorem size_empty {α : Type} :
    (IdxTree.empty : IdxTree α).size = 0 := rfl

@[simp] theorem size_leaf {α : Type} (x : α) :
    (IdxTree.leaf x).size = 1 := rfl

private theorem buildAux_spec {α : Type} (n : Nat) (xs : List α) (hlen : n ≤ xs.length) :
    (buildAux n xs).2 = xs.drop n ∧
    (buildAux n xs).1.size = n ∧
    (∀ acc, toListAux (buildAux n xs).1 acc = xs.take n ++ acc) ∧
    (∀ i, (buildAux n xs).1.get? i = (xs.take n)[i]?) := by
  induction n using Nat.strongRecOn generalizing xs with
  | _ n ih =>
      cases n with
      | zero =>
          unfold buildAux
          refine ⟨by simp, rfl, fun acc => by simp [toListAux], fun i => by simp [get?]⟩
      | succ n1 =>
          cases n1 with
          | zero =>
              cases xs with
              | nil => simp at hlen
              | cons x rest =>
                  unfold buildAux
                  refine ⟨by simp, rfl, fun acc => by simp [toListAux], fun i => ?_⟩
                  cases i with
                  | zero => rfl
                  | succ k => rfl
          | succ k =>
              unfold buildAux
              dsimp only
              generalize hHalfDef : Nat.div (k + 2) 2 = half
              have hHalfEq : half = (k + 2) / 2 := hHalfDef.symm
              have hHalfLt : half < k + 2 := by rw [hHalfEq]; omega
              have hRestLt : Nat.sub (k + 2) half < k + 2 := by rw [nat_sub_eq, hHalfEq]; omega
              have hHalfLe : half ≤ xs.length := by omega
              have hL := ih half hHalfLt xs hHalfLe
              have hXs1Len : (buildAux half xs).2.length = xs.length - half := by
                rw [hL.1, List.length_drop]
              have hRestLe : Nat.sub (k + 2) half ≤ (buildAux half xs).2.length := by
                rw [nat_sub_eq]; omega
              have hR := ih (Nat.sub (k + 2) half) hRestLt (buildAux half xs).2 hRestLe
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hR.1, hL.1, List.drop_drop, nat_sub_eq]
                congr 1; omega
              · simp only [size, nat_add_eq]
                rw [hR.2.1, nat_sub_eq]
                omega
              · intro acc
                simp only [toListAux]
                rw [hR.2.2.1 acc, hL.2.2.1, hL.1, ← List.append_assoc, nat_sub_eq]
                have hTake : xs.take half ++ (xs.drop half).take (k + 2 - half) = xs.take (k + 2) := by
                  have hSplit := List.take_add (l := xs) (i := half) (j := k + 2 - half)
                  have hSum : half + (k + 2 - half) = k + 2 := by omega
                  rw [hSum] at hSplit
                  exact hSplit.symm
                rw [hTake]
              · intro i
                simp only [get?]
                cases hlt : Nat.blt i half with
                | true =>
                    have hi : i < half := nat_lt_of_blt_eq_true hlt
                    rw [hL.2.2.2 i, List.getElem?_take_of_lt hi,
                        List.getElem?_take_of_lt (by omega : i < k + 2)]
                | false =>
                    have hge : half ≤ i := nat_le_of_blt_eq_false hlt
                    rw [hR.2.2.2 (Nat.sub i half), hL.1]
                    simp only [nat_sub_eq]
                    by_cases hi2 : i < k + 2
                    · have hsub : i - half < (k + 2) - half := by omega
                      rw [List.getElem?_take_of_lt hsub, List.getElem?_drop,
                          List.getElem?_take_of_lt hi2]
                      congr 1; omega
                    · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
                          List.getElem?_eq_none (by simp [List.length_take]; omega)]

theorem get?_ofList {α : Type} (xs : List α) (i : Nat) :
    (ofList xs).get? i = xs[i]? := by
  have h := (buildAux_spec xs.length xs (Nat.le_refl _)).2.2.2 i
  simpa [ofList] using h

@[simp] theorem size_ofList {α : Type} (xs : List α) :
    (ofList xs).size = xs.length :=
  (buildAux_spec xs.length xs (Nat.le_refl _)).2.1

theorem get?_ofList_none_of_le {α : Type} (xs : List α) {i : Nat} (h : xs.length ≤ i) :
    (ofList xs).get? i = none := by
  rw [get?_ofList, List.getElem?_eq_none h]

@[simp] theorem toList_ofList {α : Type} (xs : List α) :
    (ofList xs).toList = xs := by
  have h := (buildAux_spec xs.length xs (Nat.le_refl _)).2.2.1 []
  simpa [ofList, toList] using h

end IdxTree

end

end ProofLib.V4
