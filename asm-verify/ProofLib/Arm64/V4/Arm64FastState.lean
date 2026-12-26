/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64AtomTypes

/-!
# Kernel-Fast Shift-Free State, Bitmask, & Index Structures (`ProofLib.Arm64.V4.Arm64FastState`)

- **Layer / Role**: AArch64 ProofLib V4 Cert 1 performance layer (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Design**:
  1. **`FastLocMap`**: shift-free `LocMap Arm64Loc` storing `(depth : Nat)` plus sparse 4-level
     binary trees (`Tree32`) for `x0..x30`/`sp` and `v0..v31` and 4 direct `Option Nat` flag slots.
     - `shift k` is O(1) (`depth := Nat.add depth k`, zero traversal).
     - `lookup` / `set` / `kill` use only native C++ `Nat.land` / `Nat.beq` / `Nat.ble` / `Nat.sub`
       (zero `Decidable`, zero `dite`, zero `List.rec`, zero `arm64LocDecEq`).
  2. **`savedInRegMask`**: 68-bit `Nat` bitmask representing `PreservedMap.hasInReg` in 3 native
     `Nat` ops (`Nat.shiftLeft`, `Nat.land`, `Nat.beq`).
  3. **`IdxTree α`**: balanced binary index tree over `hints.blocks` for `O(log B)` block lookup.
  4. **`RelocIndex`**: balanced BST over strictly sorted `atom.relocs` for `O(log R)` lookup.
  5. **`stripPrefixOps?`**: single-pass prefix matcher replacing `ops.take pref.length` +
     `ops.drop pref.length`.
  6. **`v4DropFast`**: tail-recursive 4-byte strided `List.drop` for fast initial shard byte seeking.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open AtomSep.ObjLink

public section

/-! ## 1. Single-Pass `stripPrefixOps?` & Tail-Recursive `v4DropFast` -/

/-- Single-pass prefix matcher on `List Op`: returns `some tail` iff `ops = pref ++ tail`,
    avoiding `List.length`, `List.take`, and `List.drop`. -/
@[expose] def stripPrefixOps? : List Op → List Op → Option (List Op)
  | ops, [] => some ops
  | op :: ops, p :: pref =>
      match arm64OpEq op p with
      | true => stripPrefixOps? ops pref
      | false => none
  | [], _ :: _ => none

theorem stripPrefixOps?_some_iff : ∀ (ops pref tail : List Op),
    stripPrefixOps? ops pref = some tail ↔ ops = pref ++ tail
  | ops, [], tail => by
      simp [stripPrefixOps?]
  | [], _ :: _, tail => by
      simp [stripPrefixOps?]
  | op :: ops, p :: pref, tail => by
      simp only [stripPrefixOps?]
      cases hEq : arm64OpEq op p with
      | false =>
          have hNe : op ≠ p := fun h => by
            subst h
            have hT : arm64OpEq op op = true := (arm64OpEq_iff op op).mpr rfl
            rw [hT] at hEq; cases hEq
          simp [hNe]
      | true =>
          have hEq' : op = p := arm64OpEq_iff op p |>.mp hEq
          subst hEq'
          simp [stripPrefixOps?_some_iff ops pref tail]

theorem stripPrefixOps?_eq_take_drop : ∀ (ops pref : List Op),
    stripPrefixOps? ops pref =
      if arm64OpsEq (ops.take pref.length) pref then some (ops.drop pref.length) else none
  | ops, [] => by
      simp [stripPrefixOps?, arm64OpsEq]
  | [], p :: pref => by
      simp [stripPrefixOps?, arm64OpsEq]
  | op :: ops, p :: pref => by
      simp only [stripPrefixOps?, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        arm64OpsEq]
      cases hEq : arm64OpEq op p with
      | false => simp
      | true => simp [stripPrefixOps?_eq_take_drop ops pref]

theorem stripPrefixOps?_eq_len_take_drop (ops pref : List Op) :
    stripPrefixOps? ops pref =
      if ops.length < pref.length then none
      else if arm64OpsEq (ops.take pref.length) pref then some (ops.drop pref.length)
      else none := by
  rw [stripPrefixOps?_eq_take_drop]
  by_cases hLt : ops.length < pref.length
  · simp only [hLt, ↓reduceIte]
    have hFalse : arm64OpsEq (ops.take pref.length) pref = false := by
      cases h : arm64OpsEq (ops.take pref.length) pref with
      | false => rfl
      | true =>
          have hEq := (arm64OpsEq_iff _ _).mp h
          have hLen := congrArg List.length hEq
          simp [List.length_take] at hLen
          omega
    simp [hFalse]
  · simp [hLt]

private theorem nat_lt_of_ble_eq_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h

private theorem nat_lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

private theorem nat_le_of_blt_eq_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  have hlt := nat_lt_of_ble_eq_false h
  omega

private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

/-- Drop 4 elements in one pattern match. -/
@[expose] def drop4 {α : Type} : List α → List α
  | _ :: _ :: _ :: _ :: rest => rest
  | _ => []

theorem drop4_eq_drop {α : Type} : ∀ (xs : List α), drop4 xs = xs.drop 4
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

/-- Strict tail-recursive 4-element list dropper (`O(1)` kernel recursion depth, zero
    `WellFounded.fix`, zero `Decidable`/`dite`). -/
@[expose] def drop4Tail {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | k + 1, _ :: _ :: _ :: _ :: rest => drop4Tail k rest
  | _ + 1, _ => []

theorem drop4Tail_eq_drop {α : Type} : ∀ (k : Nat) (xs : List α),
    drop4Tail k xs = xs.drop (k * 4)
  | 0, xs => by simp [drop4Tail]
  | k + 1, [] => by simp [drop4Tail]
  | k + 1, [_] => by simp [drop4Tail]; omega
  | k + 1, [_, _] => by simp [drop4Tail]; omega
  | k + 1, [_, _, _] => by simp [drop4Tail]; omega
  | k + 1, _ :: _ :: _ :: _ :: rest => by
      simp only [drop4Tail, drop4Tail_eq_drop k rest]
      have h : (k + 1) * 4 = 4 + k * 4 := by omega
      rw [h, ← List.drop_drop]
      rfl

/-- Structurally recursive `List.drop` via strict 4-byte tail recursion (`drop4Tail`),
    reducing cleanly under default `maxRecDepth` for arbitrary large byte offsets. -/
@[expose] def v4DropFast {α : Type} (n : Nat) (xs : List α) : List α :=
  (drop4Tail (Nat.div n 4) xs).drop (Nat.mod n 4)

theorem v4DropFast_eq_drop {α : Type} (n : Nat) (xs : List α) :
    v4DropFast n xs = xs.drop n := by
  unfold v4DropFast
  simp only [drop4Tail_eq_drop, List.drop_drop]
  congr 1
  change n / 4 * 4 + n % 4 = n
  omega

/-! ## 2. Sparse 4-Level Binary Tree (`Tree32`) & Shift-Free `FastLocMap` -/

/-- Leaf pair holding slots `2k` and `2k + 1`. -/
inductive Pair2 where
  | empty
  | mk (v0 v1 : Option Nat)
  deriving Repr, Inhabited

/-- 4-slot node (`4k .. 4k + 3`). -/
inductive Node4 where
  | empty
  | mk (l r : Pair2)
  deriving Repr, Inhabited

/-- 8-slot node (`8k .. 8k + 7`). -/
inductive Node8 where
  | empty
  | mk (l r : Node4)
  deriving Repr, Inhabited

/-- 16-slot node (`16k .. 16k + 15`). -/
inductive Node16 where
  | empty
  | mk (l r : Node8)
  deriving Repr, Inhabited

/-- 32-slot sparse binary tree (`0..31`) dispatched via native C++ `Nat.land` + `Nat.beq`. -/
inductive Tree32 where
  | empty
  | mk (l r : Node16)
  deriving Repr, Inhabited

namespace Tree32

@[expose] def get2 (p : Pair2) (n : Nat) : Option Nat :=
  match p with
  | .empty => none
  | .mk v0 v1 => match Nat.beq (Nat.land n 1) 0 with | true => v0 | false => v1

@[expose] def get4 (t : Node4) (n : Nat) : Option Nat :=
  match t with
  | .empty => none
  | .mk l r => match Nat.beq (Nat.land n 2) 0 with | true => get2 l n | false => get2 r n

@[expose] def get8 (t : Node8) (n : Nat) : Option Nat :=
  match t with
  | .empty => none
  | .mk l r => match Nat.beq (Nat.land n 4) 0 with | true => get4 l n | false => get4 r n

@[expose] def get16 (t : Node16) (n : Nat) : Option Nat :=
  match t with
  | .empty => none
  | .mk l r => match Nat.beq (Nat.land n 8) 0 with | true => get8 l n | false => get8 r n

@[expose] def get (t : Tree32) (n : Nat) : Option Nat :=
  match t with
  | .empty => none
  | .mk l r => match Nat.beq (Nat.land n 16) 0 with | true => get16 l n | false => get16 r n

@[expose] def set2 (p : Pair2) (n : Nat) (v : Option Nat) : Pair2 :=
  match p with
  | .empty =>
      match Nat.beq (Nat.land n 1) 0 with
      | true => .mk v none
      | false => .mk none v
  | .mk v0 v1 =>
      match Nat.beq (Nat.land n 1) 0 with
      | true => .mk v v1
      | false => .mk v0 v

@[expose] def set4 (t : Node4) (n : Nat) (v : Option Nat) : Node4 :=
  match t with
  | .empty =>
      match Nat.beq (Nat.land n 2) 0 with
      | true => .mk (set2 .empty n v) .empty
      | false => .mk .empty (set2 .empty n v)
  | .mk l r =>
      match Nat.beq (Nat.land n 2) 0 with
      | true => .mk (set2 l n v) r
      | false => .mk l (set2 r n v)

@[expose] def set8 (t : Node8) (n : Nat) (v : Option Nat) : Node8 :=
  match t with
  | .empty =>
      match Nat.beq (Nat.land n 4) 0 with
      | true => .mk (set4 .empty n v) .empty
      | false => .mk .empty (set4 .empty n v)
  | .mk l r =>
      match Nat.beq (Nat.land n 4) 0 with
      | true => .mk (set4 l n v) r
      | false => .mk l (set4 r n v)

@[expose] def set16 (t : Node16) (n : Nat) (v : Option Nat) : Node16 :=
  match t with
  | .empty =>
      match Nat.beq (Nat.land n 8) 0 with
      | true => .mk (set8 .empty n v) .empty
      | false => .mk .empty (set8 .empty n v)
  | .mk l r =>
      match Nat.beq (Nat.land n 8) 0 with
      | true => .mk (set8 l n v) r
      | false => .mk l (set8 r n v)

@[expose] def set (t : Tree32) (n : Nat) (v : Option Nat) : Tree32 :=
  match t with
  | .empty =>
      match Nat.beq (Nat.land n 16) 0 with
      | true => .mk (set16 .empty n v) .empty
      | false => .mk .empty (set16 .empty n v)
  | .mk l r =>
      match Nat.beq (Nat.land n 16) 0 with
      | true => .mk (set16 l n v) r
      | false => .mk l (set16 r n v)

@[expose] def mapOpt (f : Nat → Nat) : Option Nat → Option Nat
  | none => none
  | some x => some (f x)

@[expose] def map2 (f : Nat → Nat) : Pair2 → Pair2
  | .empty => .empty
  | .mk a b => .mk (mapOpt f a) (mapOpt f b)

@[expose] def map4 (f : Nat → Nat) : Node4 → Node4
  | .empty => .empty
  | .mk l r => .mk (map2 f l) (map2 f r)

@[expose] def map8 (f : Nat → Nat) : Node8 → Node8
  | .empty => .empty
  | .mk l r => .mk (map4 f l) (map4 f r)

@[expose] def map16 (f : Nat → Nat) : Node16 → Node16
  | .empty => .empty
  | .mk l r => .mk (map8 f l) (map8 f r)

@[expose] def map (f : Nat → Nat) : Tree32 → Tree32
  | .empty => .empty
  | .mk l r => .mk (map16 f l) (map16 f r)

private theorem get2_set2_eq (p : Pair2) (i j : Nat) (v : Option Nat)
    (h0 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0) :
    get2 (set2 p i v) j = v := by
  cases p <;> simp only [set2, get2] <;> rw [← h0] <;> cases Nat.beq (Nat.land i 1) 0 <;> rfl

private theorem get2_set2_ne (p : Pair2) (i j : Nat) (v : Option Nat)
    (h0 : Nat.beq (Nat.land i 1) 0 ≠ Nat.beq (Nat.land j 1) 0) :
    get2 (set2 p i v) j = get2 p j := by
  cases p <;> simp only [set2, get2] <;>
    cases hi : Nat.beq (Nat.land i 1) 0 <;> cases hj : Nat.beq (Nat.land j 1) 0 <;>
    simp_all

private theorem get4_set4_eq (t : Node4) (i j : Nat) (v : Option Nat)
    (h1 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0)
    (h0 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0) :
    get4 (set4 t i v) j = v := by
  cases t <;> simp only [set4, get4] <;> rw [← h1] <;> cases Nat.beq (Nat.land i 2) 0 <;>
    exact get2_set2_eq _ i j v h0

private theorem get4_set4_ne (t : Node4) (i j : Nat) (v : Option Nat)
    (hne : Nat.beq (Nat.land i 2) 0 ≠ Nat.beq (Nat.land j 2) 0 ∨
           Nat.beq (Nat.land i 1) 0 ≠ Nat.beq (Nat.land j 1) 0) :
    get4 (set4 t i v) j = get4 t j := by
  by_cases h1 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0
  · have h0 : Nat.beq (Nat.land i 1) 0 ≠ Nat.beq (Nat.land j 1) 0 := hne.resolve_left (fun h => h h1)
    cases t <;> simp only [set4, get4] <;> rw [← h1] <;> cases Nat.beq (Nat.land i 2) 0 <;>
      exact get2_set2_ne _ i j v h0
  · cases t <;> simp only [set4, get4] <;>
      cases hi : Nat.beq (Nat.land i 2) 0 <;> cases hj : Nat.beq (Nat.land j 2) 0 <;>
      simp_all [get2]

private theorem get8_set8_eq (t : Node8) (i j : Nat) (v : Option Nat)
    (h2 : Nat.beq (Nat.land i 4) 0 = Nat.beq (Nat.land j 4) 0)
    (h1 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0)
    (h0 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0) :
    get8 (set8 t i v) j = v := by
  cases t <;> simp only [set8, get8] <;> rw [← h2] <;> cases Nat.beq (Nat.land i 4) 0 <;>
    exact get4_set4_eq _ i j v h1 h0

private theorem get8_set8_ne (t : Node8) (i j : Nat) (v : Option Nat)
    (hne : Nat.beq (Nat.land i 4) 0 ≠ Nat.beq (Nat.land j 4) 0 ∨
           Nat.beq (Nat.land i 2) 0 ≠ Nat.beq (Nat.land j 2) 0 ∨
           Nat.beq (Nat.land i 1) 0 ≠ Nat.beq (Nat.land j 1) 0) :
    get8 (set8 t i v) j = get8 t j := by
  by_cases h2 : Nat.beq (Nat.land i 4) 0 = Nat.beq (Nat.land j 4) 0
  · have hr := hne.resolve_left (fun h => h h2)
    cases t <;> simp only [set8, get8] <;> rw [← h2] <;> cases Nat.beq (Nat.land i 4) 0 <;>
      exact get4_set4_ne _ i j v hr
  · cases t <;> simp only [set8, get8] <;>
      cases hi : Nat.beq (Nat.land i 4) 0 <;> cases hj : Nat.beq (Nat.land j 4) 0 <;>
      simp_all [get4]

private theorem get16_set16_eq (t : Node16) (i j : Nat) (v : Option Nat)
    (h3 : Nat.beq (Nat.land i 8) 0 = Nat.beq (Nat.land j 8) 0)
    (h2 : Nat.beq (Nat.land i 4) 0 = Nat.beq (Nat.land j 4) 0)
    (h1 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0)
    (h0 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0) :
    get16 (set16 t i v) j = v := by
  cases t <;> simp only [set16, get16] <;> rw [← h3] <;> cases Nat.beq (Nat.land i 8) 0 <;>
    exact get8_set8_eq _ i j v h2 h1 h0

private theorem get16_set16_ne (t : Node16) (i j : Nat) (v : Option Nat)
    (hne : Nat.beq (Nat.land i 8) 0 ≠ Nat.beq (Nat.land j 8) 0 ∨
           Nat.beq (Nat.land i 4) 0 ≠ Nat.beq (Nat.land j 4) 0 ∨
           Nat.beq (Nat.land i 2) 0 ≠ Nat.beq (Nat.land j 2) 0 ∨
           Nat.beq (Nat.land i 1) 0 ≠ Nat.beq (Nat.land j 1) 0) :
    get16 (set16 t i v) j = get16 t j := by
  by_cases h3 : Nat.beq (Nat.land i 8) 0 = Nat.beq (Nat.land j 8) 0
  · have hr := hne.resolve_left (fun h => h h3)
    cases t <;> simp only [set16, get16] <;> rw [← h3] <;> cases Nat.beq (Nat.land i 8) 0 <;>
      exact get8_set8_ne _ i j v hr
  · cases t <;> simp only [set16, get16] <;>
      cases hi : Nat.beq (Nat.land i 8) 0 <;> cases hj : Nat.beq (Nat.land j 8) 0 <;>
      simp_all [get8]

theorem get_set_self (t : Tree32) (i : Nat) (v : Option Nat) :
    get (set t i v) i = v := by
  cases t <;> simp only [set, get] <;> cases Nat.beq (Nat.land i 16) 0 <;>
    exact get16_set16_eq _ i i v rfl rfl rfl rfl

private theorem fin32_bits_distinguish : ∀ (i j : Fin 32), i.val ≠ j.val →
    Nat.beq (Nat.land i.val 16) 0 ≠ Nat.beq (Nat.land j.val 16) 0 ∨
    Nat.beq (Nat.land i.val 8) 0 ≠ Nat.beq (Nat.land j.val 8) 0 ∨
    Nat.beq (Nat.land i.val 4) 0 ≠ Nat.beq (Nat.land j.val 4) 0 ∨
    Nat.beq (Nat.land i.val 2) 0 ≠ Nat.beq (Nat.land j.val 2) 0 ∨
    Nat.beq (Nat.land i.val 1) 0 ≠ Nat.beq (Nat.land j.val 1) 0 := by
  decide

theorem get_set_ne (t : Tree32) {i j : Nat} (hi : i < 32) (hj : j < 32) (hne : i ≠ j)
    (v : Option Nat) :
    get (set t i v) j = get t j := by
  have hbits := fin32_bits_distinguish ⟨i, hi⟩ ⟨j, hj⟩ hne
  by_cases h4 : Nat.beq (Nat.land i 16) 0 = Nat.beq (Nat.land j 16) 0
  · have hr := hbits.resolve_left (fun h => h h4)
    cases t <;> simp only [set, get] <;> rw [← h4] <;> cases Nat.beq (Nat.land i 16) 0 <;>
      exact get16_set16_ne _ i j v hr
  · cases t <;> simp only [set, get] <;>
      cases hbi : Nat.beq (Nat.land i 16) 0 <;> cases hbj : Nat.beq (Nat.land j 16) 0 <;>
      simp_all [get16]

private theorem get2_map2 (f : Nat → Nat) (p : Pair2) (n : Nat) :
    get2 (map2 f p) n = mapOpt f (get2 p n) := by
  cases p <;> simp only [map2, get2, mapOpt]
  cases Nat.beq (Nat.land n 1) 0 <;> rfl

private theorem get4_map4 (f : Nat → Nat) (t : Node4) (n : Nat) :
    get4 (map4 f t) n = mapOpt f (get4 t n) := by
  cases t <;> simp only [map4, get4, mapOpt]
  cases Nat.beq (Nat.land n 2) 0 <;> exact get2_map2 f _ n

private theorem get8_map8 (f : Nat → Nat) (t : Node8) (n : Nat) :
    get8 (map8 f t) n = mapOpt f (get8 t n) := by
  cases t <;> simp only [map8, get8, mapOpt]
  cases Nat.beq (Nat.land n 4) 0 <;> exact get4_map4 f _ n

private theorem get16_map16 (f : Nat → Nat) (t : Node16) (n : Nat) :
    get16 (map16 f t) n = mapOpt f (get16 t n) := by
  cases t <;> simp only [map16, get16, mapOpt]
  cases Nat.beq (Nat.land n 8) 0 <;> exact get8_map8 f _ n

theorem get_map (f : Nat → Nat) (t : Tree32) (n : Nat) :
    get (map f t) n = mapOpt f (get t n) := by
  cases t <;> simp only [map, get, mapOpt]
  cases Nat.beq (Nat.land n 16) 0 <;> exact get16_map16 f _ n

end Tree32

/-- Shift-free representation of `LocMap Arm64Loc`.
    Each stored birth depth `b` satisfies `b ≤ depth` and denotes De Bruijn index `depth - b`. -/
structure FastLocMap where
  depth : Nat := 0
  gpr : Tree32 := .empty
  vec : Tree32 := .empty
  flagN : Option Nat := none
  flagZ : Option Nat := none
  flagC : Option Nat := none
  flagV : Option Nat := none
  deriving Repr, Inhabited

namespace FastLocMap

@[expose] def empty : FastLocMap := {}

@[expose] def rawLookup (m : FastLocMap) : Arm64Loc → Option Nat
  | .x n => m.gpr.get n.val
  | .sp => m.gpr.get 31
  | .v n => m.vec.get n.val
  | .flagN => m.flagN
  | .flagZ => m.flagZ
  | .flagC => m.flagC
  | .flagV => m.flagV

@[expose] def rawSet (m : FastLocMap) (l : Arm64Loc) (v : Option Nat) : FastLocMap :=
  match l with
  | .x n => { m with gpr := m.gpr.set n.val v }
  | .sp => { m with gpr := m.gpr.set 31 v }
  | .v n => { m with vec := m.vec.set n.val v }
  | .flagN => { m with flagN := v }
  | .flagZ => { m with flagZ := v }
  | .flagC => { m with flagC := v }
  | .flagV => { m with flagV := v }

@[expose] def lookup (m : FastLocMap) (l : Arm64Loc) : Option VarId :=
  match m.rawLookup l with
  | none => none
  | some b => some (Nat.sub m.depth b)

/-- O(1) shift: increments `depth` without touching any register slot. -/
@[expose] def shift (m : FastLocMap) (k : Nat) : FastLocMap :=
  { m with depth := Nat.add m.depth k }

/-- Rebase all birth depths upward by `δ` when increasing `depth` to `v > m.depth` (never taken
    on valid blocks; ensures `set` is unconditionally sound for arbitrary `v`). -/
@[expose] def rebase (m : FastLocMap) (newDepth : Nat) : FastLocMap :=
  let δ := Nat.sub newDepth m.depth
  let f := fun b => Nat.add b δ
  { depth := newDepth
    gpr := m.gpr.map f
    vec := m.vec.map f
    flagN := Tree32.mapOpt f m.flagN
    flagZ := Tree32.mapOpt f m.flagZ
    flagC := Tree32.mapOpt f m.flagC
    flagV := Tree32.mapOpt f m.flagV }

/-- O(1) bind `l ↦ v` (stores birth depth `depth - v` on the fast path `v ≤ depth`). -/
@[expose] def set (m : FastLocMap) (l : Arm64Loc) (v : VarId) : FastLocMap :=
  match Nat.ble v m.depth with
  | true => m.rawSet l (some (Nat.sub m.depth v))
  | false => (m.rebase v).rawSet l (some 0)

/-- O(1) location kill. -/
@[expose] def kill (m : FastLocMap) (l : Arm64Loc) : FastLocMap :=
  m.rawSet l none

/-- Push `newLocs` onto the front of `m`, matching `LocMap.pushLocs`. -/
@[expose] def pushLocs : FastLocMap → List Arm64Loc → FastLocMap
  | m, [] => m
  | m, l :: rest => pushLocs ((m.shift 1).set l 0) rest

/-- Build a `FastLocMap` from an association list `LocMap Arm64Loc` (head entry wins). -/
@[expose] def maxVarOfList : List (Arm64Loc × VarId) → Nat → Nat
  | [], acc => acc
  | (_, v) :: rest, acc => maxVarOfList rest (match Nat.ble acc v with | true => v | false => acc)

@[expose] def ofListRev (m : FastLocMap) : List (Arm64Loc × VarId) → FastLocMap
  | [] => m
  | (l, v) :: rest => ofListRev (m.set l v) rest

@[expose] def ofList (lm : LocMap Arm64Loc) : FastLocMap :=
  ofListRev { empty with depth := maxVarOfList lm 0 } lm.reverse

/-- Materialize back to an association list (used only on rare fallback instructions). -/
@[expose] def allArm64Locs : List Arm64Loc :=
  (List.finRange 31).map Arm64Loc.x ++ [.sp] ++
  (List.finRange 32).map Arm64Loc.v ++ [.flagN, .flagZ, .flagC, .flagV]

@[expose] def toListAux (m : FastLocMap) : List Arm64Loc → LocMap Arm64Loc
  | [] => []
  | l :: rest =>
      match m.lookup l with
      | some v => (l, v) :: toListAux m rest
      | none => toListAux m rest

@[expose] def toList (m : FastLocMap) : LocMap Arm64Loc :=
  toListAux m allArm64Locs

/-- Well-formedness: every stored birth depth is `≤ m.depth`. -/
@[expose] def Wf (m : FastLocMap) : Prop :=
  ∀ l b, m.rawLookup l = some b → b ≤ m.depth

/-- Pointwise lookup agreement between a well-formed `FastLocMap` and a `LocMap Arm64Loc`. -/
@[expose] def Rel (fm : FastLocMap) (lm : LocMap Arm64Loc) : Prop :=
  fm.Wf ∧ ∀ l, fm.lookup l = @LocMap.lookup Arm64Loc arm64LocDecEq lm l

theorem rawLookup_rawSet_self (m : FastLocMap) (l : Arm64Loc) (v : Option Nat) :
    (m.rawSet l v).rawLookup l = v := by
  cases l with
  | x n => exact Tree32.get_set_self m.gpr n.val v
  | sp => exact Tree32.get_set_self m.gpr 31 v
  | v n => exact Tree32.get_set_self m.vec n.val v
  | flagN | flagZ | flagC | flagV => rfl

theorem rawLookup_rawSet_ne (m : FastLocMap) {l l' : Arm64Loc} (hne : l' ≠ l) (v : Option Nat) :
    (m.rawSet l v).rawLookup l' = m.rawLookup l' := by
  cases l with
  | x n =>
      cases l' with
      | x n' =>
          have h : n.val ≠ n'.val := fun heq => hne (congrArg Arm64Loc.x (Fin.ext heq.symm))
          exact Tree32.get_set_ne m.gpr (Nat.lt_trans n.isLt (by omega)) (Nat.lt_trans n'.isLt (by omega)) h v
      | sp => exact Tree32.get_set_ne m.gpr (Nat.lt_trans n.isLt (by omega)) (by omega) (Nat.ne_of_lt n.isLt) v
      | v _ | flagN | flagZ | flagC | flagV => rfl
  | sp =>
      cases l' with
      | x n' => exact Tree32.get_set_ne m.gpr (by omega) (Nat.lt_trans n'.isLt (by omega)) (Nat.ne_of_gt n'.isLt) v
      | sp => exact absurd rfl hne
      | v _ | flagN | flagZ | flagC | flagV => rfl
  | v n =>
      cases l' with
      | v n' =>
          have h : n.val ≠ n'.val := fun heq => hne (congrArg Arm64Loc.v (Fin.ext heq.symm))
          exact Tree32.get_set_ne m.vec n.isLt n'.isLt h v
      | x _ | sp | flagN | flagZ | flagC | flagV => rfl
  | flagN => cases l' <;> first | exact absurd rfl hne | rfl
  | flagZ => cases l' <;> first | exact absurd rfl hne | rfl
  | flagC => cases l' <;> first | exact absurd rfl hne | rfl
  | flagV => cases l' <;> first | exact absurd rfl hne | rfl

theorem rawLookup_rebase (m : FastLocMap) (newDepth : Nat) (l : Arm64Loc) :
    (m.rebase newDepth).rawLookup l =
      Tree32.mapOpt (fun b => Nat.add b (Nat.sub newDepth m.depth)) (m.rawLookup l) := by
  cases l with
  | x n => exact Tree32.get_map _ m.gpr n.val
  | sp => exact Tree32.get_map _ m.gpr 31
  | v n => exact Tree32.get_map _ m.vec n.val
  | flagN | flagZ | flagC | flagV => rfl

theorem wf_empty (d : Nat) : ({ empty with depth := d } : FastLocMap).Wf := by
  intro l b h
  cases l <;> cases h

theorem wf_shift {m : FastLocMap} (h : m.Wf) (k : Nat) : (m.shift k).Wf := by
  intro l b hb
  have := h l b hb
  dsimp only [shift]; rw [nat_add_eq]; omega

theorem lookup_shift {m : FastLocMap} (h : m.Wf) (k : Nat) (l : Arm64Loc) :
    (m.shift k).lookup l = (m.lookup l).map (· + k) := by
  unfold lookup shift
  have hrEq : ({ m with depth := Nat.add m.depth k } : FastLocMap).rawLookup l = m.rawLookup l := by
    cases l <;> rfl
  rw [hrEq]
  cases hr : m.rawLookup l with
  | none => rfl
  | some b =>
      have hb : b ≤ m.depth := h l b hr
      dsimp only [Option.map]
      congr 1; change m.depth + k - b = m.depth - b + k; omega

theorem wf_rebase {m : FastLocMap} (h : m.Wf) {newDepth : Nat} (hle : m.depth ≤ newDepth) :
    (m.rebase newDepth).Wf := by
  intro l b hb
  rw [rawLookup_rebase] at hb
  cases hr : m.rawLookup l with
  | none => simp [hr, Tree32.mapOpt] at hb
  | some b0 =>
      simp only [hr, Tree32.mapOpt, Option.some.injEq] at hb
      have hb0 := h l b0 hr
      dsimp only [rebase]; rw [nat_add_eq, nat_sub_eq] at hb; omega

theorem lookup_rebase {m : FastLocMap} (h : m.Wf) {newDepth : Nat} (hle : m.depth ≤ newDepth)
    (l : Arm64Loc) :
    (m.rebase newDepth).lookup l = m.lookup l := by
  simp only [lookup, rawLookup_rebase]
  cases hr : m.rawLookup l with
  | none => rfl
  | some b0 =>
      have hb0 := h l b0 hr
      simp only [Tree32.mapOpt, rebase]
      congr 1
      change newDepth - (b0 + (newDepth - m.depth)) = m.depth - b0
      omega

theorem wf_set {m : FastLocMap} (h : m.Wf) (l : Arm64Loc) (v : VarId) :
    (m.set l v).Wf := by
  intro l' b hb
  unfold set at hb ⊢
  cases hle : Nat.ble v m.depth with
  | true =>
      simp only [hle] at hb ⊢
      have hd : (m.rawSet l (some (Nat.sub m.depth v))).depth = m.depth := by cases l <;> rfl
      rw [hd]
      by_cases heq : l' = l
      · subst heq
        rw [rawLookup_rawSet_self] at hb
        cases hb; rw [nat_sub_eq]; omega
      · rw [rawLookup_rawSet_ne _ heq] at hb
        exact h l' b hb
  | false =>
      simp only [hle] at hb ⊢
      have hlt : m.depth ≤ v := Nat.le_of_lt (nat_lt_of_ble_eq_false hle)
      have hd : ((m.rebase v).rawSet l (some 0)).depth = v := by cases l <;> rfl
      rw [hd]
      by_cases heq : l' = l
      · subst heq
        rw [rawLookup_rawSet_self] at hb
        cases hb; omega
      · rw [rawLookup_rawSet_ne _ heq] at hb
        exact wf_rebase h hlt l' b hb

theorem lookup_set_self {m : FastLocMap} (l : Arm64Loc) (v : VarId) :
    (m.set l v).lookup l = some v := by
  unfold set lookup
  cases hle : Nat.ble v m.depth with
  | true =>
      have hle' : v ≤ m.depth := Nat.le_of_ble_eq_true hle
      simp only [rawLookup_rawSet_self]
      have hd : (m.rawSet l (some (Nat.sub m.depth v))).depth = m.depth := by
        cases l <;> rfl
      rw [hd]
      exact congrArg some (Nat.sub_sub_self hle')
  | false =>
      simp only [rawLookup_rawSet_self]
      have hd : ((m.rebase v).rawSet l (some 0)).depth = v := by
        cases l <;> rfl
      rw [hd]
      rfl

theorem lookup_set_ne {m : FastLocMap} (h : m.Wf) {l l' : Arm64Loc} (hne : l' ≠ l) (v : VarId) :
    (m.set l v).lookup l' = m.lookup l' := by
  unfold set lookup
  cases hle : Nat.ble v m.depth with
  | true =>
      simp only [rawLookup_rawSet_ne _ hne]
      have hd : (m.rawSet l (some (Nat.sub m.depth v))).depth = m.depth := by
        cases l <;> rfl
      rw [hd]
  | false =>
      have hlt : m.depth ≤ v := Nat.le_of_lt (nat_lt_of_ble_eq_false hle)
      dsimp only
      rw [rawLookup_rawSet_ne _ hne]
      have hd : ((m.rebase v).rawSet l (some 0)).depth = (m.rebase v).depth := by
        cases l <;> rfl
      rw [hd]
      exact lookup_rebase h hlt l'

theorem wf_kill {m : FastLocMap} (h : m.Wf) (l : Arm64Loc) : (m.kill l).Wf := by
  intro l' b hb
  unfold kill at hb ⊢
  have hd : (m.rawSet l none).depth = m.depth := by cases l <;> rfl
  rw [hd]
  by_cases heq : l' = l
  · subst heq; rw [rawLookup_rawSet_self] at hb; cases hb
  · rw [rawLookup_rawSet_ne _ heq] at hb
    exact h l' b hb

theorem lookup_kill_self (m : FastLocMap) (l : Arm64Loc) :
    (m.kill l).lookup l = none := by
  unfold kill lookup
  rw [rawLookup_rawSet_self]

theorem lookup_kill_ne (m : FastLocMap) {l l' : Arm64Loc} (hne : l' ≠ l) :
    (m.kill l).lookup l' = m.lookup l' := by
  unfold kill lookup
  rw [rawLookup_rawSet_ne _ hne]
  have hd : (m.rawSet l none).depth = m.depth := by cases l <;> rfl
  rw [hd]

theorem rel_shift {fm : FastLocMap} {lm : LocMap Arm64Loc} (h : Rel fm lm) (k : Nat) :
    Rel (fm.shift k) (LocMap.shift lm k) := by
  refine ⟨wf_shift h.1 k, fun l => ?_⟩
  rw [lookup_shift h.1 k l, h.2 l]
  exact (@LocMap.lookup_shift Arm64Loc arm64LocDecEq lm k l).symm

theorem rel_set {fm : FastLocMap} {lm : LocMap Arm64Loc} (h : Rel fm lm) (l : Arm64Loc) (v : VarId) :
    Rel (fm.set l v) (@LocMap.set Arm64Loc arm64LocDecEq lm l v) := by
  refine ⟨wf_set h.1 l v, fun l' => ?_⟩
  by_cases heq : l' = l
  · subst heq
    rw [lookup_set_self, @LocMap.lookup_set_self Arm64Loc arm64LocDecEq lm l' v]
  · rw [lookup_set_ne h.1 heq v, h.2 l', @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq lm l l' v heq]

theorem rel_kill {fm : FastLocMap} {lm : LocMap Arm64Loc} (h : Rel fm lm) (l : Arm64Loc) :
    Rel (fm.kill l) (@LocMap.kill Arm64Loc arm64LocDecEq lm l) := by
  refine ⟨wf_kill h.1 l, fun l' => ?_⟩
  by_cases heq : l' = l
  · subst heq
    rw [lookup_kill_self, @LocMap.lookup_kill_self Arm64Loc arm64LocDecEq lm l']
  · rw [lookup_kill_ne _ heq, h.2 l', @LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq lm l l' heq]

theorem rel_pushLocs {fm : FastLocMap} {lm : LocMap Arm64Loc} (h : Rel fm lm) (ls : List Arm64Loc) :
    Rel (fm.pushLocs ls) (@LocMap.pushLocs Arm64Loc arm64LocDecEq lm ls) := by
  unfold LocMap.pushLocs
  induction ls generalizing fm lm with
  | nil => exact h
  | cons l rest ih =>
      exact ih (rel_set (rel_shift h 1) l 0)

private theorem ofListRev_wf (m : FastLocMap) (hm : m.Wf) (xs : List (Arm64Loc × VarId)) :
    (ofListRev m xs).Wf := by
  induction xs generalizing m with
  | nil => exact hm
  | cons p rest ih => exact ih (m.set p.1 p.2) (wf_set hm p.1 p.2)

private theorem ofListRev_lookup (m : FastLocMap) (hm : m.Wf) (xs : List (Arm64Loc × VarId))
    (l : Arm64Loc) :
    (ofListRev m xs).lookup l =
      match @LocMap.lookup Arm64Loc arm64LocDecEq xs.reverse l with
      | some v => some v
      | none => m.lookup l := by
  induction xs generalizing m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      simp only [ofListRev, List.reverse_cons]
      rw [ih (m.set k v) (wf_set hm k v)]
      have hApp : ∀ (ys : List (Arm64Loc × VarId)),
          @LocMap.lookup Arm64Loc arm64LocDecEq (ys ++ [(k, v)]) l =
            match @LocMap.lookup Arm64Loc arm64LocDecEq ys l with
            | some w => some w
            | none => if k = l then some v else none := by
        intro ys
        induction ys with
        | nil => simp [LocMap.lookup]
        | cons q qs ihy =>
            rcases q with ⟨q1, q2⟩
            simp only [List.cons_append, LocMap.lookup]
            split <;> simp [ihy]
      rw [hApp rest.reverse]
      cases @LocMap.lookup Arm64Loc arm64LocDecEq rest.reverse l with
      | some w => rfl
      | none =>
          by_cases heq : k = l
          · subst heq; simp [lookup_set_self]
          · simp [heq, lookup_set_ne hm (Ne.symm heq)]

theorem rel_ofList (lm : LocMap Arm64Loc) : Rel (ofList lm) lm := by
  unfold ofList
  refine ⟨ofListRev_wf _ (wf_empty _) lm.reverse, fun l => ?_⟩
  rw [ofListRev_lookup _ (wf_empty _) lm.reverse l, List.reverse_reverse]
  cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
  | some v => rfl
  | none =>
      simp only [lookup, empty]
      cases l <;> rfl

private theorem mem_allArm64Locs (l : Arm64Loc) : l ∈ allArm64Locs := by
  cases l with
  | x n => simp [allArm64Locs]
  | sp => simp [allArm64Locs]
  | v n => simp [allArm64Locs]
  | flagN => simp [allArm64Locs]
  | flagZ => simp [allArm64Locs]
  | flagC => simp [allArm64Locs]
  | flagV => simp [allArm64Locs]

private theorem lookup_toListAux (m : FastLocMap) (ls : List Arm64Loc) (l : Arm64Loc) :
    (l ∈ ls → @LocMap.lookup Arm64Loc arm64LocDecEq (toListAux m ls) l = m.lookup l) ∧
    (l ∉ ls → @LocMap.lookup Arm64Loc arm64LocDecEq (toListAux m ls) l = none) := by
  induction ls with
  | nil => exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
  | cons a rest ih =>
      simp only [toListAux, List.mem_cons]
      constructor
      · intro hmem
        cases ha : m.lookup a with
        | none =>
            rcases hmem with rfl | hrest
            · by_cases hIn : l ∈ rest
              · exact ih.1 hIn
              · rw [ih.2 hIn, ha]
            · exact ih.1 hrest
        | some v =>
            simp only [LocMap.lookup]
            by_cases heq : a = l
            · subst heq; simp [ha]
            · simp only [heq, ↓reduceIte]
              rcases hmem with rfl | hrest
              · exact absurd rfl heq
              · exact ih.1 hrest
      · intro hnot
        have hne : a ≠ l := fun h => hnot (Or.inl h.symm)
        have hnotr : l ∉ rest := fun h => hnot (Or.inr h)
        cases ha : m.lookup a with
        | none => exact ih.2 hnotr
        | some v =>
            simp only [LocMap.lookup, hne, ↓reduceIte]
            exact ih.2 hnotr

theorem lookup_toList (m : FastLocMap) (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq m.toList l = m.lookup l :=
  (lookup_toListAux m allArm64Locs l).1 (mem_allArm64Locs l)

theorem rel_toList {m : FastLocMap} (h : m.Wf) : Rel m m.toList :=
  ⟨h, fun l => (lookup_toList m l).symm⟩

end FastLocMap

/-! ## 3. 68-Bit `Nat` Bitmask for `PreservedMap.hasInReg` -/

/-- Build a 68-bit `Nat` bitmask whose bit `arm64LocIdx l` is `1` iff `pm` has an `.inReg` entry
    for `l`. -/
@[expose] def savedInRegMaskAux : PreservedMap Arm64Loc → Nat → Nat
  | [], mask => mask
  | (l, .inReg) :: rest, mask =>
      savedInRegMaskAux rest (Nat.lor mask (Nat.shiftLeft 1 (arm64LocIdx l)))
  | (_, .spilled _ _) :: rest, mask =>
      savedInRegMaskAux rest mask

@[expose] def savedInRegMask (pm : PreservedMap Arm64Loc) : Nat :=
  savedInRegMaskAux pm 0

/-- O(1) 3-op native `Nat` check equivalent to `@PreservedMap.hasInReg Arm64Loc arm64LocDecEq`. -/
@[expose] def maskHasInReg (mask : Nat) (l : Arm64Loc) : Bool :=
  !(Nat.beq (Nat.land mask (Nat.shiftLeft 1 (arm64LocIdx l))) 0)

/-- O(|outs|) bitmask check equivalent to `PreservedMap.disjointInReg`. -/
@[expose] def maskDisjointInReg (mask : Nat) : List Arm64Loc → Bool
  | [] => true
  | l :: rest => !maskHasInReg mask l && maskDisjointInReg mask rest

private theorem maskHasInReg_eq_testBit (mask : Nat) (l : Arm64Loc) :
    maskHasInReg mask l = Nat.testBit mask (arm64LocIdx l) := by
  unfold maskHasInReg
  have hAnd : Nat.land mask (Nat.shiftLeft 1 (arm64LocIdx l)) =
      if Nat.testBit mask (arm64LocIdx l) then 2 ^ arm64LocIdx l else 0 := by
    change mask &&& (1 <<< arm64LocIdx l) = _
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases heq : i = arm64LocIdx l
    · subst heq
      cases hb : Nat.testBit mask (arm64LocIdx l) with
      | false => simp
      | true => simp
    · have h1 : (decide (i ≥ arm64LocIdx l) && Nat.testBit 1 (i - arm64LocIdx l)) = false := by
        by_cases hge : i ≥ arm64LocIdx l
        · have hpos : i - arm64LocIdx l ≠ 0 := by omega
          cases hk : i - arm64LocIdx l with
          | zero => exact absurd hk hpos
          | succ k' => simp [hge, Nat.testBit_succ]
        · simp [hge]
      rw [h1, Bool.and_false]
      cases Nat.testBit mask (arm64LocIdx l)
      · simp
      · simp [Ne.symm heq]
  rw [hAnd]
  cases Nat.testBit mask (arm64LocIdx l) with
  | false => rfl
  | true =>
      have hne : 2 ^ arm64LocIdx l ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
      have hbeq : Nat.beq (2 ^ arm64LocIdx l) 0 = false := by
        cases h : Nat.beq (2 ^ arm64LocIdx l) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hne
      simp [hbeq]

private theorem testBit_savedInRegMaskAux (pm : PreservedMap Arm64Loc) (acc : Nat) (l : Arm64Loc) :
    Nat.testBit (savedInRegMaskAux pm acc) (arm64LocIdx l) =
      (Nat.testBit acc (arm64LocIdx l) || @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l) := by
  induction pm generalizing acc with
  | nil => simp [savedInRegMaskAux, PreservedMap.hasInReg]
  | cons p rest ih =>
      rcases p with ⟨l', st⟩
      cases st with
      | spilled _ _ =>
          simp only [savedInRegMaskAux, PreservedMap.hasInReg, List.any_cons, Bool.false_or]
          exact ih acc
      | inReg =>
          simp only [savedInRegMaskAux, PreservedMap.hasInReg, List.any_cons]
          rw [ih]
          change (Nat.testBit (acc ||| (1 <<< arm64LocIdx l')) (arm64LocIdx l) || _) = _
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hbit : (decide (arm64LocIdx l ≥ arm64LocIdx l') &&
              Nat.testBit 1 (arm64LocIdx l - arm64LocIdx l')) =
              @decide (l' = l) (arm64LocDecEq l' l) := by
            by_cases heq : l' = l
            · subst heq
              have hdec : @decide (l' = l') (arm64LocDecEq l' l') = true :=
                @decide_eq_true (l' = l') (arm64LocDecEq l' l') rfl
              rw [hdec]; simp
            · have hne : arm64LocIdx l' ≠ arm64LocIdx l := fun h => heq (arm64LocIdx_inj h)
              have hdec : @decide (l' = l) (arm64LocDecEq l' l) = false :=
                @decide_eq_false (l' = l) (arm64LocDecEq l' l) heq
              rw [hdec]
              by_cases hle : arm64LocIdx l ≥ arm64LocIdx l'
              · have hpos : arm64LocIdx l - arm64LocIdx l' ≠ 0 := by omega
                cases hk : arm64LocIdx l - arm64LocIdx l' with
                | zero => exact absurd hk hpos
                | succ k' => simp [hle, Nat.testBit_succ]
              · simp [hle]
          rw [hbit, Bool.or_assoc]; rfl

theorem maskHasInReg_savedInRegMask (pm : PreservedMap Arm64Loc) (l : Arm64Loc) :
    maskHasInReg (savedInRegMask pm) l = @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l := by
  rw [maskHasInReg_eq_testBit, savedInRegMask, testBit_savedInRegMaskAux]
  simp

theorem maskDisjointInReg_savedInRegMask (pm : PreservedMap Arm64Loc) (ls : List Arm64Loc) :
    maskDisjointInReg (savedInRegMask pm) ls =
      @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq pm ls := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      simp only [maskDisjointInReg, PreservedMap.disjointInReg, List.all_cons]
      rw [maskHasInReg_savedInRegMask pm l]
      simpa [PreservedMap.disjointInReg] using congrArg ((!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l) && ·) ih

/-! ## 4. Fast Step State & Composable `LocUpdate` -/

/-- Symbolic `LocMap` update returned by parameterized instruction checkers so the same checker
    logic updates either `FastLocMap` (O(1)) or `LocMap Arm64Loc` (reference). -/
inductive LocUpdate where
  | id
  | shift (k : Nat)
  | shiftSet (k : Nat) (l : Arm64Loc) (v : VarId)
  | shiftSet2 (k : Nat) (l1 : Arm64Loc) (v1 : VarId) (l2 : Arm64Loc) (v2 : VarId)
  | shiftSetMany (k : Nat) (ws : List (Arm64Loc × VarId))
  | pushLocs (ls : List Arm64Loc)
  deriving Repr

namespace LocUpdate

@[expose] def applyList : LocUpdate → LocMap Arm64Loc → LocMap Arm64Loc
  | .id, m => m
  | .shift k, m => LocMap.shift m k
  | .shiftSet k l v, m => @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m k) l v
  | .shiftSet2 k l1 v1 l2 v2, m =>
      @LocMap.set Arm64Loc arm64LocDecEq
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m k) l1 v1) l2 v2
  | .shiftSetMany k ws, m =>
      ws.foldl (fun acc p => @LocMap.set Arm64Loc arm64LocDecEq acc p.1 p.2) (LocMap.shift m k)
  | .pushLocs ls, m => @LocMap.pushLocs Arm64Loc arm64LocDecEq m ls

@[expose] def applyFast : LocUpdate → FastLocMap → FastLocMap
  | .id, fm => fm
  | .shift k, fm => fm.shift k
  | .shiftSet k l v, fm => (fm.shift k).set l v
  | .shiftSet2 k l1 v1 l2 v2, fm => ((fm.shift k).set l1 v1).set l2 v2
  | .shiftSetMany k ws, fm =>
      ws.foldl (fun acc p => acc.set p.1 p.2) (fm.shift k)
  | .pushLocs ls, fm => fm.pushLocs ls

theorem applyFast_rel (u : LocUpdate) {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (h : FastLocMap.Rel fm lm) :
    FastLocMap.Rel (u.applyFast fm) (u.applyList lm) := by
  cases u with
  | id => exact h
  | shift k => exact FastLocMap.rel_shift h k
  | shiftSet k l v => exact FastLocMap.rel_set (FastLocMap.rel_shift h k) l v
  | shiftSet2 k l1 v1 l2 v2 =>
      exact FastLocMap.rel_set (FastLocMap.rel_set (FastLocMap.rel_shift h k) l1 v1) l2 v2
  | shiftSetMany k ws =>
      simp only [applyFast, applyList]
      have hFold : ∀ (xs : List (Arm64Loc × VarId)) (fm0 : FastLocMap) (lm0 : LocMap Arm64Loc),
          FastLocMap.Rel fm0 lm0 →
          FastLocMap.Rel (xs.foldl (fun acc p => acc.set p.1 p.2) fm0)
            (xs.foldl (fun acc p => @LocMap.set Arm64Loc arm64LocDecEq acc p.1 p.2) lm0) := by
        intro xs
        induction xs with
        | nil => intro _ _ h0; exact h0
        | cons p rest ih =>
            intro fm0 lm0 h0
            exact ih _ _ (FastLocMap.rel_set h0 p.1 p.2)
      exact hFold ws (fm.shift k) (LocMap.shift lm k) (FastLocMap.rel_shift h k)
  | pushLocs ls => exact FastLocMap.rel_pushLocs h ls

end LocUpdate

/-- Fast kernel-reducible stepping state threading `FastLocMap` and `inRegMask`. -/
structure FastStepState where
  flm : FastLocMap
  spOffset : Int
  savedMap : PreservedMap Arm64Loc
  inRegMask : Nat
  retState : SavedLocState
  spills : List SpillSlotDesc := []
  deriving Repr, Inhabited

namespace FastStepState

@[expose] def ofStepState (st : Arm64StepState) : FastStepState :=
  { flm := FastLocMap.ofList st.locMap
    spOffset := st.spOffset
    savedMap := st.savedMap
    inRegMask := savedInRegMask st.savedMap
    retState := st.retState
    spills := st.spills }

@[expose] def toStepState (fst : FastStepState) : Arm64StepState :=
  { locMap := fst.flm.toList
    spOffset := fst.spOffset
    savedMap := fst.savedMap
    retState := fst.retState
    spills := fst.spills }

@[expose] def Rel (fst : FastStepState) (st : Arm64StepState) : Prop :=
  FastLocMap.Rel fst.flm st.locMap ∧
  fst.spOffset = st.spOffset ∧
  fst.savedMap = st.savedMap ∧
  fst.inRegMask = savedInRegMask st.savedMap ∧
  fst.retState = st.retState ∧
  fst.spills = st.spills

theorem rel_ofStepState (st : Arm64StepState) : Rel (ofStepState st) st :=
  ⟨FastLocMap.rel_ofList st.locMap, rfl, rfl, rfl, rfl, rfl⟩

theorem rel_toStepState {fst : FastStepState} {st : Arm64StepState} (h : Rel fst st) :
    Rel fst fst.toStepState :=
  ⟨FastLocMap.rel_toList h.1.1, rfl, rfl, by rw [toStepState, h.2.2.2.1, h.2.2.1], rfl, rfl⟩

theorem toStepState_locEq {fst : FastStepState} {st : Arm64StepState} (h : Rel fst st) :
    ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq fst.toStepState.locMap l =
      @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l := by
  intro l
  rw [toStepState, FastLocMap.lookup_toList, h.1.2 l]

end FastStepState

/-! ## 5. Balanced Index Tree (`IdxTree`) for `O(log B)` Block Lookups -/

inductive IdxTree (α : Type) where
  | empty
  | leaf (x : α)
  | node (leftSz : Nat) (l r : IdxTree α)
  deriving Repr, Inhabited

namespace IdxTree

@[expose] def get? {α : Type} : IdxTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, i => match Nat.beq i 0 with | true => some x | false => none
  | .node lsz l r, i =>
      match Nat.blt i lsz with
      | true => l.get? i
      | false => r.get? (Nat.sub i lsz)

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

@[expose] def ofList {α : Type} (xs : List α) : IdxTree α :=
  (buildAux xs.length xs).1

private theorem buildAux_spec {α : Type} (n : Nat) (xs : List α) (hlen : n ≤ xs.length) :
    (buildAux n xs).2 = xs.drop n ∧
    (∀ i, (buildAux n xs).1.get? i = (xs.take n)[i]?) := by
  induction n using Nat.strongRecOn generalizing xs with
  | _ n ih =>
      cases n with
      | zero =>
          unfold buildAux
          refine ⟨by simp, fun i => by simp [get?]⟩
      | succ n1 =>
          cases n1 with
          | zero =>
              cases xs with
              | nil => simp at hlen
              | cons x rest =>
                  unfold buildAux
                  refine ⟨by simp, fun i => ?_⟩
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
              have hRestLe : Nat.sub (k + 2) half ≤ (buildAux half xs).2.length := by rw [nat_sub_eq]; omega
              have hR := ih (Nat.sub (k + 2) half) hRestLt (buildAux half xs).2 hRestLe
              refine ⟨?_, ?_⟩
              · rw [hR.1, hL.1, List.drop_drop, nat_sub_eq]
                congr 1; omega
              · intro i
                simp only [get?]
                cases hlt : Nat.blt i half with
                | true =>
                    have hi : i < half := nat_lt_of_blt_eq_true hlt
                    rw [hL.2 i, List.getElem?_take_of_lt hi,
                        List.getElem?_take_of_lt (by omega : i < k + 2)]
                | false =>
                    have hge : half ≤ i := nat_le_of_blt_eq_false hlt
                    rw [hR.2 (Nat.sub i half), hL.1]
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
  have h := (buildAux_spec xs.length xs (Nat.le_refl _)).2 i
  simpa [ofList] using h

end IdxTree

/-! ## 6. Balanced Relocation Index (`RelocIndex`) for `O(log R)` `relocSiteAt` -/

inductive RelocTree where
  | empty
  | node (r : RelocSite) (l ri : RelocTree)
  deriving Repr, Inhabited

/-- Fast relocation lookup table: balanced BST when `relocs` is strictly sorted by `offset`,
    falling back to linear `relocSiteAt` otherwise. -/
inductive RelocIndex where
  | empty
  | tree (t : RelocTree)
  | linear (rs : List RelocSite)
  deriving Repr, Inhabited

namespace RelocIndex

@[expose] def isStrictlySortedFrom (prevOff : Nat) : List RelocSite → Bool
  | [] => true
  | r :: rest =>
      match Nat.blt prevOff r.offset with
      | true => isStrictlySortedFrom r.offset rest
      | false => false

@[expose] def isStrictlySorted : List RelocSite → Bool
  | [] => true
  | r :: rest => isStrictlySortedFrom r.offset rest

@[expose] def buildTreeAux (n : Nat) (xs : List RelocSite) : RelocTree × List RelocSite :=
  match n with
  | 0 => (.empty, xs)
  | m + 1 =>
      let leftN := Nat.div m 2
      let rightN := Nat.sub m leftN
      let (l, xs1) := buildTreeAux leftN xs
      match xs1 with
      | [] => (l, [])
      | r :: xs2 =>
          let (ri, xs3) := buildTreeAux rightN xs2
          (.node r l ri, xs3)
termination_by n
decreasing_by
  · change m / 2 < m + 1; omega
  · change m - m / 2 < m + 1; omega

@[expose] def ofList (rs : List RelocSite) : RelocIndex :=
  match rs with
  | [] => .empty
  | _ =>
      match isStrictlySorted rs with
      | true => .tree (buildTreeAux rs.length rs).1
      | false => .linear rs

@[expose] def treeLookup : RelocTree → Nat → Option RelocSite
  | .empty, _ => none
  | .node r l ri, off =>
      match Nat.beq off r.offset with
      | true => some r
      | false =>
          match Nat.blt off r.offset with
          | true => treeLookup l off
          | false => treeLookup ri off

@[expose] def lookup (idx : RelocIndex) (off : Nat) : Option RelocSite :=
  match idx with
  | .empty => none
  | .tree t => treeLookup t off
  | .linear rs => relocSiteAt rs off

private theorem find?_eq_none_of_all_gt {rs : List RelocSite} {off : Nat}
    (h : ∀ r ∈ rs, off < r.offset) :
    rs.find? (fun r => r.offset == off) = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.find?]
      have hlt : off < r.offset := h r (List.mem_cons_self ..)
      have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
      rw [hne]
      exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem find?_eq_none_of_all_lt {rs : List RelocSite} {off : Nat}
    (h : ∀ r ∈ rs, r.offset < off) :
    rs.find? (fun r => r.offset == off) = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.find?]
      have hlt : r.offset < off := h r (List.mem_cons_self ..)
      have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
      rw [hne]
      exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem sortedFrom_all_gt {prev : Nat} {rs : List RelocSite}
    (hs : isStrictlySortedFrom prev rs = true) :
    ∀ r ∈ rs, prev < r.offset := by
  induction rs generalizing prev with
  | nil => intro _ hm; cases hm
  | cons r rest ih =>
      simp only [isStrictlySortedFrom] at hs
      cases hlt : Nat.blt prev r.offset with
      | false => rw [hlt] at hs; cases hs
      | true =>
          rw [hlt] at hs
          have hlt' : prev < r.offset := nat_lt_of_blt_eq_true hlt
          intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hmem
          · exact hlt'
          · exact Nat.lt_trans hlt' (ih hs r' hmem)

private theorem sorted_drop {rs : List RelocSite} (hs : isStrictlySorted rs = true) (k : Nat) :
    isStrictlySorted (rs.drop k) = true := by
  induction k generalizing rs with
  | zero => simpa using hs
  | succ k ih =>
      cases rs with
      | nil => rfl
      | cons r rest =>
          simp only [List.drop_succ_cons]
          apply ih
          cases rest with
          | nil => rfl
          | cons r2 rest2 =>
              simp only [isStrictlySorted, isStrictlySortedFrom] at hs ⊢
              cases hlt : Nat.blt r.offset r2.offset with
              | false => rw [hlt] at hs; cases hs
              | true => rw [hlt] at hs; exact hs

private theorem sorted_take {rs : List RelocSite} (hs : isStrictlySorted rs = true) (k : Nat) :
    isStrictlySorted (rs.take k) = true := by
  have hAux : ∀ (prev : Nat) (xs : List RelocSite) (m : Nat),
      isStrictlySortedFrom prev xs = true → isStrictlySortedFrom prev (xs.take m) = true := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _; simp [isStrictlySortedFrom]
    | cons x rest ih =>
        intro m h
        cases m with
        | zero => rfl
        | succ m' =>
            simp only [List.take_succ_cons, isStrictlySortedFrom] at h ⊢
            cases hlt : Nat.blt prev x.offset with
            | false => rw [hlt] at h; cases h
            | true => rw [hlt] at h; exact ih x.offset m' h
  cases rs with
  | nil => simp [isStrictlySorted]
  | cons r rest =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [List.take_succ_cons, isStrictlySorted] at hs ⊢
          exact hAux r.offset rest k' hs

private theorem sorted_split_bounds {xs : List RelocSite} {leftN : Nat} {r : RelocSite}
    {rest : List RelocSite}
    (hs : isStrictlySorted xs = true)
    (hDrop : xs.drop leftN = r :: rest) :
    (∀ x ∈ xs.take leftN, x.offset < r.offset) ∧
    (∀ y ∈ rest, r.offset < y.offset) := by
  have hDropS : isStrictlySorted (r :: rest) = true := by
    rw [← hDrop]; exact sorted_drop hs leftN
  have hRight : ∀ y ∈ rest, r.offset < y.offset := sortedFrom_all_gt hDropS
  have hLeft : ∀ x ∈ xs.take leftN, x.offset < r.offset := by
    have hAux : ∀ (ys : List RelocSite) (k : Nat),
        isStrictlySorted ys = true → ys.drop k = r :: rest →
        ∀ x ∈ ys.take k, x.offset < r.offset := by
      intro ys
      induction ys with
      | nil => intro k _ _ x hx; simp at hx
      | cons y ys' ih =>
          intro k hys hdk x hx
          cases k with
          | zero => simp at hx
          | succ k' =>
              simp only [List.take_succ_cons, List.mem_cons] at hx
              simp only [List.drop_succ_cons] at hdk
              rcases hx with rfl | hx'
              · have hMem : r ∈ ys' := by
                  have h1 : r ∈ ys'.drop k' := by rw [hdk]; exact List.mem_cons_self ..
                  exact List.mem_of_mem_drop h1
                exact sortedFrom_all_gt hys r hMem
              · exact ih k' (sorted_drop hys 1) hdk x hx'
    exact hAux xs leftN hs hDrop
  exact ⟨hLeft, hRight⟩

private theorem buildTreeAux_spec (n : Nat) (xs : List RelocSite)
    (hlen : n ≤ xs.length) (hs : isStrictlySorted xs = true) :
    (buildTreeAux n xs).2 = xs.drop n ∧
    (∀ off, treeLookup (buildTreeAux n xs).1 off = (xs.take n).find? (fun r => r.offset == off)) := by
  induction n using Nat.strongRecOn generalizing xs with
  | _ n ih =>
      cases n with
      | zero =>
          unfold buildTreeAux
          refine ⟨by simp, fun _ => rfl⟩
      | succ m =>
          unfold buildTreeAux
          dsimp only
          generalize hLeftDef : Nat.div m 2 = leftN
          generalize hRightDef : Nat.sub m leftN = rightN
          have hLeftEq : leftN = m / 2 := hLeftDef.symm
          have hRightEq : rightN = m - leftN := hRightDef.symm
          have hLeftLt : leftN < m + 1 := by rw [hLeftEq]; omega
          have hRightLt : rightN < m + 1 := by rw [hRightEq, hLeftEq]; omega
          have hL := ih leftN hLeftLt xs (by omega) hs
          have hXs1 : (buildTreeAux leftN xs).2 = xs.drop leftN := hL.1
          cases hDrop : xs.drop leftN with
          | nil =>
              have hLenD : (xs.drop leftN).length = xs.length - leftN := List.length_drop
              rw [hDrop] at hLenD; simp at hLenD; omega
          | cons r xs2 =>
              have hXs1' : (buildTreeAux leftN xs).2 = r :: xs2 := hXs1.trans hDrop
              rw [hXs1']
              dsimp only
              have hXs2Len : xs2.length = xs.length - leftN - 1 := by
                have hLenD : (xs.drop leftN).length = xs.length - leftN := List.length_drop
                rw [hDrop] at hLenD; simp at hLenD; omega
              have hXs2S : isStrictlySorted xs2 = true := by
                have h1 : isStrictlySorted (r :: xs2) = true := by
                  rw [← hDrop]; exact sorted_drop hs leftN
                exact sorted_drop h1 1
              have hR := ih rightN hRightLt xs2 (by omega) hXs2S
              have hBounds := sorted_split_bounds hs hDrop
              have hTakeSplit : xs.take (m + 1) = xs.take leftN ++ r :: xs2.take rightN := by
                have h1 : xs = xs.take leftN ++ r :: xs2 := by
                  rw [← hDrop, List.take_append_drop]
                have hLenL : (xs.take leftN).length = leftN := List.length_take_of_le (by omega)
                have h2 : xs.take (m + 1) = (xs.take leftN ++ r :: xs2).take (m + 1) :=
                  congrArg (List.take (m + 1)) h1
                rw [h2, List.take_append, hLenL, List.take_of_length_le (by omega)]
                have hSub : m + 1 - leftN = rightN + 1 := by rw [hRightEq, hLeftEq]; omega
                rw [hSub, List.take_succ_cons]
              refine ⟨?_, ?_⟩
              · rw [hR.1]
                have hDropEq : xs.drop (m + 1) = xs2.drop rightN := by
                  have h1 : m + 1 = leftN + 1 + rightN := by rw [hRightEq, hLeftEq]; omega
                  rw [h1, ← List.drop_drop]
                  have h2 : xs.drop (leftN + 1) = xs2 := by
                    rw [← List.drop_drop, hDrop]; rfl
                  rw [h2]
                exact hDropEq.symm
              · intro off
                rw [hTakeSplit, List.find?_append, List.find?_cons]
                simp only [treeLookup]
                cases hEq : Nat.beq off r.offset with
                | true =>
                    have hoff : off = r.offset := Nat.eq_of_beq_eq_true hEq
                    subst hoff
                    have hLNone : (xs.take leftN).find? (fun x => x.offset == r.offset) = none :=
                      find?_eq_none_of_all_lt hBounds.1
                    rw [hLNone]
                    simp
                | false =>
                    have hne : r.offset ≠ off := fun h => by
                      have : Nat.beq off r.offset = true := by rw [h]; exact Nat.beq_refl _
                      rw [this] at hEq; cases hEq
                    have hBne : (r.offset == off) = false := beq_false_of_ne hne
                    rw [hBne]
                    cases hLt : Nat.blt off r.offset with
                    | true =>
                        have hLt' : off < r.offset := nat_lt_of_blt_eq_true hLt
                        rw [hL.2 off]
                        have hRNone : (xs2.take rightN).find? (fun x => x.offset == off) = none :=
                          find?_eq_none_of_all_gt (fun y hy =>
                            Nat.lt_trans hLt' (hBounds.2 y (List.mem_of_mem_take hy)))
                        rw [hRNone]
                        cases (xs.take leftN).find? (fun x => x.offset == off) <;> rfl
                    | false =>
                        have hGt' : r.offset < off := by
                          have := nat_le_of_blt_eq_false hLt; omega
                        rw [hR.2 off]
                        have hLNone : (xs.take leftN).find? (fun x => x.offset == off) = none :=
                          find?_eq_none_of_all_lt (fun x hx => Nat.lt_trans (hBounds.1 x hx) hGt')
                        rw [hLNone]; rfl

theorem lookup_ofList (rs : List RelocSite) (off : Nat) :
    (ofList rs).lookup off = relocSiteAt rs off := by
  unfold ofList
  cases rs with
  | nil => rfl
  | cons r rest =>
      dsimp only
      cases hs : isStrictlySorted (r :: rest) with
      | false => rfl
      | true =>
          simp only [lookup]
          have h := (buildTreeAux_spec (r :: rest).length (r :: rest) (Nat.le_refl _) hs).2 off
          simpa [relocSiteAt] using h

end RelocIndex

end -- public section

end ProofLib.Arm64.V4
