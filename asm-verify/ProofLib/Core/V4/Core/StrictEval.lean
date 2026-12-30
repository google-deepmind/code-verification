/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# CPS-Strict Forcing Combinators (`ProofLib.Core.V4.Core.StrictEval`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, `0 TCB`,
  zero target-ISA imports).
- **Design**:
  Lean's kernel uses call-by-name WHNF reduction, so naive `List.foldl` / `Nat.repeat` / `Option`
  pipelines over symbolic evaluator states accumulate deep nested closures (`3–8 GiB` peak RSS
  under `decide +kernel` / `leanchecker`). Pattern-matching on constructors in CPS forces the
  major premise to WHNF before invoking the continuation, keeping peak kernel memory flat while
  remaining extensionally equal to standard `Option.bind`, `Option.map`, `List.foldl`,
  `List.foldlM`, `List.all`, `List.any`, and `Nat.repeat`.
- **Key API**:
  - Forcers: `forceBool`, `forceOption`, `forceProd`, `forceProdWith`, `forceNat`, `forceList`.
  - Combinators: `strictBind`, `strictBindWith`, `strictBindProd`, `strictMap`, `strictFoldl`,
    `strictFoldlProd`, `strictFoldlNat`, `strictFoldlOption`, `strictFoldlOptionWith`,
    `strictAll`, `strictAny`, `strictRepeat`, `strictRepeatOption`.
  - `@[simp]` bridges to standard prelude combinators.
-/

set_option autoImplicit false

namespace ProofLib.V4

public section

/-! ## 1. CPS Constructor Forcers -/

/-- Force a `Bool` to `true`/`false` before passing it to `k`. -/
@[expose] def forceBool {γ : Type} (b : Bool) (k : Bool → γ) : γ :=
  match b with
  | true => k true
  | false => k false

/-- Force an `Option` outer constructor before passing it to `k`. -/
@[expose] def forceOption {α γ : Type} (o : Option α) (k : Option α → γ) : γ :=
  match o with
  | none => k none
  | some a => k (some a)

/-- Force a `Prod` constructor and pass its unpacked fields to `k`. -/
@[expose] def forceProd {α β γ : Type} (p : α × β) (k : α → β → γ) : γ :=
  match p with
  | (a, b) => k a b

/-- Force a `Prod` constructor and both components via `fa` and `fb` before passing `(a', b')` to `k`. -/
@[expose] def forceProdWith {α β γ : Type}
    (fa : α → (α → γ) → γ) (fb : β → (β → γ) → γ)
    (p : α × β) (k : α × β → γ) : γ :=
  match p with
  | (a, b) => fa a fun a' => fb b fun b' => k (a', b')

/-- Force a `Nat` thunk via `Nat.casesOn` so the kernel reduces it to a literal before invoking `k`. -/
@[expose] def forceNat {γ : Type} (n : Nat) (k : Nat → γ) : γ :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Force the head constructor of a `List` before passing it to `k`. -/
@[expose] def forceList {α γ : Type} (xs : List α) (k : List α → γ) : γ :=
  match xs with
  | [] => k []
  | x :: rest => k (x :: rest)

/-! ## 2. Strict `Option`, `List`, and `Nat` Combinators -/

/-- Strict `Option.bind` forcing the outer `Option` constructor via direct `match`. -/
@[expose] def strictBind {α β : Type} (x : Option α) (k : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => k a

/-- Strict `Option.bind` that additionally forces the unwrapped payload via `force`. -/
@[expose] def strictBindWith {α β : Type}
    (force : α → (α → Option β) → Option β) (x : Option α) (k : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => force a k

/-- Strict `Option.bind` unpacking a pair payload `(a, b)` before invoking `k`. -/
@[expose] def strictBindProd {α β γ : Type}
    (x : Option (α × β)) (k : α → β → Option γ) : Option γ :=
  match x with
  | none => none
  | some (a, b) => k a b

/-- Strict `Option.map` forcing the outer `Option` constructor via direct `match`. -/
@[expose] def strictMap {α β : Type} (f : α → β) (x : Option α) : Option β :=
  match x with
  | none => none
  | some a => some (f a)

/-- CPS-strict left fold forcing each intermediate accumulator via `force` before stepping. -/
@[expose] def strictFoldl {α β : Type}
    (force : α → (α → α) → α) (f : α → β → α) (init : α) : List β → α
  | [] => init
  | x :: xs => force (f init x) fun acc => strictFoldl force f acc xs

/-- Specialized strict left fold over a pair accumulator `(a, b)`, forcing `Prod.mk` every step. -/
@[expose] def strictFoldlProd {α β γ : Type}
    (f : α → β → γ → α × β) (a : α) (b : β) : List γ → α × β
  | [] => (a, b)
  | x :: xs =>
      match f a b x with
      | (a', b') => strictFoldlProd f a' b' xs

/-- Specialized strict left fold over a `Nat` accumulator, forcing each intermediate `Nat`. -/
@[expose] def strictFoldlNat {β : Type}
    (f : Nat → β → Nat) (acc : Nat) : List β → Nat
  | [] => acc
  | x :: xs =>
      match f acc x with
      | 0 => strictFoldlNat f 0 xs
      | m + 1 => strictFoldlNat f (m + 1) xs

/-- Short-circuiting strict `Option` left fold forcing the `Option` shell at every step. -/
@[expose] def strictFoldlOption {α β : Type}
    (f : α → β → Option α) (init : α) : List β → Option α
  | [] => some init
  | x :: xs =>
      match f init x with
      | none => none
      | some acc => strictFoldlOption f acc xs

/-- Short-circuiting strict `Option` left fold also forcing the inner state via `force` every step. -/
@[expose] def strictFoldlOptionWith {α β : Type}
    (force : α → (α → Option α) → Option α)
    (f : α → β → Option α) (init : α) : List β → Option α
  | [] => some init
  | x :: xs =>
      match f init x with
      | none => none
      | some acc => force acc fun acc' => strictFoldlOptionWith force f acc' xs

/-- Short-circuiting strict `List.all` via direct `Bool` `match`. -/
@[expose] def strictAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
      match p x with
      | false => false
      | true => strictAll p xs

/-- Short-circuiting strict `List.any` via direct `Bool` `match`. -/
@[expose] def strictAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
      match p x with
      | true => true
      | false => strictAny p xs

/-- Strict `n`-step iteration forcing each intermediate state via `force`. -/
@[expose] def strictRepeat {α : Type}
    (force : α → (α → α) → α) (f : α → α) : Nat → α → α
  | 0, acc => acc
  | n + 1, acc => force (f acc) fun acc' => strictRepeat force f n acc'

/-- Short-circuiting strict `n`-step `Option` iteration forcing each intermediate state via `force`. -/
@[expose] def strictRepeatOption {α : Type}
    (force : α → (α → Option α) → Option α) (f : α → Option α) : Nat → α → Option α
  | 0, acc => some acc
  | n + 1, acc =>
      match f acc with
      | none => none
      | some acc' => force acc' fun acc'' => strictRepeatOption force f n acc''

/-! ## 3. `@[simp]` Equivalence Bridges to Standard Prelude Combinators -/

@[simp] theorem forceBool_eq {γ : Type} (b : Bool) (k : Bool → γ) :
    forceBool b k = k b := by
  cases b <;> rfl

@[simp] theorem forceOption_eq {α γ : Type} (o : Option α) (k : Option α → γ) :
    forceOption o k = k o := by
  cases o <;> rfl

@[simp] theorem forceProd_eq {α β γ : Type} (p : α × β) (k : α → β → γ) :
    forceProd p k = k p.1 p.2 := by
  cases p; rfl

theorem forceProdWith_eq {α β γ : Type}
    {fa : α → (α → γ) → γ} {fb : β → (β → γ) → γ}
    (hfa : ∀ a k, fa a k = k a) (hfb : ∀ b k, fb b k = k b)
    (p : α × β) (k : α × β → γ) :
    forceProdWith fa fb p k = k p := by
  cases p with
  | mk a b => simp only [forceProdWith, hfa, hfb]

@[simp] theorem forceNat_eq {γ : Type} (n : Nat) (k : Nat → γ) :
    forceNat n k = k n := by
  cases n <;> rfl

@[simp] theorem forceList_eq {α γ : Type} (xs : List α) (k : List α → γ) :
    forceList xs k = k xs := by
  cases xs <;> rfl

@[simp] theorem strictBind_eq_bind {α β : Type} (x : Option α) (k : α → Option β) :
    strictBind x k = x.bind k := by
  cases x <;> rfl

theorem strictBindWith_eq_bind {α β : Type}
    {force : α → (α → Option β) → Option β} (hForce : ∀ a k, force a k = k a)
    (x : Option α) (k : α → Option β) :
    strictBindWith force x k = x.bind k := by
  cases x with
  | none => rfl
  | some a => exact hForce a k

@[simp] theorem strictBindProd_eq_bind {α β γ : Type}
    (x : Option (α × β)) (k : α → β → Option γ) :
    strictBindProd x k = x.bind (fun p => k p.1 p.2) := by
  cases x with
  | none => rfl
  | some p => cases p; rfl

@[simp] theorem strictMap_eq_map {α β : Type} (f : α → β) (x : Option α) :
    strictMap f x = x.map f := by
  cases x <;> rfl

theorem strictFoldl_eq_foldl {α β : Type}
    {force : α → (α → α) → α} (hForce : ∀ a k, force a k = k a)
    (f : α → β → α) (init : α) (xs : List β) :
    strictFoldl force f init xs = xs.foldl f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictFoldl, hForce, List.foldl]
      exact ih (f init x)

@[simp] theorem strictFoldlProd_eq_foldl {α β γ : Type}
    (f : α → β → γ → α × β) (a : α) (b : β) (xs : List γ) :
    strictFoldlProd f a b xs = xs.foldl (fun p x => f p.1 p.2 x) (a, b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictFoldlProd, List.foldl]
      cases h : f a b x with
      | mk a' b' => exact ih a' b'

@[simp] theorem strictFoldlNat_eq_foldl {β : Type}
    (f : Nat → β → Nat) (acc : Nat) (xs : List β) :
    strictFoldlNat f acc xs = xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictFoldlNat, List.foldl]
      cases h : f acc x with
      | zero => exact ih 0
      | succ m => exact ih (m + 1)

@[simp] theorem strictFoldlOption_eq_foldlM {α β : Type}
    (f : α → β → Option α) (init : α) (xs : List β) :
    strictFoldlOption f init xs = xs.foldlM f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictFoldlOption, List.foldlM]
      cases f init x with
      | none => rfl
      | some acc => exact ih acc

theorem strictFoldlOptionWith_eq_foldlM {α β : Type}
    {force : α → (α → Option α) → Option α} (hForce : ∀ a k, force a k = k a)
    (f : α → β → Option α) (init : α) (xs : List β) :
    strictFoldlOptionWith force f init xs = xs.foldlM f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictFoldlOptionWith, List.foldlM]
      cases f init x with
      | none => rfl
      | some acc =>
          dsimp only [bind, Option.bind]
          rw [hForce]
          exact ih acc

@[simp] theorem strictAll_eq_all {α : Type} (p : α → Bool) (xs : List α) :
    strictAll p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictAll, List.all]
      cases p x with
      | false => rfl
      | true => simpa using ih

@[simp] theorem strictAny_eq_any {α : Type} (p : α → Bool) (xs : List α) :
    strictAny p xs = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [strictAny, List.any]
      cases p x with
      | true => rfl
      | false => simpa using ih

private theorem repeat_succ_apply {α : Type} (f : α → α) (n : Nat) (acc : α) :
    Nat.repeat f (n + 1) acc = Nat.repeat f n (f acc) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem strictRepeat_eq_repeat {α : Type}
    {force : α → (α → α) → α} (hForce : ∀ a k, force a k = k a)
    (f : α → α) (n : Nat) (acc : α) :
    strictRepeat force f n acc = Nat.repeat f n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
      simp only [strictRepeat, hForce]
      rw [ih (f acc), repeat_succ_apply]

theorem strictRepeatOption_eq {α : Type}
    {force : α → (α → Option α) → Option α} (hForce : ∀ a k, force a k = k a)
    (f : α → Option α) (n : Nat) (acc : α) :
    strictRepeatOption force f n acc =
      match n with
      | 0 => some acc
      | m + 1 => (f acc).bind (strictRepeatOption force f m) := by
  cases n with
  | zero => rfl
  | succ m =>
      simp only [strictRepeatOption]
      cases f acc with
      | none => rfl
      | some acc' => exact hForce acc' _

end

end ProofLib.V4
