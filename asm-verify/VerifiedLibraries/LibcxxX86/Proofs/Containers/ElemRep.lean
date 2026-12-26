/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Hoare
public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.CxxAbiX86.Proofs.Vtable
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# Parametric C++ Template Container Representations (`VerifiedLibraries.LibcxxX86.Proofs.Containers.ElemRep`)

Higher-order separation-logic infrastructure for LLVM `libc++` C++ template containers on x86-64:
1. Ramified-frame mutable element focus (`CxxFocus`, `CxxFocus2`) with `X86.Reaches` update rules.
2. Contiguous element arrays (`CxxElemsAt`) with append, split, uninit conversion, and focus.
3. Template callback contracts (`CxxDtorContract`, `CxxCompareContract`, `CxxEqContract`,
   `CxxHashContract`) using `ProofLib.X86.ABI.FnSpecAt`.
4. Parametric container predicates: `CxxSpanAt`, `CxxStringViewAt`, `CxxVecAt`, `CxxUniquePtrAt`,
   `CxxSharedWeakCountAt`, `CxxSharedPtrAt`, and pointer-range iterators (`CxxPtrIterAt`).
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.CxxAbiX86
open scoped X86.SepNotation

/-! ## 1. Ramified-Frame Focus (`CxxFocus`, `CxxFocus2`) -/

/-- Ramified-frame focus: given `container c`, focuses a single element `elemRep ptr x` together
    with a magic-wand continuation restoring `container (update x')` for any updated `x'`. -/
@[expose] def CxxFocus {C T : Type} (container : C → X86.SepProp) (elemRep : BitVec 64 → T → X86.SepProp)
    (ptr : BitVec 64) (x : T) (update : T → C) : X86.SepProp :=
  elemRep ptr x ∗ (∀ₛ x' : T, elemRep ptr x' -∗ container (update x'))

/-- Two-element ramified-frame focus for in-place swaps or pairwise updates. -/
@[expose] def CxxFocus2 {C T₁ T₂ : Type} (container : C → X86.SepProp)
    (rep₁ : BitVec 64 → T₁ → X86.SepProp) (rep₂ : BitVec 64 → T₂ → X86.SepProp)
    (p₁ p₂ : BitVec 64) (x₁ : T₁) (x₂ : T₂) (update : T₁ → T₂ → C) : X86.SepProp :=
  rep₁ p₁ x₁ ∗ rep₂ p₂ x₂ ∗
  (∀ₛ (x₁' : T₁) (x₂' : T₂), (rep₁ p₁ x₁' ∗ rep₂ p₂ x₂') -∗ container (update x₁' x₂'))

theorem CxxFocus.intro {C T : Type} {P R : X86.SepProp}
    {container : C → X86.SepProp} {elemRep : BitVec 64 → T → X86.SepProp}
    {ptr : BitVec 64} {x : T} {update : T → C}
    (hsplit : P ⊢ (elemRep ptr x ∗ R))
    (hclose : ∀ x' : T, (elemRep ptr x' ∗ R) ⊢ container (update x')) :
    P ⊢ CxxFocus container elemRep ptr x update := by
  unfold CxxFocus
  refine X86.Entails.trans hsplit (X86.sepConj_mono_right _ ?_)
  refine X86.sepForall_intro fun x' => X86.sepImp_intro ?_
  exact X86.Entails.trans (by sep_perm) (hclose x')

theorem CxxFocus.close {C T : Type}
    {container : C → X86.SepProp} {elemRep : BitVec 64 → T → X86.SepProp}
    {ptr : BitVec 64} {x' : T} {update : T → C} :
    (elemRep ptr x' ∗ (∀ₛ y : T, elemRep ptr y -∗ container (update y))) ⊢
      container (update x') :=
  X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepForall_elim _ x'))
    (X86.Entails.trans (by sep_perm)
      (X86.sepImp_elim (P := elemRep ptr x' -∗ container (update x')) X86.Entails.rfl))

theorem CxxFocus.close_self {C T : Type}
    {container : C → X86.SepProp} {elemRep : BitVec 64 → T → X86.SepProp}
    {ptr : BitVec 64} {x : T} {update : T → C} :
    CxxFocus container elemRep ptr x update ⊢ container (update x) :=
  CxxFocus.close

theorem CxxFocus.reaches_update {C T : Type}
    {cfg : RunCfg} {pc : BitVec 64} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    {container : C → X86.SepProp} {elemRep : BitVec 64 → T → X86.SepProp}
    {ptr : BitVec 64} {c : C} {x x' : T} {update : T → C}
    (hacc : container c ⊢ CxxFocus container elemRep ptr x update)
    (hbody : X86.Reaches cfg pc (elemRep ptr x ∗ F)
      (fun pc' => elemRep ptr x' ∗
        ((container (update x') -∗ post pc') ∨ₛ
          ⌜False⌝)))
    (hfin : ∀ pc', (elemRep ptr x' ∗ (∀ₛ y : T, elemRep ptr y -∗ container (update y)) ∗
        ((container (update x') -∗ post pc') ∨ₛ ⌜False⌝)) ⊢ post pc') :
    X86.Reaches cfg pc (container c ∗ F) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hacc) ?_
  unfold CxxFocus
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => X86.Entails.trans (by sep_perm) (hfin pc'))
    (X86.Reaches.frame (∀ₛ y : T, elemRep ptr y -∗ container (update y)) hbody)

theorem CxxFocus.reaches_read {C T : Type}
    {cfg : RunCfg} {pc : BitVec 64} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    {container : C → X86.SepProp} {elemRep : BitVec 64 → T → X86.SepProp}
    {ptr : BitVec 64} {c : C} {x : T} {update : T → C}
    (hacc : container c ⊢ CxxFocus container elemRep ptr x update)
    (hid : update x = c)
    (hbody : X86.Reaches cfg pc (elemRep ptr x ∗ F)
      (fun pc' => elemRep ptr x ∗ (container c -∗ post pc'))) :
    X86.Reaches cfg pc (container c ∗ F) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hacc) ?_
  unfold CxxFocus
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (∀ₛ y : T, elemRep ptr y -∗ container (update y)) hbody)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((elemRep ptr x ∗ (∀ₛ y : T, elemRep ptr y -∗ container (update y))) ∗
          (container c -∗ post pc'))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ CxxFocus.close) ?_
  rw [hid]
  exact X86.Entails.trans (by sep_perm)
    (X86.sepImp_elim (P := container c -∗ post pc') X86.Entails.rfl)

theorem CxxFocus2.intro {C T₁ T₂ : Type} {P R : X86.SepProp}
    {container : C → X86.SepProp}
    {rep₁ : BitVec 64 → T₁ → X86.SepProp} {rep₂ : BitVec 64 → T₂ → X86.SepProp}
    {p₁ p₂ : BitVec 64} {x₁ : T₁} {x₂ : T₂} {update : T₁ → T₂ → C}
    (hsplit : P ⊢ (rep₁ p₁ x₁ ∗ rep₂ p₂ x₂ ∗ R))
    (hclose : ∀ x₁' x₂', (rep₁ p₁ x₁' ∗ rep₂ p₂ x₂' ∗ R) ⊢ container (update x₁' x₂')) :
    P ⊢ CxxFocus2 container rep₁ rep₂ p₁ p₂ x₁ x₂ update := by
  unfold CxxFocus2
  refine X86.Entails.trans hsplit (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.sepForall_intro fun x₁' => X86.sepForall_intro fun x₂' => X86.sepImp_intro ?_
  exact X86.Entails.trans (by sep_perm) (hclose x₁' x₂')

theorem CxxFocus2.close {C T₁ T₂ : Type}
    {container : C → X86.SepProp}
    {rep₁ : BitVec 64 → T₁ → X86.SepProp} {rep₂ : BitVec 64 → T₂ → X86.SepProp}
    {p₁ p₂ : BitVec 64} {x₁' : T₁} {x₂' : T₂} {update : T₁ → T₂ → C} :
    (rep₁ p₁ x₁' ∗ rep₂ p₂ x₂' ∗
      (∀ₛ (y₁ : T₁) (y₂ : T₂), (rep₁ p₁ y₁ ∗ rep₂ p₂ y₂) -∗ container (update y₁ y₂))) ⊢
      container (update x₁' x₂') := by
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepForall_elim _ x₁') (X86.sepForall_elim _ x₂')))) ?_
  exact X86.Entails.trans (by sep_perm)
    (X86.sepImp_elim (P := (rep₁ p₁ x₁' ∗ rep₂ p₂ x₂') -∗ container (update x₁' x₂')) X86.Entails.rfl)

/-! ## 2. Contiguous Element Arrays (`CxxElemsAt`) -/

private theorem bv64_add_stride (p : BitVec 64) (s m n : Nat) :
    p + BitVec.ofNat 64 (m * s) + BitVec.ofNat 64 (n * s) =
      p + BitVec.ofNat 64 ((m + n) * s) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul]

/-- Contiguous array of elements `[x₀, ..., xₙ₋₁]` starting at `base` with stride `elemSize`. -/
@[expose] def CxxElemsAt {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) : List T → X86.SepProp
  | [] => X86.emp
  | x :: xs =>
      elemRep base x ∗ CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 elemSize) xs

theorem cxxElemsAt_append {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs ys : List T) :
    CxxElemsAt elemSize elemRep base (xs ++ ys) =
      (CxxElemsAt elemSize elemRep base xs ∗
        CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 (xs.length * elemSize)) ys) := by
  induction xs generalizing base with
  | nil => simp [CxxElemsAt]
  | cons x rest ih =>
    simp only [List.cons_append, CxxElemsAt, List.length_cons]
    rw [ih (base + BitVec.ofNat 64 elemSize)]
    have haddr : base + BitVec.ofNat 64 elemSize + BitVec.ofNat 64 (rest.length * elemSize) =
        base + BitVec.ofNat 64 ((rest.length + 1) * elemSize) := by
      have h := bv64_add_stride base elemSize 1 rest.length
      simpa [Nat.one_mul, Nat.add_comm] using h
    rw [haddr]; sep_perm

theorem cxxElemsAt_snoc {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs : List T) (x : T) :
    CxxElemsAt elemSize elemRep base (xs ++ [x]) =
      (CxxElemsAt elemSize elemRep base xs ∗
        elemRep (base + BitVec.ofNat 64 (xs.length * elemSize)) x) := by
  rw [cxxElemsAt_append]; simp [CxxElemsAt]

theorem cxxElemsAt_mono {T : Type} {elemSize : Nat}
    {r1 r2 : BitVec 64 → T → X86.SepProp} (h : ∀ p x, r1 p x ⊢ r2 p x)
    (base : BitVec 64) (xs : List T) :
    CxxElemsAt elemSize r1 base xs ⊢ CxxElemsAt elemSize r2 base xs := by
  induction xs generalizing base with
  | nil => exact X86.Entails.rfl
  | cons x rest ih =>
    exact X86.sepConj_mono (h base x) (ih (base + BitVec.ofNat 64 elemSize))

theorem cxxElemsAt_to_ptsToUninit {T : Type} {elemSize : Nat}
    {elemRep : BitVec 64 → T → X86.SepProp}
    (huninit : ∀ p x, elemRep p x ⊢ |==> X86.ptsToUninit p elemSize)
    (base : BitVec 64) (xs : List T) (h64 : xs.length * elemSize ≤ 2 ^ 64) :
    CxxElemsAt elemSize elemRep base xs ⊢ |==> X86.ptsToUninit base (xs.length * elemSize) := by
  induction xs generalizing base with
  | nil => simp [CxxElemsAt]; exact X86.bupd_intro X86.emp
  | cons x rest ih =>
    simp only [CxxElemsAt, List.length_cons] at *
    have hmul : (rest.length + 1) * elemSize = elemSize + rest.length * elemSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]
    refine X86.Entails.trans (X86.sepConj_mono (huninit base x) (ih _ (by omega))) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
    rw [← X86.ptsToUninit_add (by omega)]
    exact X86.Entails.rfl

theorem cxxElemsAt_lookup_acc {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs : List T) {i : Nat} (hi : i < xs.length) :
    CxxElemsAt elemSize elemRep base xs ⊢
      CxxFocus (CxxElemsAt elemSize elemRep base) elemRep
        (base + BitVec.ofNat 64 (i * elemSize)) (xs[i]'hi) (fun x' => xs.set i x') := by
  have hsplit : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by simp
  have htake : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  refine CxxFocus.intro
    (R := CxxElemsAt elemSize elemRep base (xs.take i) ∗
      CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 ((i + 1) * elemSize)) (xs.drop (i + 1)))
    ?_ (fun x' => ?_)
  · conv => lhs; rw [hsplit]
    rw [cxxElemsAt_append, cxxElemsAt_snoc, htake]
    have hlen : (xs.take i ++ [xs[i]'hi]).length = i + 1 := by simp; omega
    rw [hlen]; sep_perm
  · have hset : xs.set i x' = xs.take i ++ [x'] ++ xs.drop (i + 1) := by
      simp [List.set_eq_take_append_cons_drop, hi, List.append_assoc]
    rw [hset, cxxElemsAt_append, cxxElemsAt_snoc, htake]
    have hlen : (xs.take i ++ [x']).length = i + 1 := by simp [htake]
    rw [hlen]; sep_perm

/-! ## 3. Template Callback Contracts (`FnSpecAt`-Based) -/

/-- Destructor callback contract for element type `T` under `ProofLib.X86.ABI.FnSpecAt`. -/
structure CxxDtorContract {T : Type} (cfg : RunCfg) (ctx : X86.SepProp) (addr : BitVec 64)
    (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp) (pool : X86.SepProp)
    (stackNeed : Nat) : Prop where
  ok : ∀ (ptr : BitVec 64) (x : T),
    FnSpecAt cfg addr ctx
      { cc := mkX86Cc [.gpr .rdi] [] [.int .w64] []
        stackNeed := stackNeed
        spec :=
          { cc := ccSysv6
            pre := fun args => ⌜args = [.int .w64 ptr]⌝ ∗ elemRep ptr x ∗ pool
            post := fun _ _ => X86.ptsToUninit ptr elemSize ∗ pool } }

/-- Three-way / strict-weak comparator contract `bool cmp(const T*, const T*)`. -/
structure CxxCompareContract {T : Type} (cfg : RunCfg) (ctx : X86.SepProp) (addr : BitVec 64)
    (elemRep : BitVec 64 → Dfrac → T → X86.SepProp) (lt : T → T → Bool)
    (stackNeed : Nat) : Prop where
  ok : ∀ (p1 p2 : BitVec 64) (q1 q2 : Dfrac) (x1 x2 : T),
    FnSpecAt cfg addr ctx
      { cc := mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]
        stackNeed := stackNeed
        spec :=
          { cc := ccSysv6
            pre := fun args => ⌜args = [.int .w64 p1, .int .w64 p2]⌝ ∗
              elemRep p1 q1 x1 ∗ elemRep p2 q2 x2
            post := fun _ rets =>
              ⌜rets = [.int .w64 (if lt x1 x2 then 1#64 else 0#64)]⌝ ∗
              elemRep p1 q1 x1 ∗ elemRep p2 q2 x2 } }

/-- Equality predicate contract `bool eq(const T*, const T*)`. -/
structure CxxEqContract {T : Type} (cfg : RunCfg) (ctx : X86.SepProp) (addr : BitVec 64)
    (elemRep : BitVec 64 → Dfrac → T → X86.SepProp) (eq : T → T → Bool)
    (stackNeed : Nat) : Prop where
  ok : ∀ (p1 p2 : BitVec 64) (q1 q2 : Dfrac) (x1 x2 : T),
    FnSpecAt cfg addr ctx
      { cc := mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]
        stackNeed := stackNeed
        spec :=
          { cc := ccSysv6
            pre := fun args => ⌜args = [.int .w64 p1, .int .w64 p2]⌝ ∗
              elemRep p1 q1 x1 ∗ elemRep p2 q2 x2
            post := fun _ rets =>
              ⌜rets = [.int .w64 (if eq x1 x2 then 1#64 else 0#64)]⌝ ∗
              elemRep p1 q1 x1 ∗ elemRep p2 q2 x2 } }

/-- Hash callback contract `size_t hash(const T*)`. -/
structure CxxHashContract {T : Type} (cfg : RunCfg) (ctx : X86.SepProp) (addr : BitVec 64)
    (elemRep : BitVec 64 → Dfrac → T → X86.SepProp) (hashFn : T → BitVec 64)
    (stackNeed : Nat) : Prop where
  ok : ∀ (p : BitVec 64) (q : Dfrac) (x : T),
    FnSpecAt cfg addr ctx
      { cc := mkX86Cc [.gpr .rdi] [.gpr .rax] [.int .w64] [.int .w64]
        stackNeed := stackNeed
        spec :=
          { cc := ccSysv6
            pre := fun args => ⌜args = [.int .w64 p]⌝ ∗ elemRep p q x
            post := fun _ rets => ⌜rets = [.int .w64 (hashFn x)]⌝ ∗ elemRep p q x } }

/-! ## 4. Parametric Container Predicates (`std::span`, `string_view`, `vector`, `unique_ptr`, `shared_ptr`) -/

/-- `std::span<T>` (16 bytes: `{ dataPtr, len }`) owning/borrowing `xs` via `elemRep`. -/
@[expose] def CxxSpanAt {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (spanPtr dataPtr : BitVec 64) (dq : Dfrac) (xs : List T) : X86.SepProp :=
  X86.ptsToU64 spanPtr dq dataPtr ∗
  X86.ptsToU64 (spanPtr + 8#64) dq (BitVec.ofNat 64 xs.length) ∗
  CxxElemsAt elemSize elemRep dataPtr xs

/-- `std::string_view` (16 bytes: `{ dataPtr, len }`) viewing bytes `bs`. -/
@[expose] def CxxStringViewAt (svPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : X86.SepProp :=
  X86.ptsToU64 svPtr dq dataPtr ∗
  X86.ptsToU64 (svPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
  X86.ptsTo dataPtr dq bs

/-- 24-byte `std::vector<T>` (`{ __begin_, __end_, __cap_ }`) with explicit buffer pointer and capacity. -/
@[expose] def CxxVecAtPtr {T : Type} (block : BitVec 64 → Nat → X86.SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (vecPtr dataPtr : BitVec 64) (cap : Nat) (xs : List T) : X86.SepProp :=
  ⌜xs.length ≤ cap ∧ cap * elemSize ≤ X86.X86_USER_VA_LIMIT.toNat ∧
    (cap = 0 → dataPtr = 0#64) ∧
    (0 < cap → dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap * elemSize ≤ X86.X86_USER_VA_LIMIT.toNat)⌝ ∗
  X86.ptsToU64 vecPtr .full dataPtr ∗
  X86.ptsToU64 (vecPtr + 8#64) .full (dataPtr + BitVec.ofNat 64 (xs.length * elemSize)) ∗
  X86.ptsToU64 (vecPtr + 16#64) .full (dataPtr + BitVec.ofNat 64 (cap * elemSize)) ∗
  CxxElemsAt elemSize elemRep dataPtr xs ∗
  X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (xs.length * elemSize))
    ((cap - xs.length) * elemSize) ∗
  (if cap = 0 then X86.emp else block dataPtr (cap * elemSize))

/-- Existential `std::vector<T>` hiding buffer pointer and capacity. -/
@[expose] def CxxVecAt {T : Type} (block : BitVec 64 → Nat → X86.SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (vecPtr : BitVec 64) (xs : List T) : X86.SepProp :=
  ∃ₛ (dataPtr : BitVec 64) (cap : Nat), CxxVecAtPtr block elemSize elemRep vecPtr dataPtr cap xs

theorem cxxVecAt_empty {T : Type} {block : BitVec 64 → Nat → X86.SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → X86.SepProp} {vecPtr : BitVec 64} :
    (X86.ptsToU64 vecPtr .full 0#64 ∗ X86.ptsToU64 (vecPtr + 8#64) .full 0#64 ∗
      X86.ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢
      CxxVecAt block elemSize elemRep vecPtr [] := by
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
  unfold CxxVecAtPtr CxxElemsAt
  simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, X86.ptsToUninit_zero, ↓reduceIte,
    BitVec.add_zero]
  refine X86.pure_sepConj_intro_left ⟨Nat.zero_le _, Nat.zero_le _, fun _ => trivial, fun h => by omega⟩ ?_
  sep_perm

theorem cxxVecAtPtr_lookup_acc {T : Type} {block : BitVec 64 → Nat → X86.SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → X86.SepProp}
    {vecPtr dataPtr : BitVec 64} {cap : Nat} {xs : List T} {i : Nat} (hi : i < xs.length) :
    CxxVecAtPtr block elemSize elemRep vecPtr dataPtr cap xs ⊢
      CxxFocus (CxxVecAtPtr block elemSize elemRep vecPtr dataPtr cap) elemRep
        (dataPtr + BitVec.ofNat 64 (i * elemSize)) (xs[i]'hi) (fun x' => xs.set i x') := by
  have hacc := cxxElemsAt_lookup_acc elemSize elemRep dataPtr xs hi
  refine CxxFocus.intro
    (R := ⌜xs.length ≤ cap ∧ cap * elemSize ≤ X86.X86_USER_VA_LIMIT.toNat ∧
            (cap = 0 → dataPtr = 0#64) ∧
            (0 < cap → dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap * elemSize ≤ X86.X86_USER_VA_LIMIT.toNat)⌝ ∗
          X86.ptsToU64 vecPtr .full dataPtr ∗
          X86.ptsToU64 (vecPtr + 8#64) .full (dataPtr + BitVec.ofNat 64 (xs.length * elemSize)) ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (dataPtr + BitVec.ofNat 64 (cap * elemSize)) ∗
          X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (xs.length * elemSize)) ((cap - xs.length) * elemSize) ∗
          (if cap = 0 then X86.emp else block dataPtr (cap * elemSize)) ∗
          (∀ₛ y : T, elemRep (dataPtr + BitVec.ofNat 64 (i * elemSize)) y -∗
            CxxElemsAt elemSize elemRep dataPtr (xs.set i y)))
    ?_ (fun x' => ?_)
  · unfold CxxVecAtPtr
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (CxxElemsAt elemSize elemRep dataPtr xs ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hacc) ?_
    unfold CxxFocus; sep_perm
  · unfold CxxVecAtPtr
    have hlen : (xs.set i x').length = xs.length := List.length_set
    rw [hlen]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((elemRep (dataPtr + BitVec.ofNat 64 (i * elemSize)) x' ∗
              (∀ₛ y : T, elemRep (dataPtr + BitVec.ofNat 64 (i * elemSize)) y -∗
                CxxElemsAt elemSize elemRep dataPtr (xs.set i y))) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ CxxFocus.close) ?_
    sep_perm

/-- `std::unique_ptr<T>` (8 bytes: `{ ptr }`, null when `none`). -/
@[expose] def CxxUniquePtrAt {T : Type} (block : BitVec 64 → Nat → X86.SepProp)
    (objSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (upPtr : BitVec 64) : Option T → X86.SepProp
  | none => X86.ptsToU64 upPtr .full 0#64
  | some x =>
      ∃ₛ p : BitVec 64, ⌜p ≠ 0#64⌝ ∗ X86.ptsToU64 upPtr .full p ∗ elemRep p x ∗ block p objSize

/-- 24-byte LLVM `libc++` `__shared_weak_count` control block header:
    `[ctrl + 0] = vptr`, `[ctrl + 8] = shared_owners` (`-1` = 0 owners, `n` = `n + 1` owners),
    `[ctrl + 16] = weak_owners` (`-1` = 0 weak/implicit-strong refs, `w` = `w + 1`). -/
@[expose] def CxxSharedWeakCountAt (ctrlPtr vptr sharedOwners weakOwners : BitVec 64) :
    X86.SepProp :=
  X86.ptsToU64 ctrlPtr .full vptr ∗
  X86.ptsToU64 (ctrlPtr + 8#64) .full sharedOwners ∗
  X86.ptsToU64 (ctrlPtr + 16#64) .full weakOwners

/-- 16-byte `std::shared_ptr<T>` (`{ __ptr_, __cntrl_ }`) paired with control-block and payload. -/
@[expose] def CxxSharedPtrAt {T : Type} (elemRep : BitVec 64 → Dfrac → T → X86.SepProp)
    (spPtr objPtr ctrlPtr : BitVec 64) (dq : Dfrac) (x : T) : X86.SepProp :=
  X86.ptsToU64 spPtr .full objPtr ∗
  X86.ptsToU64 (spPtr + 8#64) .full ctrlPtr ∗
  elemRep objPtr dq x

/-- Pointer-range iterator view splitting `[base, base + n * elemSize)` at index `i`. -/
@[expose] def CxxPtrIterAt {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs : List T) (i : Nat) : X86.SepProp :=
  ⌜i ≤ xs.length⌝ ∗
  CxxElemsAt elemSize elemRep base (xs.take i) ∗
  CxxElemsAt elemSize elemRep (base + BitVec.ofNat 64 (i * elemSize)) (xs.drop i)

theorem cxxPtrIterAt_of_elems {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs : List T) :
    CxxElemsAt elemSize elemRep base xs ⊢ CxxPtrIterAt elemSize elemRep base xs 0 := by
  unfold CxxPtrIterAt
  simp only [List.take_zero, CxxElemsAt, Nat.zero_mul, BitVec.add_zero, List.drop_zero]
  exact X86.pure_sepConj_intro_left (Nat.zero_le _) (by sep_perm)

theorem cxxPtrIterAt_to_elems {T : Type} (elemSize : Nat) (elemRep : BitVec 64 → T → X86.SepProp)
    (base : BitVec 64) (xs : List T) (i : Nat) :
    CxxPtrIterAt elemSize elemRep base xs i ⊢ CxxElemsAt elemSize elemRep base xs := by
  unfold CxxPtrIterAt
  refine X86.pure_sepConj_elim_left fun hi => ?_
  have htake : (xs.take i).length = i := List.length_take_of_le hi
  conv => rhs; rw [← List.take_append_drop i xs]
  rw [cxxElemsAt_append, htake]
  exact X86.Entails.rfl

end VerifiedLibraries.LibcxxX86

end
