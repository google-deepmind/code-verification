/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
import ProofLib.Arm64.IPM

/-!
# Shared Representation & `CallSpec` Contracts for `libc++` 64-Byte 3-`shared_ptr` Stable Sort

Defines the generic 64-byte movable element representation (`Movable64Sp3Val`, `Movable64Sp3At`,
`Movable64Sp3MovedAt`, `Movable64Sp3Array`, `Movable64Sp3MovedArray`) for a 64-byte C++ struct
carrying three 16-byte `std::shared_ptr` `(ptr, ctrl)` pairs at offsets `+0/+8`, `+24/+32`, and
`+40/+48`, an 8-byte scalar word at `+16`, a 4-byte scalar word at `+56`, and 4-byte tail padding
at `+60..+64`, together with:

- Array framing, splitting, focusing, and uninitialized-buffer reclaim lemmas.
- Abstract comparator contract (`movable64Sp3CmpSpec`, `movable64Sp3CmpV4Spec`).
- All 5 placement-generic `CallSpec` contracts for LLVM `libc++` `<__algorithm/stable_sort.h>`
  and `<__algorithm/inplace_merge.h>`:
  - `stdIterSwapMov64Sp3Spec` / `stdIterSwapMov64Sp3SelfSpec` (`std::_IterOps::iter_swap`)
  - `stdDestructNMov64Sp3Spec` (`std::unique_ptr<T, std::__destruct_n&>::~unique_ptr`)
  - `stdInplaceMergeMov64Sp3Spec` (`std::__1::__inplace_merge`)
  - `stdStableSortMoveMov64Sp3Spec` (`std::__1::__stable_sort_move`)
  - `stdStableSortMov64Sp3Spec` (`std::__1::__stable_sort`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Runtime.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort

/-! ## 1. 64-Byte 3-`shared_ptr` Movable Element Model -/

/-- Pure value model of a 64-byte movable C++ struct with three `std::shared_ptr` `(ptr, ctrl)`
    pairs at `+0/+8` (`p0, c0`), `+24/+32` (`p3, c3`), and `+40/+48` (`p5, c5`), an 8-byte
    scalar word `w2` at `+16`, a 4-byte scalar word `w7` at `+56`, and 4-byte tail padding at
    `+60..+64`. -/
public structure Movable64Sp3Val where
  p0 : BitVec 64
  c0 : BitVec 64
  w2 : BitVec 64
  p3 : BitVec 64
  c3 : BitVec 64
  p5 : BitVec 64
  c5 : BitVec 64
  w7 : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- A moved-from `Movable64Sp3Val` has all three `shared_ptr` control blocks nulled (`0#64`),
    so subsequent move-assignments or destructors execute zero atomic refcount operations. -/
@[expose] public def Movable64Sp3Val.isMovedFrom (e : Movable64Sp3Val) : Prop :=
  e.c0 = 0#64 ∧ e.c3 = 0#64 ∧ e.c5 = 0#64

/-- Result of move-constructing out of `e`: all three `shared_ptr` pairs zeroed, scalars kept. -/
@[expose] public def Movable64Sp3Val.movedFrom (e : Movable64Sp3Val) : Movable64Sp3Val :=
  { e with p0 := 0#64, c0 := 0#64, p3 := 0#64, c3 := 0#64, p5 := 0#64, c5 := 0#64 }

public theorem mov64Sp3Val_movedFrom_isMovedFrom (e : Movable64Sp3Val) :
    e.movedFrom.isMovedFrom :=
  ⟨rfl, rfl, rfl⟩

/-- Ownership of a single 64-byte `Movable64Sp3` slot at `p` with 4-byte uninitialized tail
    padding at `[p + 60, p + 64)`. -/
@[expose] public def Movable64Sp3At (p : BitVec 64) (e : Movable64Sp3Val) : SepProp :=
  ptsToU64 p .full e.p0 ∗
  ptsToU64 (p + 8#64) .full e.c0 ∗
  ptsToU64 (p + 16#64) .full e.w2 ∗
  ptsToU64 (p + 24#64) .full e.p3 ∗
  ptsToU64 (p + 32#64) .full e.c3 ∗
  ptsToU64 (p + 40#64) .full e.p5 ∗
  ptsToU64 (p + 48#64) .full e.c5 ∗
  ptsToU32 (p + 56#64) .full e.w7 ∗
  ptsToUninit (p + 60#64) 4

/-- Ownership of a single moved-from `Movable64Sp3` slot at `p`. -/
@[expose] public def Movable64Sp3MovedAt (p : BitVec 64) : SepProp :=
  ∃ₛ e : Movable64Sp3Val, ⌜e.isMovedFrom⌝ ∗ Movable64Sp3At p e

/-- Ownership of a contiguous array of `Movable64Sp3` slots (`64`-byte stride) at `base`. -/
@[expose] public def Movable64Sp3Array (base : BitVec 64) : List Movable64Sp3Val → SepProp
  | [] => emp
  | e :: rest => Movable64Sp3At base e ∗ Movable64Sp3Array (base + 64#64) rest

/-- Ownership of `n` contiguous moved-from `Movable64Sp3` slots (`64`-byte stride) at `base`. -/
@[expose] public def Movable64Sp3MovedArray (base : BitVec 64) (n : Nat) : SepProp :=
  ∃ₛ ms : List Movable64Sp3Val,
    ⌜ms.length = n ∧ ∀ e ∈ ms, e.isMovedFrom⌝ ∗
    Movable64Sp3Array base ms

/-! ## 2. Framing, Splitting, Focusing, & Uninit-Reclaim Lemmas -/

private theorem bv64_add_ofNat_eq (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, h]

private theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) := by
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (bupd_frame_r C (|==> D)) ?_
  rw [← bupd_trans (C ∗ D)]
  exact bupd_mono (AtomSep.bupd_frame_l C D)

public theorem mov64Sp3At_to_uninit (p : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3At p e ⊢ |==> ptsToUninit p 64 := by
  unfold Movable64Sp3At ptsToU64 ptsToU32
  have h0 : ptsTo p .full (leBytes64 e.p0) ⊢ |==> ptsToUninit p 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full p (leBytes64 e.p0)
  have h1 : ptsTo (p + 8#64) .full (leBytes64 e.c0) ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 e.c0)
  have h2 : ptsTo (p + 16#64) .full (leBytes64 e.w2) ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 e.w2)
  have h3 : ptsTo (p + 24#64) .full (leBytes64 e.p3) ⊢ |==> ptsToUninit (p + 24#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 24#64) (leBytes64 e.p3)
  have h4 : ptsTo (p + 32#64) .full (leBytes64 e.c3) ⊢ |==> ptsToUninit (p + 32#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 32#64) (leBytes64 e.c3)
  have h5 : ptsTo (p + 40#64) .full (leBytes64 e.p5) ⊢ |==> ptsToUninit (p + 40#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 40#64) (leBytes64 e.p5)
  have h6 : ptsTo (p + 48#64) .full (leBytes64 e.c5) ⊢ |==> ptsToUninit (p + 48#64) 8 := by
    simpa [leBytes64] using ptsTo_uninit_of_full (p + 48#64) (leBytes64 e.c5)
  have h7 : ptsTo (p + 56#64) .full (leBytes32 e.w7) ⊢ |==> ptsToUninit (p + 56#64) 4 := by
    simpa [leBytes32] using ptsTo_uninit_of_full (p + 56#64) (leBytes32 e.w7)
  have h8 : ptsToUninit (p + 60#64) 4 ⊢ |==> ptsToUninit (p + 60#64) 4 := bupd_intro _
  have hj :
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 4 ∗ ptsToUninit (p + 60#64) 4) =
      ptsToUninit p 64 := by
    rw [← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 8) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 24) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 32) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 40) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 48) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := p) (m := 56) (n := 4) (by omega),
        ← ptsToUninit_add (addr := p) (m := 60) (n := 4) (by omega)]
  have hall := bupd_pair h0 (bupd_pair h1 (bupd_pair h2 (bupd_pair h3
    (bupd_pair h4 (bupd_pair h5 (bupd_pair h6 (bupd_pair h7 h8)))))))
  rw [hj] at hall; exact hall

public theorem mov64Sp3MovedAt_of_at (p : BitVec 64) (e : Movable64Sp3Val) (hm : e.isMovedFrom) :
    Movable64Sp3At p e ⊢ Movable64Sp3MovedAt p := by
  unfold Movable64Sp3MovedAt
  ipm enter as [he]
  ipm goal exists e
  ipm goal split
  · exact hm
  · ipm goal exact he

public theorem mov64Sp3MovedAt_to_uninit (p : BitVec 64) :
    Movable64Sp3MovedAt p ⊢ |==> ptsToUninit p 64 := by
  unfold Movable64Sp3MovedAt
  ipm enter as [⟨pure e, pure _, he⟩]
  ipm update hu consuming he by (mov64Sp3At_to_uninit p e)
  ipm update intro; ipm goal exact hu

public theorem mov64Sp3Array_nil (base : BitVec 64) :
    Movable64Sp3Array base [] = emp := rfl

public theorem mov64Sp3Array_cons (base : BitVec 64) (e : Movable64Sp3Val)
    (rest : List Movable64Sp3Val) :
    Movable64Sp3Array base (e :: rest) =
      (Movable64Sp3At base e ∗ Movable64Sp3Array (base + 64#64) rest) := rfl

public theorem mov64Sp3Array_singleton (base : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3Array base [e] = Movable64Sp3At base e := by
  simp [Movable64Sp3Array, sepConj_emp]

public theorem mov64Sp3Array_append (base : BitVec 64) (xs ys : List Movable64Sp3Val) :
    Movable64Sp3Array base (xs ++ ys) =
      (Movable64Sp3Array base xs ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil => simp [Movable64Sp3Array, emp_sepConj]
  | cons x xs ih =>
    simp only [List.cons_append, Movable64Sp3Array, List.length_cons, sepConj_assoc]
    rw [ih (base + 64#64), bv64_add_ofNat_eq base 64 (64 * xs.length) (64 * (xs.length + 1)) (by omega)]

public theorem mov64Sp3Array_snoc (base : BitVec 64) (xs : List Movable64Sp3Val)
    (e : Movable64Sp3Val) :
    Movable64Sp3Array base (xs ++ [e]) =
      (Movable64Sp3Array base xs ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * xs.length)) e) := by
  rw [mov64Sp3Array_append, mov64Sp3Array_singleton]

public theorem mov64Sp3Array_split_at (base : BitVec 64) (xs : List Movable64Sp3Val)
    (k : Nat) (hk : k ≤ xs.length) :
    Movable64Sp3Array base xs =
      (Movable64Sp3Array base (xs.take k) ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * k)) (xs.drop k)) := by
  have happ := mov64Sp3Array_append base (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at happ
  exact happ

public theorem mov64Sp3Array_split3 (base : BitVec 64) (xs : List Movable64Sp3Val)
    (k : Nat) (hk : k < xs.length) :
    Movable64Sp3Array base xs =
      (Movable64Sp3Array base (xs.take k) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * k)) (xs[k]'hk) ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (k + 1))) (xs.drop (k + 1))) := by
  rw [mov64Sp3Array_split_at base xs k (Nat.le_of_lt hk),
      List.drop_eq_getElem_cons hk, mov64Sp3Array_cons,
      bv64_add_ofNat_eq base (64 * k) 64 (64 * (k + 1)) (by omega)]

public theorem mov64Sp3Array_unsplit3 (base : BitVec 64) (xs : List Movable64Sp3Val)
    (k : Nat) (hk : k < xs.length) (v : Movable64Sp3Val) :
    (Movable64Sp3Array base (xs.take k) ∗
     Movable64Sp3At (base + BitVec.ofNat 64 (64 * k)) v ∗
     Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (k + 1))) (xs.drop (k + 1))) =
      Movable64Sp3Array base (xs.set k v) := by
  have hset : xs.set k v = xs.take k ++ v :: xs.drop (k + 1) := by
    refine List.ext_getElem (by simp; omega) fun idx h1 _ => ?_
    have hidx : idx < xs.length := by simpa using h1
    by_cases heq : idx = k
    · subst heq
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      simp [Nat.min_eq_left (Nat.le_of_lt hk)]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      by_cases hlt : idx < k
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        have h0 : idx - (xs.take k).length = (idx - (k + 1)) + 1 := by simp; omega
        simp only [h0, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  rw [hset, mov64Sp3Array_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
      mov64Sp3Array_cons, bv64_add_ofNat_eq base (64 * k) 64 (64 * (k + 1)) (by omega)]

public theorem mov64Sp3Array_focus_elem (base : BitVec 64) (xs : List Movable64Sp3Val)
    (i : Nat) (hi : i < xs.length) :
    Movable64Sp3Array base xs ⊢
      Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) ∗
      (∀ₛ v : Movable64Sp3Val,
        Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) v -∗
          Movable64Sp3Array base (xs.set i v)) := by
  rw [mov64Sp3Array_split3 base xs i hi]
  ipm enter as [hPre, hCur, hPost]
  ipm frame [hCur]
  ipm intro pure v, hNew
  rw [← mov64Sp3Array_unsplit3 base xs i hi v]
  ipm frame!

public theorem mov64Sp3Array_focus_two (base : BitVec 64) (xs : List Movable64Sp3Val)
    {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    Movable64Sp3Array base xs ⊢
      Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'(Nat.lt_trans hij hj)) ∗
      Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) (xs[j]'hj) ∗
      (∀ₛ vi vj : Movable64Sp3Val,
        Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) vi ∗
        Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) vj -∗
          Movable64Sp3Array base ((xs.set i vi).set j vj)) := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have hj' : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have haJ : base + BitVec.ofNat 64 (64 * (i + 1)) + BitVec.ofNat 64 (64 * (j - (i + 1))) =
      base + BitVec.ofNat 64 (64 * j) :=
    bv64_add_ofNat_eq base (64 * (i + 1)) (64 * (j - (i + 1))) (64 * j) (by omega)
  have hSplit :
      Movable64Sp3Array base xs =
        (Movable64Sp3Array base (xs.take i) ∗
         Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) ∗
         Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
         Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) (xs[j]'hj) ∗
         Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1)) +
           BitVec.ofNat 64 (64 * (j - (i + 1) + 1))) ((xs.drop (i + 1)).drop (j - (i + 1) + 1))) := by
    rw [mov64Sp3Array_split3 base xs i hi,
        mov64Sp3Array_split3 (base + BitVec.ofNat 64 (64 * (i + 1))) (xs.drop (i + 1)) (j - (i + 1)) hj',
        haJ]
    have helem : (xs.drop (i + 1))[j - (i + 1)]'hj' = xs[j]'hj := by
      simp only [List.getElem_drop]; congr 1; omega
    rw [helem]
  rw [hSplit]
  ipm enter as [hPre, hI, hMid, hJ, hPost]
  ipm frame [hI, hJ]
  ipm intro pure vi, pure vj, [hVi, hVj]
  have hSfx :
      (Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * j)) vj ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1)) +
         BitVec.ofNat 64 (64 * (j - (i + 1) + 1))) ((xs.drop (i + 1)).drop (j - (i + 1) + 1))) =
      Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).set (j - (i + 1)) vj) := by
    rw [← haJ, mov64Sp3Array_unsplit3 (hk := hj')]
  have hList : (xs.set i vi).set j vj = xs.take i ++ vi :: (xs.drop (i + 1)).set (j - (i + 1)) vj := by
    refine List.ext_getElem (by simp; omega) fun k hk1 _ => ?_
    have hk : k < xs.length := by simpa using hk1
    by_cases hkj : k = j
    · cases hkj
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      have h0 : j - (xs.take i).length = (j - (i + 1)) + 1 := by simp; omega
      simp only [h0, List.getElem_cons_succ, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · cases hki
        rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hi)]
      · rw [List.getElem_set_ne (Ne.symm hki)]
        by_cases hlt : k < i
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have h0 : k - (xs.take i).length = (k - (i + 1)) + 1 := by simp; omega
          simp only [h0, List.getElem_cons_succ]
          rw [List.getElem_set_ne (by omega), List.getElem_drop]; congr 1; omega
  have hRe :
      (Movable64Sp3Array base (xs.take i) ∗
       Movable64Sp3At (base + BitVec.ofNat 64 (64 * i)) vi ∗
       Movable64Sp3Array (base + BitVec.ofNat 64 (64 * (i + 1))) ((xs.drop (i + 1)).set (j - (i + 1)) vj)) =
      Movable64Sp3Array base ((xs.set i vi).set j vj) := by
    rw [hList, mov64Sp3Array_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
        mov64Sp3Array_cons, bv64_add_ofNat_eq base (64 * i) 64 (64 * (i + 1)) (by omega)]
  rw [← hRe, ← hSfx]
  ipm frame!

public theorem mov64Sp3Array_to_uninit (base : BitVec 64) (xs : List Movable64Sp3Val)
    (hfit : 64 * xs.length ≤ 2 ^ 64) :
    Movable64Sp3Array base xs ⊢ |==> ptsToUninit base (64 * xs.length) := by
  induction xs generalizing base with
  | nil =>
    simp only [Movable64Sp3Array, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
    exact bupd_intro emp
  | cons x xs ih =>
    simp only [Movable64Sp3Array, List.length_cons] at hfit ⊢
    have hboth := bupd_pair (mov64Sp3At_to_uninit base x) (ih (base + 64#64) (by omega))
    have hmerge :
        ptsToUninit base 64 ∗ ptsToUninit (base + 64#64) (64 * xs.length) =
        ptsToUninit base (64 * (xs.length + 1)) := by
      have ha : base + 64#64 = base + BitVec.ofNat 64 64 := rfl
      rw [ha, ← ptsToUninit_add (addr := base) (m := 64) (n := 64 * xs.length) (by omega)]
      congr 1; omega
    rw [hmerge] at hboth; exact hboth

public theorem mov64Sp3MovedArray_zero (base : BitVec 64) :
    Movable64Sp3MovedArray base 0 = emp := by
  apply Entails.antisymm
  · unfold Movable64Sp3MovedArray
    ipm enter as [⟨pure ms, pure h, harr⟩]
    have hnil : ms = [] := List.eq_nil_of_length_eq_zero h.1
    subst hnil; ipm ctx clear [harr]; ipm frame
  · unfold Movable64Sp3MovedArray
    ipm enter
    ipm goal exists []
    ipm goal split
    · exact ⟨rfl, fun _ hm => by cases hm⟩
    · simp only [Movable64Sp3Array]; ipm frame

public theorem mov64Sp3MovedArray_succ (base : BitVec 64) (n : Nat) :
    Movable64Sp3MovedArray base (n + 1) =
      (Movable64Sp3MovedAt base ∗ Movable64Sp3MovedArray (base + 64#64) n) := by
  apply Entails.antisymm
  · unfold Movable64Sp3MovedArray Movable64Sp3MovedAt
    ipm enter as [⟨pure ms, pure h, harr⟩]
    rcases h with ⟨hlen, hmov⟩
    cases ms with
    | nil => simp at hlen
    | cons m rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      ipm have [hm, hrest] consuming harr by (Entails.of_eq (mov64Sp3Array_cons base m rest))
      ipm goal split left [hm]
      · ipm goal exists m; ipm goal split
        · exact hmov m (List.mem_cons_self ..)
        · ipm goal exact hm
      · ipm goal exists rest; ipm goal split
        · exact ⟨hlen, fun e he => hmov e (List.mem_cons_of_mem m he)⟩
        · ipm goal exact hrest
  · unfold Movable64Sp3MovedArray Movable64Sp3MovedAt
    ipm enter as [⟨pure m, pure hm, hslot⟩, ⟨pure ms, pure h, hrest⟩]
    rcases h with ⟨hlen, hmov⟩
    ipm goal exists (m :: ms)
    ipm goal split
    · refine ⟨by simp [hlen], fun e he => ?_⟩
      rcases List.mem_cons.mp he with hEq | he'
      · rw [hEq]; exact hm
      · exact hmov e he'
    · rw [mov64Sp3Array_cons]; ipm frame

public theorem mov64Sp3MovedArray_append (base : BitVec 64) (m n : Nat) :
    Movable64Sp3MovedArray base (m + n) =
      (Movable64Sp3MovedArray base m ∗
       Movable64Sp3MovedArray (base + BitVec.ofNat 64 (64 * m)) n) := by
  apply Entails.antisymm
  · unfold Movable64Sp3MovedArray
    ipm enter as [⟨pure ms, pure h, harr⟩]
    rcases h with ⟨hlen, hmov⟩
    ipm have [hL, hR] consuming harr by
      (Entails.of_eq (mov64Sp3Array_split_at base ms m (by omega)))
    ipm goal split left [hL]
    · ipm goal exists (ms.take m); ipm goal split
      · exact ⟨by simp [hlen], fun e he => hmov e (List.mem_of_mem_take he)⟩
      · ipm goal exact hL
    · ipm goal exists (ms.drop m); ipm goal split
      · exact ⟨by simp [hlen], fun e he => hmov e (List.mem_of_mem_drop he)⟩
      · ipm goal exact hR
  · unfold Movable64Sp3MovedArray
    ipm enter as [⟨pure xs, pure hx, hxs⟩, ⟨pure ys, pure hy, hys⟩]
    rcases hx with ⟨hxlen, hxmov⟩
    rcases hy with ⟨hylen, hymov⟩
    ipm goal exists (xs ++ ys)
    ipm goal split
    · refine ⟨by simp [hxlen, hylen], fun e he => ?_⟩
      rcases List.mem_append.mp he with he' | he'
      · exact hxmov e he'
      · exact hymov e he'
    · rw [mov64Sp3Array_append, hxlen]; ipm frame

public theorem mov64Sp3MovedArray_split_at (base : BitVec 64) (k n : Nat) (hkn : k ≤ n) :
    Movable64Sp3MovedArray base n =
      (Movable64Sp3MovedArray base k ∗
       Movable64Sp3MovedArray (base + BitVec.ofNat 64 (64 * k)) (n - k)) := by
  have h := mov64Sp3MovedArray_append base k (n - k)
  rwa [Nat.add_sub_cancel' hkn] at h

public theorem mov64Sp3MovedArray_to_uninit (base : BitVec 64) (n : Nat)
    (hfit : 64 * n ≤ 2 ^ 64) :
    Movable64Sp3MovedArray base n ⊢ |==> ptsToUninit base (64 * n) := by
  unfold Movable64Sp3MovedArray
  ipm enter as [⟨pure ms, pure hp, hraw⟩]
  rcases hp with ⟨rfl, _⟩
  ipm update hu consuming hraw by (mov64Sp3Array_to_uninit base ms hfit)
  ipm update intro; ipm goal exact hu

public theorem ptsToUninit_mov64Sp3_split_slot (p : BitVec 64) :
    ptsToUninit p 64 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16 ∗
       ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 4 ∗ ptsToUninit (p + 60#64) 4) := by
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ← ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 24) (n := 16) (by omega),
      ← ptsToUninit_add (addr := p) (m := 40) (n := 16) (by omega),
      ← ptsToUninit_add (addr := p) (m := 56) (n := 4) (by omega),
      ← ptsToUninit_add (addr := p) (m := 60) (n := 4) (by omega)]

public theorem ptsToUninit_mov64Sp3_split_at (base : BitVec 64) (k n : Nat)
    (hkn : k ≤ n) (hfit : 64 * n ≤ 2 ^ 64) :
    ptsToUninit base (64 * n) =
      (ptsToUninit base (64 * k) ∗
       ptsToUninit (base + BitVec.ofNat 64 (64 * k)) (64 * (n - k))) := by
  have heq : 64 * n = 64 * k + 64 * (n - k) := by omega
  rw [heq]; exact ptsToUninit_add (by omega)

public theorem ptsToUninit_mov64Sp3_succ (base : BitVec 64) (n : Nat)
    (hfit : 64 * (n + 1) ≤ 2 ^ 64) :
    ptsToUninit base (64 * (n + 1)) =
      (ptsToUninit base 64 ∗ ptsToUninit (base + 64#64) (64 * n)) := by
  have h := ptsToUninit_mov64Sp3_split_at base 1 (n + 1) (by omega) hfit
  simpa using h

/-! ## 3. Abstract Comparator Contract (`bool cmp(const T&, const T&)`) -/

/-- `CallSpec` for an abstract comparator `bool cmp(const Movable64Sp3& a, const Movable64Sp3& b)`
    taking two distinct element pointers `(x0 = pA, x1 = pB)` and returning its boolean result in
    bit 0 of `w0` (`r0.getLsbD 0 = lt eA eB`). Every call site in `__inplace_merge`,
    `__stable_sort_move`, and `__stable_sort` compares two disjoint slots (`pA ≠ pB`). -/
@[expose, reducible] public def movable64Sp3CmpSpec
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack : Nat) (eA eB : Movable64Sp3Val) : CallSpec :=
  CallSpec.fn2 (stackNeed := cmpStack)
    (pre := fun pA pB =>
      ⌜valid eA ∧ valid eB⌝ ∗
      Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem)
    (post := fun pA pB r0 =>
      ⌜r0.getLsbD 0 = lt eA eB⌝ ∗
      Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem)

/-- ProofLib V5 `V4CallSpec` matching `movable64Sp3CmpSpec`. -/
@[expose] public def movable64Sp3CmpV4Spec (ccId : CallConvId)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack : Nat) (eA eB : Movable64Sp3Val) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 1
    (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB)

/-- Lift `FnSpecAt` for `movable64Sp3CmpSpec` to the V4/V5 `V4CallSpec.toCallSpec` shape. -/
public theorem fnSpecAt_toCallSpec_movable64Sp3Cmp {onExit : ProcessOutcome → Prop}
    {cmpFn : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {eA eB : Movable64Sp3Val} {cmpStack sn : Nat} (hSn : cmpStack ≤ sn)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn
      (movable64Sp3CmpSpec lt valid cmpMem cmpStack eA eB)) :
    ctx ⊢ FnSpecAt onExit cmpFn
      (V4CallSpec.toCallSpec (CallSig.c 2 1 sn .sysv)
        (movable64Sp3CmpV4Spec ccId lt valid cmpMem cmpStack eA eB)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 1) (sn := cmpStack)
    (stackNeed := sn) rfl hSn hCmp (by omega) (by omega)

/-! ## 4. Stack Bounds & All 5 `CallSpec`s -/

/-- `CallSpec` for `std::_IterOps<_ClassicAlgPolicy>::iter_swap` on two distinct
    `Movable64Sp3` slots (`p1 ≠ p2`). Arguments `(x0, x1)` are pointers to the two iterator
    cells (`__wrap_iter<T*>&`) holding `p1` and `p2`. Move-construction zeroes the three
    `shared_ptr` control blocks before assignment, so zero refcount operations occur. -/
@[expose, reducible] public def stdIterSwapMov64Sp3Spec
    (dq1 dq2 : Dfrac) (p1 p2 : BitVec 64)
    (e1 e2 : Movable64Sp3Val) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 112)
    (pre := fun a0 a1 =>
      ptsToU64 a0 dq1 p1 ∗
      ptsToU64 a1 dq2 p2 ∗
      Movable64Sp3At p1 e1 ∗
      Movable64Sp3At p2 e2)
    (post := fun a0 a1 =>
      ptsToU64 a0 dq1 p1 ∗
      ptsToU64 a1 dq2 p2 ∗
      Movable64Sp3At p1 e2 ∗
      Movable64Sp3At p2 e1)

/-- `CallSpec` for `std::_IterOps<_ClassicAlgPolicy>::iter_swap` on aliased iterators
    (`*x0 = *x1 = p`), leaving the slot unchanged with zero refcount operations. -/
@[expose, reducible] public def stdIterSwapMov64Sp3SelfSpec
    (dq1 dq2 : Dfrac) (p : BitVec 64)
    (e : Movable64Sp3Val) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 112)
    (pre := fun a0 a1 =>
      ptsToU64 a0 dq1 p ∗
      ptsToU64 a1 dq2 p ∗
      Movable64Sp3At p e)
    (post := fun a0 a1 =>
      ptsToU64 a0 dq1 p ∗
      ptsToU64 a1 dq2 p ∗
      Movable64Sp3At p e)

/-- `CallSpec` for `std::unique_ptr<Movable64Sp3, std::__destruct_n&>::~unique_ptr()` on a
    moved-from scratch array of length `n`. Layout at `x0 = uptrPtr`:
    - `[uptrPtr + 0]`: buffer pointer `bufPtr` (zeroed to `0#64` on return)
    - When `bufPtr = 0#64`, returns immediately without reading `[uptrPtr + 8]` or `[countPtr]`.
    - When `bufPtr ≠ 0#64`, `[uptrPtr + 8]` holds `countPtr` (`std::__destruct_n*`) and
      `[countPtr + 0]` holds `size_t` element count `n`.
    Because every entry in `Movable64Sp3MovedArray bufPtr n` has null control blocks, zero
    refcount releases run and `Movable64Sp3MovedArray bufPtr n` is preserved (reclaimable to
    `ptsToUninit bufPtr (64 * n)` via `mov64Sp3MovedArray_to_uninit`). -/
@[expose, reducible] public def stdDestructNMov64Sp3Spec
    (bufPtr countPtr : BitVec 64) (dqDel : Dfrac) (n : Nat) : CallSpec :=
  CallSpec.fn1_void (stackNeed := 48)
    (pre := fun uptrPtr =>
      ⌜n < 2 ^ 64⌝ ∗
      ptsToU64 uptrPtr .full bufPtr ∗
      if bufPtr = 0#64 then emp
      else (ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
            ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
            Movable64Sp3MovedArray bufPtr n))
    (post := fun uptrPtr =>
      ptsToU64 uptrPtr .full 0#64 ∗
      if bufPtr = 0#64 then emp
      else (ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
            ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
            Movable64Sp3MovedArray bufPtr n))

/-- Recursive stack budget for `std::__1::__inplace_merge` at recursion depth `depth`:
    each frame uses `176` bytes, and leaf calls need `max cmpStack 112` bytes. -/
@[expose] public def mov64Sp3InplaceMergeStack (cmpStack depth : Nat) : Nat :=
  176 * (depth + 1) + Nat.max cmpStack 112

/-- Shared recursive stack budget for `std::__1::__stable_sort` (`192` B frame) and
    `std::__1::__stable_sort_move` (`112` B ≤ `192` B), dominating `mov64Sp3InplaceMergeStack`. -/
@[expose] public def mov64Sp3StableSortStack (cmpStack depth : Nat) : Nat :=
  192 * (depth + 1) + Nat.max cmpStack 112

public theorem mov64Sp3InplaceMergeStack_le_stableSortStack (cmpStack depth : Nat) :
    mov64Sp3InplaceMergeStack cmpStack depth ≤ mov64Sp3StableSortStack cmpStack depth := by
  unfold mov64Sp3InplaceMergeStack mov64Sp3StableSortStack; omega

/-- `CallSpec` for `std::__1::__inplace_merge` (`7` GPR args: `first, middle, last, len1, len2,
    buff, buffSize`): merges two sorted contiguous halves `[first, middle)` and `[middle, last)`
    into `stableMerge lt xs1 xs2` using uninitialized scratch `[buff, buff + 64 * buffSize)`. -/
@[expose, reducible] public def stdInplaceMergeMov64Sp3Spec
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat)
    (xs1 xs2 : List Movable64Sp3Val) : CallSpec :=
  CallSpec.fn7_void (stackNeed := mov64Sp3InplaceMergeStack cmpStack depth)
    (pre := fun first middle last len1 len2 buff buffSizeArg =>
      ⌜middle = first + BitVec.ofNat 64 (64 * xs1.length) ∧
       last = first + BitVec.ofNat 64 (64 * (xs1.length + xs2.length)) ∧
       len1 = BitVec.ofNat 64 xs1.length ∧
       len2 = BitVec.ofNat 64 xs2.length ∧
       buffSizeArg = BitVec.ofNat 64 buffSize ∧
       xs1.length + xs2.length < 2 ^ 56 ∧
       buffSize < 2 ^ 56 ∧
       xs1.length + xs2.length < 2 ^ (depth + 1) ∧
       (0 < buffSize → buff ≠ 0#64) ∧
       SortedBy lt xs1 ∧
       SortedBy lt xs2 ∧
       (∀ x ∈ xs1, valid x) ∧
       (∀ x ∈ xs2, valid x)⌝ ∗
      Movable64Sp3Array first (xs1 ++ xs2) ∗
      ptsToUninit buff (64 * buffSize) ∗
      cmpMem)
    (post := fun first _middle _last _len1 _len2 buff _buffSizeArg =>
      Movable64Sp3Array first (stableMerge lt xs1 xs2) ∗
      ptsToUninit buff (64 * buffSize) ∗
      cmpMem)

/-- `CallSpec` for `std::__1::__stable_sort_move` (`4` GPR args: `first, last, len, buff`):
    stably sorts `[first, last)` by move-constructing `stableSort lt xs` into uninitialized
    `[buff, buff + 64 * xs.length)`, leaving `[first, last)` as `Movable64Sp3MovedArray`. -/
@[expose, reducible] public def stdStableSortMoveMov64Sp3Spec
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth : Nat)
    (xs : List Movable64Sp3Val) : CallSpec :=
  CallSpec.fn4_void (stackNeed := mov64Sp3StableSortStack cmpStack depth)
    (pre := fun first last lenArg buff =>
      ⌜last = first + BitVec.ofNat 64 (64 * xs.length) ∧
       lenArg = BitVec.ofNat 64 xs.length ∧
       xs.length < 2 ^ 56 ∧
       xs.length ≤ 2 ^ depth ∧
       (0 < xs.length → 0 < buff.toNat ∧ buff.toNat + 64 * xs.length ≤ 2 ^ 64) ∧
       (∀ x ∈ xs, valid x)⌝ ∗
      Movable64Sp3Array first xs ∗
      ptsToUninit buff (64 * xs.length) ∗
      cmpMem)
    (post := fun first _last _lenArg buff =>
      Movable64Sp3MovedArray first xs.length ∗
      Movable64Sp3Array buff (stableSort lt xs) ∗
      cmpMem)

/-- `CallSpec` for `std::__1::__stable_sort` (`5` GPR args: `first, last, len, buff, buffSize`):
    stably sorts `[first, last)` in-place to `stableSort lt xs` using uninitialized scratch
    `[buff, buff + 64 * buffSize)`, leaving scratch uninitialized. -/
@[expose, reducible] public def stdStableSortMov64Sp3Spec
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat)
    (xs : List Movable64Sp3Val) : CallSpec :=
  CallSpec.fn5_void (stackNeed := mov64Sp3StableSortStack cmpStack depth)
    (pre := fun first last lenArg buff buffSizeArg =>
      ⌜last = first + BitVec.ofNat 64 (64 * xs.length) ∧
       lenArg = BitVec.ofNat 64 xs.length ∧
       buffSizeArg = BitVec.ofNat 64 buffSize ∧
       xs.length < 2 ^ 56 ∧
       buffSize < 2 ^ 56 ∧
       xs.length ≤ 2 ^ depth ∧
       (0 < buffSize → 0 < buff.toNat ∧ buff.toNat + 64 * buffSize ≤ 2 ^ 64) ∧
       (∀ x ∈ xs, valid x)⌝ ∗
      Movable64Sp3Array first xs ∗
      ptsToUninit buff (64 * buffSize) ∗
      cmpMem)
    (post := fun first _last _lenArg buff _buffSizeArg =>
      Movable64Sp3Array first (stableSort lt xs) ∗
      ptsToUninit buff (64 * buffSize) ∗
      cmpMem)

end VerifiedLibraries.Libcxx.Runtime.Sort
