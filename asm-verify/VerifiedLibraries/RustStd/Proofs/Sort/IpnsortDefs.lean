/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.IPM

/-!
# Public Separation-Logic Specs & Array Helpers for Rust 1.98.1 `core::slice::sort::unstable`

Provides:
1. Little-endian scalar byte serializers (`u64ListBytes`, `u32ListBytes`, `u16ListBytes`) with
   length, append, decomposition, split, and element-focus separation-logic lemmas.
2. Public ProofLib V2 `CallSpec` contracts (`heapsort{U64,U32,U16}Spec`,
   `median3Rec{U64,U32,U16}Spec`, `quicksort{U64,U32,U16}Spec`, `ipnsort{U64,U32,U16}Spec`, and
   `ipnsortMemcpySpec`) bridging to `Pure.UnstableSortedByKey` (`SortedByKey` + `List.Perm`),
   plus stack-need formulas (`median3StackNeed`, `quicksort{U64,U32,U16}StackNeed`).

Kept free of `ProofLib.Arm64.V5` so downstream callers keep minimal public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Little-Endian Scalar Array Serializers -/

/-- Little-endian byte serialization of a `List (BitVec 64)` (`8` bytes per `u64`/`usize`). -/
@[expose] def u64ListBytes : List (BitVec 64) → List (BitVec 8)
  | [] => []
  | x :: xs => Arm64.leBytes64 x ++ u64ListBytes xs

/-- Little-endian byte serialization of a `List (BitVec 32)` (`4` bytes per `u32`). -/
@[expose] def u32ListBytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | x :: xs => Arm64.leBytes32 x ++ u32ListBytes xs

/-- Little-endian byte serialization of a `List (BitVec 16)` (`2` bytes per `u16`). -/
@[expose] def u16ListBytes : List (BitVec 16) → List (BitVec 8)
  | [] => []
  | x :: xs => Arm64.leBytes16 x ++ u16ListBytes xs

theorem u64ListBytes_nil : u64ListBytes [] = [] := rfl
theorem u64ListBytes_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    u64ListBytes (x :: xs) = Arm64.leBytes64 x ++ u64ListBytes xs := rfl

theorem u64ListBytes_append (xs ys : List (BitVec 64)) :
    u64ListBytes (xs ++ ys) = u64ListBytes xs ++ u64ListBytes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, u64ListBytes, ih, List.append_assoc]

theorem u64ListBytes_length (xs : List (BitVec 64)) :
    (u64ListBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h8 : (Arm64.leBytes64 x).length = 8 := rfl
    simp only [u64ListBytes, List.length_append, h8, ih, List.length_cons]
    omega

theorem u32ListBytes_nil : u32ListBytes [] = [] := rfl
theorem u32ListBytes_cons (x : BitVec 32) (xs : List (BitVec 32)) :
    u32ListBytes (x :: xs) = Arm64.leBytes32 x ++ u32ListBytes xs := rfl

theorem u32ListBytes_append (xs ys : List (BitVec 32)) :
    u32ListBytes (xs ++ ys) = u32ListBytes xs ++ u32ListBytes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, u32ListBytes, ih, List.append_assoc]

theorem u32ListBytes_length (xs : List (BitVec 32)) :
    (u32ListBytes xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h4 : (Arm64.leBytes32 x).length = 4 := rfl
    simp only [u32ListBytes, List.length_append, h4, ih, List.length_cons]
    omega

theorem u16ListBytes_nil : u16ListBytes [] = [] := rfl
theorem u16ListBytes_cons (x : BitVec 16) (xs : List (BitVec 16)) :
    u16ListBytes (x :: xs) = Arm64.leBytes16 x ++ u16ListBytes xs := rfl

theorem u16ListBytes_append (xs ys : List (BitVec 16)) :
    u16ListBytes (xs ++ ys) = u16ListBytes xs ++ u16ListBytes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, u16ListBytes, ih, List.append_assoc]

theorem u16ListBytes_length (xs : List (BitVec 16)) :
    (u16ListBytes xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h2 : (Arm64.leBytes16 x).length = 2 := rfl
    simp only [u16ListBytes, List.length_append, h2, ih, List.length_cons]
    omega

theorem list_decompose {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) := by
  have h1 := List.take_append_drop i xs
  have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  rw [List.append_assoc]; exact h1.symm

theorem list_set_decompose {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hi, List.append_assoc]

/-! ## 2. Stack-Need Formulas & Ancestor Pivot Representation -/

/-- Stack requirement for `median3_rec` at sample width `n`: `64 * (median3RecDepth n + 1)`. -/
@[expose] def median3StackNeed (n : Nat) : Nat :=
  64 * (Pure.Driftsort.driftsortMedian3Depth n + 1)

/-- Stack requirement for `quicksort::<u64/usize>` (`frameSize = 352`) with budget `limit`,
    slice length `len`, and `memcpy` stack need `memcpyStack`. -/
@[expose] def quicksortU64StackNeed (limit len : Nat) (memcpyStack : Nat := 0) : Nat :=
  352 * (limit + 1) + Nat.max (median3StackNeed (len / 8)) memcpyStack

/-- Stack requirement for `quicksort::<u32>` (`frameSize = 208`). -/
@[expose] def quicksortU32StackNeed (limit len : Nat) (memcpyStack : Nat := 0) : Nat :=
  208 * (limit + 1) + Nat.max (median3StackNeed (len / 8)) memcpyStack

/-- Stack requirement for `quicksort::<u16>` (`frameSize = 160`). -/
@[expose] def quicksortU16StackNeed (limit len : Nat) (memcpyStack : Nat := 0) : Nat :=
  160 * (limit + 1) + Nat.max (median3StackNeed (len / 8)) memcpyStack

/-- Optional ancestor-pivot slot `(ptr, dfrac, val)` passed in `x2` to `quicksort`. -/
abbrev AncPivot (w : Nat) := Option (BitVec 64 × Dfrac × BitVec w)

/-- Separation-logic resource for an optional `u64`/`usize` ancestor pivot in `x2`. -/
@[expose, reducible] def ancPivotU64Res (anc : AncPivot 64) (xs : List (BitVec 64))
    (x2 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x2 = 0#64⌝
  | some (p, dq, v) =>
    ⌜x2 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes64 v)

/-- Separation-logic resource for an optional `u32` ancestor pivot in `x2`. -/
@[expose, reducible] def ancPivotU32Res (anc : AncPivot 32) (xs : List (BitVec 32))
    (x2 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x2 = 0#64⌝
  | some (p, dq, v) =>
    ⌜x2 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes32 v)

/-- Separation-logic resource for an optional `u16` ancestor pivot in `x2`. -/
@[expose, reducible] def ancPivotU16Res (anc : AncPivot 16) (xs : List (BitVec 16))
    (x2 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x2 = 0#64⌝
  | some (p, dq, v) =>
    ⌜x2 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes16 v)

/-! ## 3. Shared `memcpy` `CallSpec` (Void-Return Wrapper Compatible With `MuslRust.memcpySpec`) -/

/-- `CallSpec` for `memcpy(dst, src, n)` used by `quicksort`'s inlined `small_sort_network`
    bidirectional merge copy-back. Compatible with `MuslRust.memcpySpec` and `Musl.memcpySpec`. -/
@[expose, reducible] def ipnsortMemcpySpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (mcs : Nat := 0) : CallSpec :=
  .fn3_void (stackNeed := mcs)
    (pre := fun dst src n =>
      ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗
      ptsTo src dq srcBs)
    (post := fun dst src _ =>
      ptsTo dst .full srcBs ∗
      ptsTo src dq srcBs)

/-! ## 4. Public `CallSpec` Contracts — `u64` / `usize` -/

/-- `CallSpec` for `core::slice::sort::unstable::heapsort::heapsort<u64/usize>(ptr, len)`. -/
@[expose, reducible] def heapsortU64Spec (xs : List (BitVec 64)) (mcs : Nat := 0) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun ptr len =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u64ListBytes xs))
    (post := fun ptr _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys))

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<u64/usize>(a, b, c, n) -> ptr`.
    Leaves the slice completely unmodified and returns a valid pointer `base + 8 * idx` (`idx < xs.length`). -/
@[expose, reducible] def median3RecU64Spec (dq : Dfrac) (base : BitVec 64)
    (xs : List (BitVec 64)) (iA iB iC n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 (8 * iA) ∧
        pB = base + BitVec.ofNat 64 (8 * iB) ∧
        pC = base + BitVec.ofNat 64 (8 * iC) ∧
        aN = BitVec.ofNat 64 n ∧
        iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
        iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo base dq (u64ListBytes xs))
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ ret = base + BitVec.ofNat 64 (8 * idx)⌝ ∗
        ptsTo base dq (u64ListBytes xs))

/-- `CallSpec` for `core::slice::sort::unstable::quicksort::quicksort<u64/usize>(ptr, len, anc, limit, isLess)`. -/
@[expose, reducible] def quicksortU64Spec (xs : List (BitVec 64)) (anc : AncPivot 64)
    (limit : Nat) (stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun ptr len x2 x3 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        x3.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u64ListBytes xs) ∗
      ancPivotU64Res anc xs x2)
    (post := fun ptr _ x2 _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ancPivotU64Res anc xs x2)

/-- `CallSpec` for `core::slice::sort::unstable::ipnsort<u64/usize>(ptr, len, isLess)`. -/
@[expose, reducible] def ipnsortU64Spec (xs : List (BitVec 64)) (stackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := stackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u64ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys))

/-! ## 5. Public `CallSpec` Contracts — `u32` -/

/-- `CallSpec` for `core::slice::sort::unstable::heapsort::heapsort<u32>(ptr, len)`. -/
@[expose, reducible] def heapsortU32Spec (xs : List (BitVec 32)) (mcs : Nat := 0) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun ptr len =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u32ListBytes xs))
    (post := fun ptr _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys))

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<u32>(a, b, c, n) -> ptr`. -/
@[expose, reducible] def median3RecU32Spec (dq : Dfrac) (base : BitVec 64)
    (xs : List (BitVec 32)) (iA iB iC n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 (4 * iA) ∧
        pB = base + BitVec.ofNat 64 (4 * iB) ∧
        pC = base + BitVec.ofNat 64 (4 * iC) ∧
        aN = BitVec.ofNat 64 n ∧
        iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
        iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo base dq (u32ListBytes xs))
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ ret = base + BitVec.ofNat 64 (4 * idx)⌝ ∗
        ptsTo base dq (u32ListBytes xs))

/-- `CallSpec` for `core::slice::sort::unstable::quicksort::quicksort<u32>(ptr, len, anc, limit, isLess)`. -/
@[expose, reducible] def quicksortU32Spec (xs : List (BitVec 32)) (anc : AncPivot 32)
    (limit : Nat) (stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun ptr len x2 x3 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        x3.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u32ListBytes xs) ∗
      ancPivotU32Res anc xs x2)
    (post := fun ptr _ x2 _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗
        ancPivotU32Res anc xs x2)

/-- `CallSpec` for `core::slice::sort::unstable::ipnsort<u32>(ptr, len, isLess)`. -/
@[expose, reducible] def ipnsortU32Spec (xs : List (BitVec 32)) (stackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := stackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u32ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys))

/-! ## 6. Public `CallSpec` Contracts — `u16` -/

/-- `CallSpec` for `core::slice::sort::unstable::heapsort::heapsort<u16>(ptr, len)`. -/
@[expose, reducible] def heapsortU16Spec (xs : List (BitVec 16)) (mcs : Nat := 0) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun ptr len =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u16ListBytes xs))
    (post := fun ptr _ =>
      ∃ₛ ys : List (BitVec 16),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u16ListBytes ys))

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<u16>(a, b, c, n) -> ptr`. -/
@[expose, reducible] def median3RecU16Spec (dq : Dfrac) (base : BitVec 64)
    (xs : List (BitVec 16)) (iA iB iC n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 (2 * iA) ∧
        pB = base + BitVec.ofNat 64 (2 * iB) ∧
        pC = base + BitVec.ofNat 64 (2 * iC) ∧
        aN = BitVec.ofNat 64 n ∧
        iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
        iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo base dq (u16ListBytes xs))
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ ret = base + BitVec.ofNat 64 (2 * idx)⌝ ∗
        ptsTo base dq (u16ListBytes xs))

/-- `CallSpec` for `core::slice::sort::unstable::quicksort::quicksort<u16>(ptr, len, anc, limit, isLess)`. -/
@[expose, reducible] def quicksortU16Spec (xs : List (BitVec 16)) (anc : AncPivot 16)
    (limit : Nat) (stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun ptr len x2 x3 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        x3.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u16ListBytes xs) ∗
      ancPivotU16Res anc xs x2)
    (post := fun ptr _ x2 _ _ =>
      ∃ₛ ys : List (BitVec 16),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u16ListBytes ys) ∗
        ancPivotU16Res anc xs x2)

/-- `CallSpec` for `core::slice::sort::unstable::ipnsort<u16>(ptr, len, isLess)`. -/
@[expose, reducible] def ipnsortU16Spec (xs : List (BitVec 16)) (stackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := stackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length < 2 ^ 60⌝ ∗
      ptsTo ptr .full (u16ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 16),
        ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u16ListBytes ys))

/-! ## 7. Array Split & Element-Focus Separation-Logic Lemmas -/

theorem u64Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) =
      ptsTo base dq (u64ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * k)) dq (u64ListBytes (xs.drop k)) := by
  have hlen : (u64ListBytes (xs.take k)).length = 8 * k := by
    rw [u64ListBytes_length, List.length_take]; omega
  have hlenD : (u64ListBytes (xs.drop k)).length = 8 * (xs.length - k) := by
    rw [u64ListBytes_length, List.length_drop]
  have hbytes : u64ListBytes xs = u64ListBytes (xs.take k) ++ u64ListBytes (xs.drop k) := by
    rw [← u64ListBytes_append, List.take_append_drop]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlen, hlenD]; omega), hlen]

theorem u64Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (k : Nat) (hk : k < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) =
      ptsTo base dq (u64ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * k)) dq (Arm64.leBytes64 xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) dq (u64ListBytes (xs.drop (k + 1))) := by
  rw [u64Array_split_at base dq xs k (by omega) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h8 : (Arm64.leBytes64 xs[k]).length = 8 := rfl
  have hlenD : (u64ListBytes (xs.drop (k + 1))).length = 8 * (xs.length - (k + 1)) := by
    rw [u64ListBytes_length, List.length_drop]
  rw [hdrop, u64ListBytes_cons, AtomSep.ptsTo_append (by rw [h8, hlenD]; omega), h8]
  have hadd : (base + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 8 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
    have : BitVec.ofNat 64 (8 * (k + 1)) = BitVec.ofNat 64 (8 * k) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [this, BitVec.add_assoc]
  rw [hadd]

theorem u32Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes xs) =
      ptsTo base dq (u32ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * k)) dq (u32ListBytes (xs.drop k)) := by
  have hlen : (u32ListBytes (xs.take k)).length = 4 * k := by
    rw [u32ListBytes_length, List.length_take]; omega
  have hlenD : (u32ListBytes (xs.drop k)).length = 4 * (xs.length - k) := by
    rw [u32ListBytes_length, List.length_drop]
  have hbytes : u32ListBytes xs = u32ListBytes (xs.take k) ++ u32ListBytes (xs.drop k) := by
    rw [← u32ListBytes_append, List.take_append_drop]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlen, hlenD]; omega), hlen]

theorem u32Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (k : Nat) (hk : k < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes xs) =
      ptsTo base dq (u32ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * k)) dq (Arm64.leBytes32 xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * (k + 1))) dq (u32ListBytes (xs.drop (k + 1))) := by
  rw [u32Array_split_at base dq xs k (by omega) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h4 : (Arm64.leBytes32 xs[k]).length = 4 := rfl
  have hlenD : (u32ListBytes (xs.drop (k + 1))).length = 4 * (xs.length - (k + 1)) := by
    rw [u32ListBytes_length, List.length_drop]
  rw [hdrop, u32ListBytes_cons, AtomSep.ptsTo_append (by rw [h4, hlenD]; omega), h4]
  have hadd : (base + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 4 =
      base + BitVec.ofNat 64 (4 * (k + 1)) := by
    have : BitVec.ofNat 64 (4 * (k + 1)) = BitVec.ofNat 64 (4 * k) + 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [this, BitVec.add_assoc]
  rw [hadd]

theorem u16Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) =
      ptsTo base dq (u16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * k)) dq (u16ListBytes (xs.drop k)) := by
  have hlen : (u16ListBytes (xs.take k)).length = 2 * k := by
    rw [u16ListBytes_length, List.length_take]; omega
  have hlenD : (u16ListBytes (xs.drop k)).length = 2 * (xs.length - k) := by
    rw [u16ListBytes_length, List.length_drop]
  have hbytes : u16ListBytes xs = u16ListBytes (xs.take k) ++ u16ListBytes (xs.drop k) := by
    rw [← u16ListBytes_append, List.take_append_drop]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlen, hlenD]; omega), hlen]

theorem u16Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (k : Nat) (hk : k < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) =
      ptsTo base dq (u16ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * k)) dq (Arm64.leBytes16 xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (k + 1))) dq (u16ListBytes (xs.drop (k + 1))) := by
  rw [u16Array_split_at base dq xs k (by omega) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h2l : (Arm64.leBytes16 xs[k]).length = 2 := rfl
  have hlenD : (u16ListBytes (xs.drop (k + 1))).length = 2 * (xs.length - (k + 1)) := by
    rw [u16ListBytes_length, List.length_drop]
  rw [hdrop, u16ListBytes_cons, AtomSep.ptsTo_append (by rw [h2l, hlenD]; omega), h2l]
  have hadd : (base + BitVec.ofNat 64 (2 * k)) + BitVec.ofNat 64 2 =
      base + BitVec.ofNat 64 (2 * (k + 1)) := by
    have : BitVec.ofNat 64 (2 * (k + 1)) = BitVec.ofNat 64 (2 * k) + 2#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [this, BitVec.add_assoc]
  rw [hadd]

end VerifiedLibraries.RustStd.Sort

end
