/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort

/-!
# Shared Models & `CallSpec` Contracts for LLVM 22 `libc++` `uint64_t*` Ascending Sort

Defines the little-endian `uint64_t` array byte encoding (`u64ListBytes`), all placement-generic
`CallSpec` contracts shared across both LLVM 22 `libc++` 64-bit unsigned-ascending sort families
(`_UseBitsetPartition = true` true `uint64_t*` and `_UseBitsetPartition = false` 8-byte
`uint64_t`-wrapper structs):
- `stdInsertionSortIncompleteU64Spec` (`std::__1::__insertion_sort_incomplete<uint64_t*>`)
- `stdBitsetPartitionU64Spec` (`std::__1::__bitset_partition<uint64_t*>`)
- `stdPartialSortImplU64Spec` (`std::__1::__partial_sort_impl<uint64_t*>`)
- `stdIntrosortU64Spec` (`std::__1::__introsort<uint64_t*>`)
- `stdSortU64Spec` (`std::__1::__sort<uint64_t*>`)

Also provides array focus/splitting separation-logic helpers (`u64Array_focus_elem`,
`u64Array_split_at`, `u64Array_split3`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Pure `uint64_t` Array Encoding -/

/-- Little-endian byte encoding of a `List (BitVec 64)`. -/
@[expose] def u64ListBytes (xs : List (BitVec 64)) : List (BitVec 8) :=
  xs.flatMap Arm64.leBytes64

theorem u64ListBytes_nil : u64ListBytes [] = [] := rfl

theorem u64ListBytes_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    u64ListBytes (x :: xs) = Arm64.leBytes64 x ++ u64ListBytes xs := rfl

theorem u64ListBytes_append (xs ys : List (BitVec 64)) :
    u64ListBytes (xs ++ ys) = u64ListBytes xs ++ u64ListBytes ys := by
  simp [u64ListBytes, List.flatMap_append]

theorem u64ListBytes_length (xs : List (BitVec 64)) :
    (u64ListBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [u64ListBytes_cons, Arm64.leBytes64, ih]
    omega

theorem leBytes64_length (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := rfl

/-! ## 2. Public `CallSpec` Contracts -/

/-- `CallSpec` for `std::__1::__insertion_sort_incomplete<uint64_t*>(first, last)`. -/
@[expose, reducible] def stdInsertionSortIncompleteU64Spec
    (xs : List (BitVec 64)) (mcs : Nat := 0) : CallSpec :=
  .fn2 (stackNeed := mcs)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (8 * xs.length)⌝ ∗
      ptsTo first .full (u64ListBytes xs))
    (post := fun first _ ret =>
      ∃ₛ ys : List (BitVec 64),
        ⌜ys.Perm xs ∧ (ret.getLsbD 0 = true → ys.Pairwise (· ≤ ·))⌝ ∗
        ptsTo first .full (u64ListBytes ys))

/-- `CallSpec` for `std::__1::__bitset_partition<uint64_t*>(first, last)`. -/
@[expose, reducible] def stdBitsetPartitionU64Spec
    (xs : List (BitVec 64)) (mcs : Nat := 0) : CallSpec :=
  .fn2_pair (stackNeed := mcs)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (8 * xs.length) ∧ 2 ≤ xs.length⌝ ∗
      ptsTo first .full (u64ListBytes xs))
    (post := fun first _ r0 _ =>
      ∃ₛ ys : List (BitVec 64), ∃ₛ k : Nat,
        ⌜ys.Perm xs ∧ k < ys.length ∧
          r0 = first + BitVec.ofNat 64 (8 * k) ∧
          (∀ i, i < k → ys[i]! ≤ ys[k]!) ∧
          (∀ j, k < j → j < ys.length → ys[k]! ≤ ys[j]!)⌝ ∗
        ptsTo first .full (u64ListBytes ys))

/-- `CallSpec` for `std::__1::__partial_sort_impl<uint64_t*>(first, last, last)` (full heapsort). -/
@[expose, reducible] def stdPartialSortImplU64Spec
    (xs : List (BitVec 64)) (mcs : Nat := 0) : CallSpec :=
  .fn3 (stackNeed := mcs)
    (pre := fun first middle last =>
      ⌜middle = last ∧ last = first + BitVec.ofNat 64 (8 * xs.length)⌝ ∗
      ptsTo first .full (u64ListBytes xs))
    (post := fun first _ _ r0 =>
      ∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·) ∧
          r0 = first + BitVec.ofNat 64 (8 * xs.length)⌝ ∗
        ptsTo first .full (u64ListBytes sorted))

/-- `CallSpec` for `std::__1::__introsort<uint64_t*>(first, last, comp, depth, leftmost)`. -/
@[expose, reducible] def stdIntrosortU64Spec
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun first last _ aDepth aLeftmost =>
      ⌜last = first + BitVec.ofNat 64 (8 * xs.length) ∧
        aDepth = BitVec.ofNat 64 depth ∧
        aLeftmost.getLsbD 0 = leftmost ∧
        (leftmost = false → ∀ x ∈ xs, sentVal ≤ x)⌝ ∗
      ptsTo first .full (u64ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)))
    (post := fun first _ _ _ _ =>
      ∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u64ListBytes sorted) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)))

/-- `CallSpec` for `std::__1::__sort<uint64_t*>(first, last)`. -/
@[expose, reducible] def stdSortU64Spec (xs : List (BitVec 64)) (stackNeed : Nat) : CallSpec :=
  .fn2_void (stackNeed := stackNeed)
    (pre := fun first last =>
      ⌜last = first + BitVec.ofNat 64 (8 * xs.length)⌝ ∗
      ptsTo first .full (u64ListBytes xs))
    (post := fun first _ =>
      ∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u64ListBytes sorted))

/-! ## 3. `uint64_t` Array Focus & Split Separation-Logic Helpers -/

theorem u64List_decompose (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) := by
  have h1 := List.take_append_drop i xs
  have h2 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  have h3 : xs.take i ++ [xs[i]] ++ xs.drop (i + 1) = xs := by
    rw [List.append_assoc]; exact h1
  exact h3.symm

theorem u64List_set_decompose (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < xs.length) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hi, List.append_assoc]

theorem u64Array_focus_elem (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (i : Nat) (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) ⊢
      ptsTo (base + BitVec.ofNat 64 (8 * i)) dq (Arm64.leBytes64 xs[i]) ∗
      (∀ₛ v : BitVec 64,
        ptsTo (base + BitVec.ofNat 64 (8 * i)) dq (Arm64.leBytes64 v) -∗
          ptsTo base dq (u64ListBytes (xs.set i v))) := by
  have hdecomp := u64List_decompose xs i hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  have hlenDrop : (u64ListBytes (xs.drop (i + 1))).length = 8 * (xs.length - (i + 1)) := by
    rw [u64ListBytes_length, List.length_drop]
  have hbytes : u64ListBytes xs =
      u64ListBytes (xs.take i) ++ (Arm64.leBytes64 xs[i] ++ u64ListBytes (xs.drop (i + 1))) := by
    have h1 : u64ListBytes xs = u64ListBytes (xs.take i ++ [xs[i]] ++ xs.drop (i + 1)) :=
      congrArg u64ListBytes hdecomp
    rw [h1, u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
      List.append_nil, List.append_assoc]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlenTake, List.length_append, leBytes64_length, hlenDrop]; omega)]
  rw [hlenTake, AtomSep.ptsTo_append (by rw [leBytes64_length, hlenDrop]; omega)]
  refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_right _ (sepForall_intro fun v => sepImp_intro ?_))
  have hbytes' : u64ListBytes (xs.set i v) =
      u64ListBytes (xs.take i) ++ (Arm64.leBytes64 v ++ u64ListBytes (xs.drop (i + 1))) := by
    rw [u64List_set_decompose xs i v hi, u64ListBytes_append, u64ListBytes_append,
      u64ListBytes_cons, u64ListBytes_nil, List.append_nil, List.append_assoc]
  rw [hbytes', AtomSep.ptsTo_append (by rw [hlenTake, List.length_append, leBytes64_length, hlenDrop]; omega)]
  rw [hlenTake, AtomSep.ptsTo_append (by rw [leBytes64_length, hlenDrop]; omega)]
  have hLenV : (Arm64.leBytes64 v).length = (Arm64.leBytes64 xs[i]).length := rfl
  rw [hLenV]
  exact Entails.of_eq (by rw [sepConj_right_comm, sepConj_assoc])

theorem u64Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) =
      ptsTo base dq (u64ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * k)) dq (u64ListBytes (xs.drop k)) := by
  have h1 : u64ListBytes xs = u64ListBytes (xs.take k) ++ u64ListBytes (xs.drop k) := by
    rw [← u64ListBytes_append, List.take_append_drop]
  have hlenTake : (u64ListBytes (xs.take k)).length = 8 * k := by
    rw [u64ListBytes_length, List.length_take]; omega
  rw [h1, AtomSep.ptsTo_append (by rw [u64ListBytes_length, u64ListBytes_length, List.length_take, List.length_drop]; omega),
    hlenTake]

theorem u64Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    (k : Nat) (hk : k < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u64ListBytes xs) =
      ptsTo base dq (u64ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * k)) dq (Arm64.leBytes64 xs[k]) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) dq (u64ListBytes (xs.drop (k + 1))) := by
  rw [u64Array_split_at base dq xs k (Nat.le_of_lt hk) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, u64ListBytes_cons]
  rw [AtomSep.ptsTo_append (by rw [leBytes64_length, u64ListBytes_length, List.length_drop]; omega)]
  rw [leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : 8 * k + 8 = 8 * (k + 1) := by omega
  rw [h2]

end VerifiedLibraries.Libcxx.SortU64

end
