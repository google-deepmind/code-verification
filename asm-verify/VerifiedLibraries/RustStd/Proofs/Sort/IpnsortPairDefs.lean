/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPairPure
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs

/-!
# Public Separation-Logic Specs for Rust 1.98.1 Pair `core::slice::sort::unstable`

Provides stack-need bounds, ancestor-pivot separation-logic resources (`PairAncPivot`,
`ancPivotU32U32Res`, `ancPivotU32UsizeRes`), and all 10 public ProofLib V2 `CallSpec` contracts
for Rust 1.98.1 lexicographic `PartialOrd::lt` unstable sorting of `(u32, u32)` (8-byte) and
`(u32, usize)` (16-byte) slices:

- **`(u32, u32)`**: `heapsortU32U32Spec`, `median3RecU32U32Spec`, `quicksortU32U32Spec`,
  `ipnsortU32U32Spec`.
- **`(u32, usize)`**: `heapsortU32UsizeSpec`, `median3RecU32UsizeSpec`, `sort4StableU32UsizeSpec`,
  `sort8StableU32UsizeSpec`, `quicksortU32UsizeSpec`, `ipnsortU32UsizeSpec`.

All sorting postconditions state `Pure.UnstableSortedByKey` over `u32PairKey` / `u32UsizeKey`.
Kept free of `ProofLib.Arm64.V5` so downstream callers keep minimal public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure

/-! ## 1. Stack-Need Formulas & Ancestor Pivot Resources -/

/-- Exact `≤ 1344`-byte stack bound for `median3_rec` at sample width `n < 2 ^ 60`
    (covering every `len / 8` for 8-byte and 16-byte slices with `8 * len < 2 ^ 64`). -/
theorem median3StackNeed_le_1344 {n : Nat} (hn : n < 2 ^ 60) :
    median3StackNeed n ≤ 1344 := by
  unfold median3StackNeed
  have h := driftsortMedian3Depth_le_20 hn
  omega

/-- Exact `≤ 1408`-byte stack bound for `median3_rec` at sample width `n < 2 ^ 63`. -/
theorem median3StackNeed_le_1408 {n : Nat} (hn : n < 2 ^ 63) :
    median3StackNeed n ≤ 1408 := by
  unfold median3StackNeed
  have h := driftsortMedian3Depth_le_21_of_lt_pow63 hn
  omega

/-- Monotonicity of `median3StackNeed` in the sample width `n`. -/
theorem median3StackNeed_mono_of_le {n m : Nat} (hle : n ≤ m) :
    median3StackNeed n ≤ median3StackNeed m := by
  unfold median3StackNeed
  have h := driftsortMedian3Depth_mono hle
  omega

/-- Stack requirement for `quicksort<(u32, u32)>` (`frameSize = 592`) with budget `limit`,
    slice length `len`, and `memcpy` stack need `memcpyStack`. -/
@[expose] def quicksortU32U32StackNeed (limit len : Nat) (memcpyStack : Nat := 0) : Nat :=
  592 * (limit + 1) + Nat.max (median3StackNeed (len / 8)) memcpyStack

/-- Stack requirement for `quicksort<(u32, usize)>` (`frameSize = 880`) with budget `limit`
    and slice length `len` (incorporating `sort8_stable`'s 48-byte frame and `median3_rec`). -/
@[expose] def quicksortU32UsizeStackNeed (limit len : Nat) : Nat :=
  880 * (limit + 1) + Nat.max 48 (median3StackNeed (len / 8))

/-- Optional ancestor-pivot slot `(ptr, dfrac, rawBytes)` passed in `x2` to pair `quicksort`. -/
abbrev PairAncPivot := Option (BitVec 64 × Dfrac × List (BitVec 8))

/-- Separation-logic resource for an optional `(u32, u32)` ancestor pivot in `x2`. -/
@[expose, reducible] def ancPivotU32U32Res (anc : PairAncPivot) (bs : List (BitVec 8))
    (x2 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x2 = 0#64⌝
  | some (p, dq, abs) =>
    ⌜x2 = p ∧ p ≠ 0#64 ∧ abs.length = 8 ∧
      ∀ x ∈ decodeU32PairSlice bs, u32PairLe (decodeU32PairAt abs 0) x⌝ ∗
    ptsTo p dq abs

/-- Separation-logic resource for an optional `(u32, usize)` ancestor pivot in `x2`. -/
@[expose, reducible] def ancPivotU32UsizeRes (anc : PairAncPivot) (bs : List (BitVec 8))
    (x2 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x2 = 0#64⌝
  | some (p, dq, abs) =>
    ⌜x2 = p ∧ p ≠ 0#64 ∧ abs.length = 16 ∧
      ∀ x ∈ decodeU32UsizeSlice bs, u32UsizeLe (decodeU32UsizeAt abs 0) x⌝ ∗
    ptsTo p dq abs

/-! ## 2. Public `CallSpec` Contracts — `(u32, u32)` -/

/-- `CallSpec` for `core::slice::sort::unstable::heapsort::heapsort<(u32, u32)>(ptr, len)`. -/
@[expose, reducible] def heapsortU32U32Spec (bs : List (BitVec 8)) (len : Nat)
    (mcs : Nat := 0) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun ptr aLen =>
      ⌜aLen = BitVec.ofNat 64 len ∧ bs.length = 8 * len ∧ 8 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs)
    (post := fun ptr _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 8 * len ∧
          UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
        ptsTo ptr .full bs')

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<(u32, u32)>(a, b, c, n) -> ptr`.
    Leaves the slice unmodified and returns a valid pointer `base + 8 * idx` with `lo ≤ idx < hi`. -/
@[expose, reducible] def median3RecU32U32Spec (dq : Dfrac) (base : BitVec 64)
    (bs : List (BitVec 8)) (len lo hi iA iB iC n stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 (8 * iA) ∧
        pB = base + BitVec.ofNat 64 (8 * iB) ∧
        pC = base + BitVec.ofNat 64 (8 * iC) ∧
        aN = BitVec.ofNat 64 n ∧
        bs.length = 8 * len ∧ 8 * len < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        lo ≤ iA ∧ iA < hi ∧ iA + n ≤ hi ∧
        lo ≤ iB ∧ iB < hi ∧ iB + n ≤ hi ∧
        lo ≤ iC ∧ iC < hi ∧ iC + n ≤ hi ∧
        hi ≤ len⌝ ∗
      ptsTo base dq bs)
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜lo ≤ idx ∧ idx < hi ∧ ret = base + BitVec.ofNat 64 (8 * idx)⌝ ∗
        ptsTo base dq bs)

/-- `CallSpec` for `core::slice::sort::unstable::quicksort::quicksort<(u32, u32)>(ptr, len, anc, limit, isLess)`. -/
@[expose, reducible] def quicksortU32U32Spec (bs : List (BitVec 8)) (len : Nat)
    (anc : PairAncPivot) (limit stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun ptr aLen x2 x3 _ =>
      ⌜aLen = BitVec.ofNat 64 len ∧
        x3.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        bs.length = 8 * len ∧
        8 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗
      ancPivotU32U32Res anc bs x2)
    (post := fun ptr _ x2 _ _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 8 * len ∧
          UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
        ptsTo ptr .full bs' ∗
        ancPivotU32U32Res anc bs x2)

/-- `CallSpec` for `core::slice::sort::unstable::ipnsort<(u32, u32)>(ptr, len, isLess)`. -/
@[expose, reducible] def ipnsortU32U32Spec (bs : List (BitVec 8))
    (len stackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := stackNeed)
    (pre := fun ptr aLen _ =>
      ⌜aLen = BitVec.ofNat 64 len ∧ bs.length = 8 * len ∧ 8 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs)
    (post := fun ptr _ _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 8 * len ∧
          UnstableSortedByKey u32PairKey (decodeU32PairSlice bs) (decodeU32PairSlice bs')⌝ ∗
        ptsTo ptr .full bs')

/-! ## 3. Public `CallSpec` Contracts — `(u32, usize)` -/

/-- `CallSpec` for `core::slice::sort::unstable::heapsort::heapsort<(u32, usize)>(ptr, len)`. -/
@[expose, reducible] def heapsortU32UsizeSpec (bs : List (BitVec 8)) (len : Nat)
    (mcs : Nat := 16) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun ptr aLen =>
      ⌜aLen = BitVec.ofNat 64 len ∧ bs.length = 16 * len ∧ 16 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs)
    (post := fun ptr _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 16 * len ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs')⌝ ∗
        ptsTo ptr .full bs')

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<(u32, usize)>(a, b, c, n) -> ptr`.
    Leaves the slice unmodified and returns a valid pointer `base + 16 * idx` with `lo ≤ idx < hi`. -/
@[expose, reducible] def median3RecU32UsizeSpec (dq : Dfrac) (base : BitVec 64)
    (bs : List (BitVec 8)) (len lo hi iA iB iC n stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 (16 * iA) ∧
        pB = base + BitVec.ofNat 64 (16 * iB) ∧
        pC = base + BitVec.ofNat 64 (16 * iC) ∧
        aN = BitVec.ofNat 64 n ∧
        bs.length = 16 * len ∧ 16 * len < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        lo ≤ iA ∧ iA < hi ∧ iA + n ≤ hi ∧
        lo ≤ iB ∧ iB < hi ∧ iB + n ≤ hi ∧
        lo ≤ iC ∧ iC < hi ∧ iC + n ≤ hi ∧
        hi ≤ len⌝ ∗
      ptsTo base dq bs)
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜lo ≤ idx ∧ idx < hi ∧ ret = base + BitVec.ofNat 64 (16 * idx)⌝ ∗
        ptsTo base dq bs)

/-- `CallSpec` for `core::slice::sort::shared::smallsort::sort4_stable<(u32, usize)>(src, dst)`. -/
@[expose, reducible] def sort4StableU32UsizeSpec (dq : Dfrac) (srcBs : List (BitVec 8))
    (mcs : Nat := 0) : CallSpec :=
  .fn2_void (stackNeed := mcs)
    (pre := fun src dst =>
      ⌜srcBs.length = 64⌝ ∗
      ptsTo src dq srcBs ∗
      ptsToUninit dst 64)
    (post := fun src dst =>
      ptsTo src dq srcBs ∗
      ∃ₛ dstBs : List (BitVec 8),
        ⌜dstBs.length = 64 ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice srcBs)
            (decodeU32UsizeSlice dstBs)⌝ ∗
        ptsTo dst .full dstBs)

/-- `CallSpec` for `core::slice::sort::shared::smallsort::sort8_stable<(u32, usize)>(src, dst, scratch)`. -/
@[expose, reducible] def sort8StableU32UsizeSpec (dq : Dfrac) (srcBs : List (BitVec 8))
    (mcs : Nat := 48) : CallSpec :=
  .fn3_void (stackNeed := mcs)
    (pre := fun src dst scratch =>
      ⌜srcBs.length = 128⌝ ∗
      ptsTo src dq srcBs ∗
      ptsToUninit dst 128 ∗
      ptsToUninit scratch 128)
    (post := fun src dst scratch =>
      ptsTo src dq srcBs ∗
      (∃ₛ dstBs : List (BitVec 8),
        ⌜dstBs.length = 128 ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice srcBs)
            (decodeU32UsizeSlice dstBs)⌝ ∗
        ptsTo dst .full dstBs) ∗
      ptsToUninit scratch 128)

/-- `CallSpec` for `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>(ptr, len, anc, limit, isLess)`. -/
@[expose, reducible] def quicksortU32UsizeSpec (bs : List (BitVec 8)) (len : Nat)
    (anc : PairAncPivot) (limit stackNeed : Nat) : CallSpec :=
  .fn5_void (stackNeed := stackNeed)
    (pre := fun ptr aLen x2 x3 _ =>
      ⌜aLen = BitVec.ofNat 64 len ∧
        x3.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        bs.length = 16 * len ∧
        16 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗
      ancPivotU32UsizeRes anc bs x2)
    (post := fun ptr _ x2 _ _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 16 * len ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs')⌝ ∗
        ptsTo ptr .full bs' ∗
        ancPivotU32UsizeRes anc bs x2)

/-- `CallSpec` for `core::slice::sort::unstable::ipnsort<(u32, usize)>(ptr, len, isLess)`. -/
@[expose, reducible] def ipnsortU32UsizeSpec (bs : List (BitVec 8))
    (len stackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := stackNeed)
    (pre := fun ptr aLen _ =>
      ⌜aLen = BitVec.ofNat 64 len ∧ bs.length = 16 * len ∧ 16 * len < 2 ^ 64⌝ ∗
      ptsTo ptr .full bs)
    (post := fun ptr _ _ =>
      ∃ₛ bs' : List (BitVec 8),
        ⌜bs'.length = 16 * len ∧
          UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs')⌝ ∗
        ptsTo ptr .full bs')

end VerifiedLibraries.RustStd.Sort

end
