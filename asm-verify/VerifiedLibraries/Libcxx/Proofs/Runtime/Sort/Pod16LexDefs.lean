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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
import ProofLib.Arm64.IPM

/-!
# `CallSpec` Contracts for LLVM 22 `libc++` 16-Byte Slice Sort (Inlined Lexicographical Comparator)

Defines all 9 placement-generic `CallSpec` contracts for LLVM 22 `libc++` `std::__1::__introsort`
and helpers instantiated on a 16-byte `(data, len)` byte-slice struct (`Pod16`) with an inlined
unsigned bytewise lexicographical `std::__1::__less<void, void>&` comparator over an abstract
read-only `SliceBytesReader`:
- `stdSort3Pod16LexSpec`
- `stdSort4Pod16LexSpec`
- `stdSort5Pod16LexSpec`
- `stdPartLeftPod16LexSpec`
- `stdPartRightPod16LexSpec`
- `stdInsSortIncPod16LexSpec`
- `stdSiftDownPod16LexSpec`
- `stdPopHeapPod16LexSpec`
- `stdIntrosortPod16LexSpec` (general `leftmost` with optional left sentinel)
- `stdIntrosortPod16LexTopSpec` (`leftmost = true`, no sentinel)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open AtomSep
open AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Leaf & Helper `CallSpec`s (Inlined Lexicographical Comparator Family) -/

/-- `CallSpec` for `std::__1::__sort3<..., __less<void, void>&, Slice16*>`.
    All callers ignore the swap-indicator return bit (`w0`), so exported as `fn4_void`
    matching tail-call compatibility with `__introsort`. -/
@[expose, reducible] def stdSort3Pod16LexSpec
    (reader : SliceBytesReader) (a0 a1 a2 : Pod16) : CallSpec :=
  CallSpec.fn4_void (stackNeed := 80)
    (pre := fun p0 p1 p2 _comp =>
      ⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2⌝ ∗
      ptsTo p0 .full (pod16Bytes a0) ∗
      ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗ reader.mem)
    (post := fun p0 p1 p2 _comp =>
      ∃ₛ (b0 b1 b2 : Pod16),
        ⌜[b0, b1, b2].Perm [a0, a1, a2] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗
        ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗ reader.mem)

/-- `CallSpec` for `std::__1::__sort4<..., __less<void, void>&, Slice16*>`. -/
@[expose, reducible] def stdSort4Pod16LexSpec
    (reader : SliceBytesReader) (a0 a1 a2 a3 : Pod16) : CallSpec :=
  CallSpec.fn5_void (stackNeed := 176)
    (pre := fun p0 p1 p2 p3 _comp =>
      ⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3⌝ ∗
      ptsTo p0 .full (pod16Bytes a0) ∗
      ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗
      ptsTo p3 .full (pod16Bytes a3) ∗ reader.mem)
    (post := fun p0 p1 p2 p3 _comp =>
      ∃ₛ (b0 b1 b2 b3 : Pod16),
        ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy reader.lexLt [b0, b1, b2, b3]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗
        ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗
        ptsTo p3 .full (pod16Bytes b3) ∗ reader.mem)

/-- `CallSpec` for `std::__1::__sort5<..., __less<void, void>&, Slice16*>`. -/
@[expose, reducible] def stdSort5Pod16LexSpec
    (reader : SliceBytesReader) (a0 a1 a2 a3 a4 : Pod16) : CallSpec :=
  CallSpec.fn6_void (stackNeed := 304)
    (pre := fun p0 p1 p2 p3 p4 _comp =>
      ⌜reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3 ∧ reader.valid a4⌝ ∗
      ptsTo p0 .full (pod16Bytes a0) ∗
      ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗
      ptsTo p3 .full (pod16Bytes a3) ∗
      ptsTo p4 .full (pod16Bytes a4) ∗ reader.mem)
    (post := fun p0 p1 p2 p3 p4 _comp =>
      ∃ₛ (b0 b1 b2 b3 b4 : Pod16),
        ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧
          SortedBy reader.lexLt [b0, b1, b2, b3, b4]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗
        ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗
        ptsTo p3 .full (pod16Bytes b3) ∗
        ptsTo p4 .full (pod16Bytes b4) ∗ reader.mem)

/-- `CallSpec` for `std::__1::__partition_with_equals_on_left<..., Slice16*, __less<void, void>&>`. -/
@[expose, reducible] def stdPartLeftPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) : CallSpec :=
  CallSpec.fn3 (stackNeed := 16)
    (pre := fun first last _comp =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        1 ≤ xs.length ∧ (∀ x ∈ xs, reader.valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp r0 =>
      ∃ₛ (xs' : List Pod16) (r : Nat),
        ⌜1 ≤ r ∧ r ≤ xs'.length ∧
          r0 = first + BitVec.ofNat 64 (16 * r) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hr : r - 1 < xs'.length),
            xs'[r - 1]'hr = xs[0]'h0 ∧
            IsPartLeftResult reader.lexLt xs' (xs[0]'h0) r)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- `CallSpec` for `std::__1::__partition_with_equals_on_right<..., Slice16*, __less<void, void>&>`. -/
@[expose, reducible] def stdPartRightPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) : CallSpec :=
  CallSpec.fn3_pair (stackNeed := 16)
    (pre := fun first last _comp =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        2 ≤ xs.length ∧ (∀ x ∈ xs, reader.valid x) ∧
        (∀ h0 : 0 < xs.length, ∃ m, ∃ hm : m < xs.length,
          1 ≤ m ∧ reader.lexLt (xs[m]'hm) (xs[0]'h0) = false)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp r0 r1 =>
      ∃ₛ (xs' : List Pod16) (k : Nat) (alreadyPart : Bool),
        ⌜k < xs'.length ∧
          r0 = first + BitVec.ofNat 64 (16 * k) ∧
          r1 = (if alreadyPart then 1#64 else 0#64) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hk : k < xs'.length),
            xs'[k]'hk = xs[0]'h0 ∧
            IsPartRightResult reader.lexLt xs' (xs[0]'h0) k)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- `CallSpec` for `std::__1::__insertion_sort_incomplete<..., __less<void, void>&, Slice16*>`. -/
@[expose, reducible] def stdInsSortIncPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) : CallSpec :=
  CallSpec.fn3 (stackNeed := 368)
    (pre := fun first last _comp =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧ (∀ x ∈ xs, reader.valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp r0 =>
      ∃ₛ (xs' : List Pod16) (done : Bool),
        ⌜xs'.Perm xs ∧
          r0 = (if done then 1#64 else 0#64) ∧
          (done = true → SortedBy reader.lexLt xs')⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- `CallSpec` for `std::__1::__sift_down<..., false, __less<void, void>&, Slice16*>`. -/
@[expose, reducible] def stdSiftDownPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) (startIdx : Nat) : CallSpec :=
  CallSpec.fn4_void (stackNeed := 0)
    (pre := fun first _comp lenArg startArg =>
      ⌜lenArg = BitVec.ofNat 64 xs.length ∧
        startArg = BitVec.ofNat 64 startIdx ∧
        startIdx < xs.length ∧
        IsMaxHeapFrom reader.lexLt xs (startIdx + 1) xs.length ∧
        (∀ x ∈ xs, reader.valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _comp _lenArg _startArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ IsMaxHeapFrom reader.lexLt xs' startIdx xs'.length⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- `CallSpec` for `std::__1::__pop_heap<..., __less<void, void>&, Slice16*>`.
    Takes `(first, last, _comp, len)` with `2 ≤ len = xs.length`, `last = first + 16 * len`,
    and `IsMaxHeap reader.lexLt xs len`; places `xs[0]` at `xs'[len - 1]` and restores
    `IsMaxHeap reader.lexLt xs' (len - 1)` on the prefix. -/
@[expose, reducible] def stdPopHeapPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) : CallSpec :=
  CallSpec.fn4_void (stackNeed := 16)
    (pre := fun first last _comp lenArg =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        lenArg = BitVec.ofNat 64 xs.length ∧
        2 ≤ xs.length ∧
        IsMaxHeap reader.lexLt xs xs.length ∧
        (∀ x ∈ xs, reader.valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp _lenArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧
          IsMaxHeap reader.lexLt xs' (xs'.length - 1) ∧
          (∀ (h0 : 0 < xs.length) (hl : xs'.length - 1 < xs'.length),
            xs'[xs'.length - 1]'hl = xs[0]'h0)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-! ## 2. `__introsort` `CallSpec`s (Inductive & Top-Level) -/

/-- Closed-form stack requirement for `Pod16Lex` `__introsort` at recursion depth `depth`. -/
@[expose] def pod16LexIntrosortStack (depth : Nat) : Nat :=
  368 + 112 * depth

/-- Inductive `CallSpec` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`. -/
@[expose, reducible] def stdIntrosortPod16LexSpec
    (reader : SliceBytesReader) (xs : List Pod16) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : Pod16) : CallSpec :=
  CallSpec.fn5_void (stackNeed := pod16LexIntrosortStack depth)
    (pre := fun first last _comp depthArg lmArg =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        depthArg = BitVec.ofNat 64 depth ∧
        depth < 2 ^ 64 ∧
        lmArg.getLsbD 0 = leftmost ∧
        (∀ x ∈ xs, reader.valid x) ∧
        (leftmost = false → reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false)⌝ ∗
      (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp _depthArg _lmArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ SortedBy reader.lexLt xs'⌝ ∗
        (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

/-- Top-level `CallSpec` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`
    called with `leftmost = true` (no left sentinel required). -/
@[expose, reducible] def stdIntrosortPod16LexTopSpec
    (reader : SliceBytesReader) (xs : List Pod16) (depth : Nat) : CallSpec :=
  CallSpec.fn5_void (stackNeed := pod16LexIntrosortStack depth)
    (pre := fun first last _comp depthArg lmArg =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        depthArg = BitVec.ofNat 64 depth ∧
        depth < 2 ^ 64 ∧
        lmArg.getLsbD 0 = true ∧
        (∀ x ∈ xs, reader.valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem)
    (post := fun first _last _comp _depthArg _lmArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ SortedBy reader.lexLt xs'⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)

end VerifiedLibraries.Libcxx.Sort

end
