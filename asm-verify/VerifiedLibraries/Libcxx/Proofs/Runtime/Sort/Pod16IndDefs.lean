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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
import ProofLib.Arm64.IPM

/-!
# `CallSpec` Contracts for LLVM 22 `libc++` 16-Byte Struct Sort (Indirect Function-Pointer Comparator)

Defines the abstract comparator contract (`pod16IndCmpSpec`, `pod16IndCmpV4Spec`) and all 8
placement-generic `CallSpec` contracts for LLVM 22 `libc++` `std::__1::__introsort` and helpers
instantiated on a 16-byte POD struct (`Pod16`) with an indirect comparator `bool (*&)(T, T)`:
- `stdSort4Pod16IndSpec`
- `stdSort5Pod16IndSpec`
- `stdPartLeftPod16IndSpec`
- `stdPartRightPod16IndSpec`
- `stdInsSortIncPod16IndSpec`
- `stdSiftDownPod16IndSpec`
- `stdSortHeapPod16IndSpec`
- `stdIntrosortPod16IndSpec` (general `leftmost` with optional left sentinel)
- `stdIntrosortPod16IndTopSpec` (`leftmost = true`, no sentinel)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Abstract Indirect Comparator Contract (`bool (*)(Pod16, Pod16)`) -/

/-- `CallSpec` for a 16-byte POD comparator `bool cmp(T a, T b)` passed by value in
    `(x0, x1)` and `(x2, x3)` and returning its boolean result in bit 0 of `w0`. -/
@[expose, reducible] def pod16IndCmpSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (cmpStack : Nat) : CallSpec :=
  CallSpec.fn4 (stackNeed := cmpStack)
    (pre := fun a0 a1 b0 b1 =>
      ⌜valid (a0, a1) ∧ valid (b0, b1)⌝ ∗ cmpMem)
    (post := fun a0 a1 b0 b1 r0 =>
      ⌜r0.getLsbD 0 = lt (a0, a1) (b0, b1)⌝ ∗ cmpMem)

/-- ProofLib V5 `V4CallSpec` matching `pod16IndCmpSpec` for `Arm64EnvCtx.withCallInd`. -/
@[expose] def pod16IndCmpV4Spec (ccId : CallConvId)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (cmpStack : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 4 1 (pod16IndCmpSpec lt valid cmpMem cmpStack)

/-- Lift `FnSpecAt` for `pod16IndCmpSpec` to the V4/V5 `V4CallSpec.toCallSpec` shape required
    by `Arm64AbiLowerSoundTermNoTpidrWith` indirect-call soundness. -/
theorem fnSpecAt_toCallSpec_pod16IndCmp {onExit : ProcessOutcome → Prop}
    {cmpFn : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    {cmpMem : SepProp} {cmpStack sn : Nat} (hSn : cmpStack ≤ sn)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit cmpFn
      (V4CallSpec.toCallSpec (CallSig.c 4 1 sn .sysv)
        (pod16IndCmpV4Spec ccId lt valid cmpMem cmpStack)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 4) (nRets := 1) (sn := cmpStack)
    (stackNeed := sn) rfl hSn hCmp (by omega) (by omega)

/-! ## 2. Leaf & Helper `CallSpec`s (Indirect Comparator Family) -/

/-- `CallSpec` for `std::__1::__sort4<..., bool (*&)(T, T), T*>`. -/
@[expose, reducible] def stdSort4Pod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 : Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn5_void (stackNeed := 192 + cmpStack)
    (pre := fun p0 p1 p2 p3 compSlot =>
      ⌜valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3⌝ ∗
      ptsTo p0 .full (pod16Bytes a0) ∗
      ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗
      ptsTo p3 .full (pod16Bytes a3) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun p0 p1 p2 p3 compSlot =>
      ∃ₛ (b0 b1 b2 b3 : Pod16),
        ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy lt [b0, b1, b2, b3]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗
        ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗
        ptsTo p3 .full (pod16Bytes b3) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__sort5<..., bool (*&)(T, T), T*>`. -/
@[expose, reducible] def stdSort5Pod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn6_void (stackNeed := 320 + cmpStack)
    (pre := fun p0 p1 p2 p3 p4 compSlot =>
      ⌜valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 ∧ valid a4⌝ ∗
      ptsTo p0 .full (pod16Bytes a0) ∗
      ptsTo p1 .full (pod16Bytes a1) ∗
      ptsTo p2 .full (pod16Bytes a2) ∗
      ptsTo p3 .full (pod16Bytes a3) ∗
      ptsTo p4 .full (pod16Bytes a4) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun p0 p1 p2 p3 p4 compSlot =>
      ∃ₛ (b0 b1 b2 b3 b4 : Pod16),
        ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧ SortedBy lt [b0, b1, b2, b3, b4]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗
        ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗
        ptsTo p3 .full (pod16Bytes b3) ∗
        ptsTo p4 .full (pod16Bytes b4) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__partition_with_equals_on_left<..., T*, bool (*&)(T, T)>`.
    Pivots on `xs[0]` and returns `first + 16 * r` with `1 ≤ r ≤ n`, `xs'[r - 1] = xs[0]`,
    `xs'[0..r)` all `≤ xs[0]`, and `xs'[r..n)` all strictly `> xs[0]`. -/
@[expose, reducible] def stdPartLeftPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := 80 + cmpStack)
    (pre := fun first last compSlot =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        1 ≤ xs.length ∧ (∀ x ∈ xs, valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot r0 =>
      ∃ₛ (xs' : List Pod16) (r : Nat),
        ⌜1 ≤ r ∧ r ≤ xs'.length ∧
          r0 = first + BitVec.ofNat 64 (16 * r) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hr : r - 1 < xs'.length),
            xs'[r - 1]'hr = xs[0]'h0 ∧
            IsPartLeftResult lt xs' (xs[0]'h0) r)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__partition_with_equals_on_right<..., T*, bool (*&)(T, T)>`.
    Requires `n ≥ 2` and a right guard `∃ m ∈ [1, n), ¬ lt xs[m] xs[0]` for the unguarded
    forward scan; returns `(first + 16 * k, alreadyPart)` with `xs'[k] = xs[0]` and
    `IsPartRightResult lt xs' xs[0] k`. -/
@[expose, reducible] def stdPartRightPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn3_pair (stackNeed := 96 + cmpStack)
    (pre := fun first last compSlot =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        2 ≤ xs.length ∧ (∀ x ∈ xs, valid x) ∧
        (∀ h0 : 0 < xs.length, ∃ m, ∃ hm : m < xs.length,
          1 ≤ m ∧ lt (xs[m]'hm) (xs[0]'h0) = false)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot r0 r1 =>
      ∃ₛ (xs' : List Pod16) (k : Nat) (alreadyPart : Bool),
        ⌜k < xs'.length ∧
          r0 = first + BitVec.ofNat 64 (16 * k) ∧
          r1 = (if alreadyPart then 1#64 else 0#64) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hk : k < xs'.length),
            xs'[k]'hk = xs[0]'h0 ∧
            IsPartRightResult lt xs' (xs[0]'h0) k)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__insertion_sort_incomplete<..., bool (*&)(T, T), T*>`. -/
@[expose, reducible] def stdInsSortIncPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := 592 + cmpStack)
    (pre := fun first last compSlot =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧ (∀ x ∈ xs, valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot r0 =>
      ∃ₛ (xs' : List Pod16) (done : Bool),
        ⌜xs'.Perm xs ∧
          r0 = (if done then 1#64 else 0#64) ∧
          (done = true → SortedBy lt xs')⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__sift_down<..., false, bool (*&)(T, T), T*>`.
    Takes `(first, compSlot, len, startIdx)` with `startIdx < len = xs.length` and
    `IsMaxHeapFrom lt xs (startIdx + 1) xs.length`, establishing `IsMaxHeapFrom lt xs' startIdx xs'.length`. -/
@[expose, reducible] def stdSiftDownPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (startIdx : Nat) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn4_void (stackNeed := 96 + cmpStack)
    (pre := fun first compSlot lenArg startArg =>
      ⌜lenArg = BitVec.ofNat 64 xs.length ∧
        startArg = BitVec.ofNat 64 startIdx ∧
        startIdx < xs.length ∧
        IsMaxHeapFrom lt xs (startIdx + 1) xs.length ∧
        (∀ x ∈ xs, valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first compSlot _lenArg _startArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ IsMaxHeapFrom lt xs' startIdx xs'.length⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- `CallSpec` for `std::__1::__sort_heap<..., bool (*&)(T, T), T*>`.
    Sorts a valid max-heap `xs` in place. -/
@[expose, reducible] def stdSortHeapPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 112 + cmpStack)
    (pre := fun first last compSlot =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        IsMaxHeap lt xs xs.length ∧
        (∀ x ∈ xs, valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ SortedBy lt xs'⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-! ## 3. `__introsort` `CallSpec`s (Inductive & Top-Level) -/

/-- Closed-form stack requirement for `Pod16Ind` `__introsort` at recursion depth `depth`. -/
@[expose] def pod16IndIntrosortStack (depth cmpStack : Nat) : Nat :=
  592 + 192 * depth + cmpStack

/-- Inductive `CallSpec` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`.
    When `leftmost = false`, requires a valid left sentinel `sentVal` at `first - 16`
    satisfying `∀ x ∈ xs, lt x sentVal = false`. -/
@[expose, reducible] def stdIntrosortPod16IndSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : Pod16) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn5_void (stackNeed := pod16IndIntrosortStack depth cmpStack)
    (pre := fun first last compSlot depthArg lmArg =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        depthArg = BitVec.ofNat 64 depth ∧
        depth < 2 ^ 64 ∧
        lmArg.getLsbD 0 = leftmost ∧
        (∀ x ∈ xs, valid x) ∧
        (leftmost = false → valid sentVal ∧ ∀ x ∈ xs, lt x sentVal = false)⌝ ∗
      (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot _depthArg _lmArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ SortedBy lt xs'⌝ ∗
        (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- Top-level `CallSpec` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`
    called with `leftmost = true` (no left sentinel required). -/
@[expose, reducible] def stdIntrosortPod16IndTopSpec
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (cmpStack : Nat) : CallSpec :=
  CallSpec.fn5_void (stackNeed := pod16IndIntrosortStack depth cmpStack)
    (pre := fun first last compSlot depthArg lmArg =>
      ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
        depthArg = BitVec.ofNat 64 depth ∧
        depth < 2 ^ 64 ∧
        lmArg.getLsbD 0 = true ∧
        (∀ x ∈ xs, valid x)⌝ ∗
      ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (post := fun first _last compSlot _depthArg _lmArg =>
      ∃ₛ (xs' : List Pod16),
        ⌜xs'.Perm xs ∧ SortedBy lt xs'⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

end VerifiedLibraries.Libcxx.Sort

end
