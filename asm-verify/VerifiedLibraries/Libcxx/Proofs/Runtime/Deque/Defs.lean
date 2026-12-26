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
public import VerifiedLibraries.Libcxx.Proofs.Containers.DequeAt

/-!
# Shared `CallSpec` & `V4CallSpec` Contracts for LLVM 22 `libc++` `<deque>`

Defines the shared allocator-parametric ProofLib V2 `CallSpec`s, ProofLib V5 `V4CallSpec`s, and
`FnSpecAt` lifting lemmas for LLVM 22 `libc++` `std::__1::__split_buffer<T*>` and
`std::__1::deque<T>`:
1. Pure capacity & front-spare transition functions (`splitBufGrowCap`,
   `splitBufEmplaceBackNextFront`, `splitBufEmplaceFrontNextCap`,
   `splitBufEmplaceFrontNextFront`, `dequeAddBackCapNextMapCap`) and minimal exact-size
   `operator new` / sized `operator delete` `AbiSpec`s (`dequeNewSpec`, `dequeDeleteSizedSpec`).
2. `std::__1::__split_buffer<T*>::emplace_back` (`fn2_void` `(sbPtr, valPtr)`):
   - `splitBufPtrEmplaceBackFastSpec` (`stackNeed := 80`, back spare available)
   - `splitBufPtrEmplaceBackNoReallocSpec` (`stackNeed := 80 + memmoveStack`, `blocks.length < mapCap`)
   plus `V4CallSpec` wrappers and `FnSpecAt` lifting theorems.
   (Note: LLVM 22.1.8's `__split_buffer::emplace_back` caches `__end` before reallocating and does
   not refresh it after swapping on the `blocks.length = mapCap` branch, so only the sound
   `blocks.length < mapCap` `Fast` and `NoRealloc` specs are exported; `std::deque` never invokes
   `emplace_back` at full map capacity.)
3. `std::__1::__split_buffer<T*>::emplace_front` (`fn2_void` `(sbPtr, valPtr)`):
   - `splitBufPtrEmplaceFrontFastSpec` (`stackNeed := 80`, `0 < frontSpare`)
   - `splitBufPtrEmplaceFrontNoReallocSpec` (`stackNeed := 80 + memmoveStack`, `blocks.length < mapCap`)
   - `splitBufPtrEmplaceFrontSpec` (`stackNeed := 80 + max memmoveStack (max newStack delStack)`, all 3 paths; `emplace_front` re-reads `begin()` after swapping so reallocation is sound)
   plus `V4CallSpec` wrappers and `FnSpecAt` lifting theorems.
4. `std::__1::deque<T>::__add_back_capacity()` (`fn1_void` `(deqPtr)`):
   - `dequeAddBackCapSpec` (`CxxDequeAtRaw` pre/post guaranteeing strict back spare capacity
     `startIdx' + xs.length < dequeBlockCap elemSize * blocks'.length` and `DequeLayoutWf`)
   - `dequeAddBackCapAtSpec` (`CxxDequeAt`-packing corollary spec) and `fnSpecAt_dequeAddBackCapAt_of_raw`,
   plus `V4CallSpec` wrappers and `FnSpecAt` lifting theorems.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure

/-! ## 1. Pure Capacity Transitions & Minimal Allocator `AbiSpec`s -/

/-- Reallocated map capacity computed by `std::__split_buffer<T*>::emplace_{back,front}` and
    `std::deque<T>::__add_back_capacity`: `1` when `mapCap = 0`, else `2 * mapCap`. -/
@[expose] def splitBufGrowCap (mapCap : Nat) : Nat :=
  if mapCap = 0 then 1 else 2 * mapCap

/-- Exact post-call `frontSpare` of `std::__split_buffer<T*>::emplace_back`:
    unchanged on the fast path (`frontSpare + numBlocks < mapCap`) and shifted left by
    `(frontSpare + 1) / 2` on the in-place shift path (`numBlocks < mapCap`). -/
@[expose] def splitBufEmplaceBackNextFront (mapCap frontSpare numBlocks : Nat) : Nat :=
  if frontSpare + numBlocks < mapCap then frontSpare
  else if numBlocks < mapCap then frontSpare - (frontSpare + 1) / 2
  else splitBufGrowCap mapCap / 4

/-- Post-call map capacity of `std::__split_buffer<T*>::emplace_front`. -/
@[expose] def splitBufEmplaceFrontNextCap (mapCap numBlocks : Nat) : Nat :=
  if numBlocks < mapCap then mapCap else splitBufGrowCap mapCap

/-- Exact post-call `frontSpare` of `std::__split_buffer<T*>::emplace_front`:
    `frontSpare - 1` on the fast path (`0 < frontSpare`), `(mapCap - numBlocks + 1) / 2 - 1` on
    the in-place shift-right path (`frontSpare = 0`, `numBlocks < mapCap`), and
    `(splitBufGrowCap mapCap + 3) / 4 - 1` on reallocation. -/
@[expose] def splitBufEmplaceFrontNextFront (mapCap frontSpare numBlocks : Nat) : Nat :=
  if 0 < frontSpare then frontSpare - 1
  else if numBlocks < mapCap then (mapCap - numBlocks + 1) / 2 - 1
  else (splitBufGrowCap mapCap + 3) / 4 - 1

/-- Post-call map capacity of `std::__1::deque<T>::__add_back_capacity()`: unchanged when rotating
    a front spare block (`B ≤ startIdx`) or when `numBlocks < mapCap`, else `splitBufGrowCap mapCap`. -/
@[expose] def dequeAddBackCapNextMapCap (B mapCap numBlocks startIdx : Nat) : Nat :=
  if B ≤ startIdx ∨ numBlocks < mapCap then mapCap else splitBufGrowCap mapCap

/-- Minimal exact-size `operator new(size_t)` (`_Znwm`) `AbiSpec` for `<deque>` map/block
    allocation. -/
@[expose] def dequeNewSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (sz newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗ allocPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + sz ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 sz ∗
    block rb'.x0 sz ∗
    allocPost

/-- Minimal exact-block sized `operator delete(void*, size_t)` (`_ZdlPvm`) `AbiSpec` for
    `<deque>` map deallocation. -/
@[expose] def dequeDeleteSizedSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sz delStack : Nat) : AbiSpec where
  stackNeed := delStack
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr sz ∗
    block ptr sz ∗
    allocPre
  post := fun _ _ => allocPost

/-! ## 2. `std::__1::__split_buffer<T*>::emplace_back` Specs (`CallSpec` & `V4CallSpec`) -/

/-- Fast-path `CallSpec` (`stackNeed := 80`) for `std::__1::__split_buffer<T*>::emplace_back`
    when back spare capacity is already available (`frontSpare + blocks.length < mapCap`). -/
@[expose] def splitBufPtrEmplaceBackFastSpec
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 80)
    (pre := fun sbPtr valPtr =>
      ⌜frontSpare + blocks.length < mapCap⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk)
    (post := fun sbPtr valPtr =>
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare (blocks ++ [newBlk]) ∗
      ptsToU64 valPtr dqVal newBlk)

/-- No-reallocation `CallSpec` (`stackNeed := 80 + memmoveStack`) for
    `std::__1::__split_buffer<T*>::emplace_back` covering both the fast path and the in-place
    shift-left path (`blocks.length < mapCap ∧ mapCap < 2 ^ 59`). -/
@[expose] def splitBufPtrEmplaceBackNoReallocSpec
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 80 + memmoveStack)
    (pre := fun sbPtr valPtr =>
      ⌜blocks.length < mapCap ∧ mapCap < 2 ^ 59⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk)
    (post := fun sbPtr valPtr =>
      let frontSpare' := splitBufEmplaceBackNextFront mapCap frontSpare blocks.length
      ⌜frontSpare' + (blocks.length + 1) ≤ mapCap⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare' (blocks ++ [newBlk]) ∗
      ptsToU64 valPtr dqVal newBlk)

/-- ProofLib V5 `V4CallSpec` matching `splitBufPtrEmplaceBackFastSpec`. -/
@[expose] def splitBufPtrEmplaceBackFastV4Spec (ccId : CallConvId)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 0
    (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk)

/-- Lift `FnSpecAt` for `splitBufPtrEmplaceBackFastSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_splitBufPtrEmplaceBackFast {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {sn : Nat} (hSn : 80 ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (splitBufPtrEmplaceBackFastV4Spec ccId block mapFirst mapCap frontSpare blocks dqVal newBlk)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 0) (sn := 80)
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

/-- ProofLib V5 `V4CallSpec` matching `splitBufPtrEmplaceBackNoReallocSpec`. -/
@[expose] def splitBufPtrEmplaceBackNoReallocV4Spec (ccId : CallConvId)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 0
    (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
      memmoveStack)

/-- Lift `FnSpecAt` for `splitBufPtrEmplaceBackNoReallocSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_splitBufPtrEmplaceBackNoRealloc {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {memmoveStack sn : Nat}
    (hSn : 80 + memmoveStack ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (splitBufPtrEmplaceBackNoReallocV4Spec ccId block mapFirst mapCap frontSpare blocks
          dqVal newBlk memmoveStack)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 0) (sn := 80 + memmoveStack)
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

/-! ## 3. `std::__1::__split_buffer<T*>::emplace_front` Specs (`CallSpec` & `V4CallSpec`) -/

/-- Fast-path `CallSpec` (`stackNeed := 80`) for `std::__1::__split_buffer<T*>::emplace_front`
    when front spare capacity is already available (`0 < frontSpare`). -/
@[expose] def splitBufPtrEmplaceFrontFastSpec
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 80)
    (pre := fun sbPtr valPtr =>
      ⌜0 < frontSpare⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk)
    (post := fun sbPtr valPtr =>
      CxxSplitBufferAt block sbPtr mapFirst mapCap (frontSpare - 1) (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk)

/-- No-reallocation `CallSpec` (`stackNeed := 80 + memmoveStack`) for
    `std::__1::__split_buffer<T*>::emplace_front` covering both the fast path and the in-place
    shift-right path (`blocks.length < mapCap ∧ mapCap < 2 ^ 59`). -/
@[expose] def splitBufPtrEmplaceFrontNoReallocSpec
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 80 + memmoveStack)
    (pre := fun sbPtr valPtr =>
      ⌜blocks.length < mapCap ∧ mapCap < 2 ^ 59⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk)
    (post := fun sbPtr valPtr =>
      let frontSpare' := splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length
      ⌜frontSpare' + (blocks.length + 1) ≤ mapCap⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare' (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk)

/-- Full 3-path allocator-parametric `CallSpec` (`stackNeed := 80 + max memmoveStack (max newStack delStack)`)
    for `std::__1::__split_buffer<T*>::emplace_front` (fast path, in-place shift-right, and
    reallocating growth). -/
@[expose] def splitBufPtrEmplaceFrontSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (memmoveStack newStack delStack : Nat) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 80 + Nat.max memmoveStack (Nat.max newStack delStack))
    (pre := fun sbPtr valPtr =>
      ⌜mapCap < 2 ^ 59⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk ∗
      allocPre)
    (post := fun sbPtr valPtr =>
      let mapCap' := splitBufEmplaceFrontNextCap mapCap blocks.length
      let frontSpare' := splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length
      ∃ₛ (mapFirst' : BitVec 64),
        ⌜frontSpare' + (blocks.length + 1) ≤ mapCap' ∧
          (blocks.length < mapCap → mapFirst' = mapFirst)⌝ ∗
        CxxSplitBufferAt block sbPtr mapFirst' mapCap' frontSpare' (newBlk :: blocks) ∗
        ptsToU64 valPtr dqVal newBlk ∗
        allocPost)

/-- ProofLib V5 `V4CallSpec` matching `splitBufPtrEmplaceFrontFastSpec`. -/
@[expose] def splitBufPtrEmplaceFrontFastV4Spec (ccId : CallConvId)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 0
    (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk)

/-- Lift `FnSpecAt` for `splitBufPtrEmplaceFrontFastSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_splitBufPtrEmplaceFrontFast {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {sn : Nat} (hSn : 80 ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (splitBufPtrEmplaceFrontFastV4Spec ccId block mapFirst mapCap frontSpare blocks dqVal newBlk)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 0) (sn := 80)
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

/-- ProofLib V5 `V4CallSpec` matching `splitBufPtrEmplaceFrontNoReallocSpec`. -/
@[expose] def splitBufPtrEmplaceFrontNoReallocV4Spec (ccId : CallConvId)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 0
    (splitBufPtrEmplaceFrontNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
      memmoveStack)

/-- Lift `FnSpecAt` for `splitBufPtrEmplaceFrontNoReallocSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_splitBufPtrEmplaceFrontNoRealloc {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {memmoveStack sn : Nat}
    (hSn : 80 + memmoveStack ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (splitBufPtrEmplaceFrontNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (splitBufPtrEmplaceFrontNoReallocV4Spec ccId block mapFirst mapCap frontSpare blocks
          dqVal newBlk memmoveStack)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 0) (sn := 80 + memmoveStack)
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

/-- ProofLib V5 `V4CallSpec` matching `splitBufPtrEmplaceFrontSpec`. -/
@[expose] def splitBufPtrEmplaceFrontV4Spec (ccId : CallConvId)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (memmoveStack newStack delStack : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 2 0
    (splitBufPtrEmplaceFrontSpec block allocPre allocPost mapFirst mapCap frontSpare blocks
      dqVal newBlk memmoveStack newStack delStack)

/-- Lift `FnSpecAt` for `splitBufPtrEmplaceFrontSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_splitBufPtrEmplaceFront {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {block : BitVec 64 → Nat → SepProp}
    {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {memmoveStack newStack delStack sn : Nat}
    (hSn : 80 + Nat.max memmoveStack (Nat.max newStack delStack) ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (splitBufPtrEmplaceFrontSpec block allocPre allocPost mapFirst mapCap frontSpare blocks
        dqVal newBlk memmoveStack newStack delStack)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 2 0 sn .sysv)
        (splitBufPtrEmplaceFrontV4Spec ccId block allocPre allocPost mapFirst mapCap frontSpare
          blocks dqVal newBlk memmoveStack newStack delStack)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 2) (nRets := 0)
    (sn := 80 + Nat.max memmoveStack (Nat.max newStack delStack))
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

/-! ## 4. `std::__1::deque<T>::__add_back_capacity()` Specs (`CallSpec` & `V4CallSpec`) -/

/-- Allocator- and element-parametric `CallSpec` (`fn1_void`, `x0 = deqPtr`,
    `stackNeed := 112 + max (80 + memmoveStack) (max newStack delStack)`) for
    `std::__1::deque<T>::__add_back_capacity()`, guaranteeing strictly positive back spare capacity
    (`startIdx' + xs.length < dequeBlockCap elemSize * blocks'.length`) and `DequeLayoutWf` on
    return. -/
@[expose] def dequeAddBackCapSpec {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (memmoveStack newStack delStack : Nat) : CallSpec :=
  CallSpec.fn1_void
    (stackNeed := 112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack))
    (pre := fun deqPtr =>
      ⌜mapCap < 2 ^ 59⌝ ∗
      CxxDequeAtRaw block elemSize elemRep deqPtr mapFirst mapCap frontSpare startIdx blocks xs ∗
      allocPre)
    (post := fun deqPtr =>
      ∃ₛ (mapFirst' : BitVec 64) (mapCap' frontSpare' startIdx' : Nat)
         (blocks' : List (BitVec 64)),
        ⌜startIdx' + xs.length < dequeBlockCap elemSize * blocks'.length ∧
          DequeLayoutWf (dequeBlockCap elemSize) mapCap' frontSpare' blocks'.length startIdx' xs.length ∧
          mapCap' = dequeAddBackCapNextMapCap (dequeBlockCap elemSize) mapCap blocks.length startIdx ∧
          blocks'.length =
            (if dequeBlockCap elemSize ≤ startIdx then blocks.length else blocks.length + 1) ∧
          startIdx' =
            (if dequeBlockCap elemSize ≤ startIdx then startIdx - dequeBlockCap elemSize else startIdx)⌝ ∗
        CxxDequeAtRaw block elemSize elemRep deqPtr mapFirst' mapCap' frontSpare' startIdx' blocks' xs ∗
        allocPost)

/-- Existential `CxxDequeAt`-packing corollary `CallSpec` for
    `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapAtSpec {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (memmoveStack newStack delStack : Nat) : CallSpec :=
  CallSpec.fn1_void
    (stackNeed := 112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack))
    (pre := fun deqPtr =>
      ⌜mapCap < 2 ^ 59⌝ ∗
      CxxDequeAtRaw block elemSize elemRep deqPtr mapFirst mapCap frontSpare startIdx blocks xs ∗
      allocPre)
    (post := fun deqPtr =>
      CxxDequeAt block elemSize elemRep deqPtr xs ∗ allocPost)

/-- Pack `dequeAddBackCapSpec` into the existential `dequeAddBackCapAtSpec`. -/
theorem fnSpecAt_dequeAddBackCapAt_of_raw {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp}
    {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α}
    {memmoveStack newStack delStack : Nat}
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)) :
    ctx ⊢ FnSpecAt onExit addr
      (dequeAddBackCapAtSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) := by
  have hOk := abiCallOk_of_fnSpecAt hFn
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => ?_) hOk
  simp only [CallSpec.toAbiSpec, dequeAddBackCapSpec, dequeAddBackCapAtSpec, CallSpec.fn1_void,
    CallSig.readArgs, CallSig.readRets]
  refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun _ => sepExists_elim fun _ => pure_sepConj_elim_left fun _ => ?_
  exact sepConj_mono_left allocPost cxxDequeAt_of_raw

/-- ProofLib V5 `V4CallSpec` matching `dequeAddBackCapSpec`. -/
@[expose] def dequeAddBackCapV4Spec (ccId : CallConvId) {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (memmoveStack newStack delStack : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact ccId 1 0
    (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
      startIdx blocks xs memmoveStack newStack delStack)

/-- Lift `FnSpecAt` for `dequeAddBackCapSpec` to the V5 `V4CallSpec.toCallSpec` shape. -/
theorem fnSpecAt_toCallSpec_dequeAddBackCap {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep : BitVec 64 → α → SepProp}
    {allocPre allocPost : SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α}
    {memmoveStack newStack delStack sn : Nat}
    (hSn : 112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack) ≤ sn)
    (hFn : ctx ⊢ FnSpecAt onExit addr
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack)) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 1 0 sn .sysv)
        (dequeAddBackCapV4Spec ccId block elemSize elemRep allocPre allocPost mapFirst mapCap
          frontSpare startIdx blocks xs memmoveStack newStack delStack)) :=
  fnSpecAt_ofCallSpecExact (ccId := ccId) (nArgs := 1) (nRets := 0)
    (sn := 112 + Nat.max (80 + memmoveStack) (Nat.max newStack delStack))
    (stackNeed := sn) rfl hSn hFn (by omega) (by omega)

end VerifiedLibraries.Libcxx.Deque
