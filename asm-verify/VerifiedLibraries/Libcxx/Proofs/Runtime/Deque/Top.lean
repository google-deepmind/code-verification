/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.SplitBufferBack
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.SplitBufferFront
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.AddBackCap
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove

/-!
# Verified LLVM 22 `libc++` `std::deque` Runtime Templates (`VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Top`)

Umbrella module re-exporting canonical byte-matched `CodeAtom` templates, shared `CallSpec` /
`V4CallSpec` contracts, and ProofLib V5 Tier 0 (`MidProg`) machine-code proofs for LLVM 22 `libc++`
`std::__1::__split_buffer<T*>::emplace_{back,front}` and `std::__1::deque<T>::__add_back_capacity`,
together with turnkey bundled theorems (`libcxx_deque_add_back_capacity_std_bundled_*` and
`libcxx_deque_add_back_capacity_std_cxxAbi_bundled_*`) that wire all four internal
`__split_buffer<T*>` callees (`ebLval`, `ebRval`, `efLval`, `efRval`) directly from their
byte-matched carved `CodeAtom`s.

Only `ebLval` (`emplace_back(T*&)`) exercises the in-place shift-left `memmove` path (requiring
`SplitBufPtrEmplaceBackLiveVeneersLoaded` and `memmoveInBufSpec`); `ebRval`, `efLval`, and `efRval`
are called strictly on their zero-callee, zero-veneer fast paths.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust

public section

/-- Bundled allocator-parametric `FnSpecAt` contract for `std::__1::deque<T>::__add_back_capacity`
    covering all 7 standard canonical element sizes (`8, 16, 24, 32, 40, 48, 64` bytes), wiring
    all four internal `__split_buffer<T*>::emplace_{back,front}` callees (`ebLval`, `ebRval`,
    `efLval`, `efRval`) automatically from their byte-matched carved `CodeAtom`s. -/
theorem libcxx_deque_add_back_capacity_std_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type}
    {real ebLvalAtom ebRvalAtom efLvalAtom efRvalAtom : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget
      ebLvalThrow ebRvalThrow efLvalThrow efRvalThrow : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (hMatchEbLval : isSplitBufPtrEmplaceBackAtom ebLvalAtom ebLvalThrow = true)
    (hMatchEbRval : isSplitBufPtrEmplaceBackAtom ebRvalAtom ebRvalThrow = true)
    (hMatchEfLval : isSplitBufPtrEmplaceFrontAtom efLvalAtom efLvalThrow = true)
    (hMatchEfRval : isSplitBufPtrEmplaceFrontAtom efRvalAtom efRvalThrow = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hCodeEbLval : ctx ⊢ CodeAtomLoaded ebLvalAtom pl)
    (hVenEbLval : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded ebLvalAtom pl)
    (hCodeEbRval : ctx ⊢ CodeAtomLoaded ebRvalAtom pl)
    (hCodeEfLval : ctx ⊢ CodeAtomLoaded efLvalAtom pl)
    (hCodeEfRval : ctx ⊢ CodeAtomLoaded efRvalAtom pl)
    (hMemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hAddrEbLval : pl.targetBase ebLval = pl.atomAddr ebLvalAtom.id := by rfl)
    (hAddrEbRval : pl.targetBase ebRval = pl.atomAddr ebRvalAtom.id := by rfl)
    (hAddrEfLval : pl.targetBase efLval = pl.atomAddr efLvalAtom.id := by rfl)
    (hAddrEfRval : pl.targetBase efRval = pl.atomAddr efRvalAtom.id := by rfl)
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack) :=
  libcxx_deque_add_back_capacity_std_fnSpecAt elemSize hStd hMatch block elemRep allocPre
    allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx blocks xs memmoveStack
    newStack delStack hCode hVen
    (fun fs' bs' blk => by
      rw [hAddrEbLval]
      exact libcxx_splitBufPtr_emplace_back_noRealloc_fnSpecAt hMatchEbLval block mapFirst mapCap
        fs' bs' .full blk memmoveStack hCodeEbLval hVenEbLval (fun _ => hMemmove))
    (fun bNew => by
      rw [hAddrEbRval]
      exact libcxx_splitBufPtr_emplace_back_fast_fnSpecAt hMatchEbRval block mapFirst mapCap
        frontSpare blocks .full bNew hCodeEbRval)
    (fun bNew => by
      rw [hAddrEfRval]
      exact libcxx_splitBufPtr_emplace_front_fast_fnSpecAt block mapFirst mapCap frontSpare blocks
        .full bNew hMatchEfRval hCodeEfRval)
    (fun newFirst bNew k _hk hle => by
      rw [hAddrEfLval]
      exact libcxx_splitBufPtr_emplace_front_fast_fnSpecAt block newFirst (splitBufGrowCap mapCap)
        k (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega)) hMatchEfLval hCodeEfLval)
    hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap
    hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Bundled allocator-parametric `AbiCallOk` contract for `std::__1::deque<T>::__add_back_capacity`
    covering all 7 standard canonical element sizes (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type}
    {real ebLvalAtom ebRvalAtom efLvalAtom efRvalAtom : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget
      ebLvalThrow ebRvalThrow efLvalThrow efRvalThrow : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (hMatchEbLval : isSplitBufPtrEmplaceBackAtom ebLvalAtom ebLvalThrow = true)
    (hMatchEbRval : isSplitBufPtrEmplaceBackAtom ebRvalAtom ebRvalThrow = true)
    (hMatchEfLval : isSplitBufPtrEmplaceFrontAtom efLvalAtom efLvalThrow = true)
    (hMatchEfRval : isSplitBufPtrEmplaceFrontAtom efRvalAtom efRvalThrow = true)
    (block : BitVec 64 → Nat → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (allocPre allocMid1 allocMid2 allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) (memmoveStack newStack delStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hCodeEbLval : ctx ⊢ CodeAtomLoaded ebLvalAtom pl)
    (hVenEbLval : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded ebLvalAtom pl)
    (hCodeEbRval : ctx ⊢ CodeAtomLoaded ebRvalAtom pl)
    (hCodeEfLval : ctx ⊢ CodeAtomLoaded efLvalAtom pl)
    (hCodeEfRval : ctx ⊢ CodeAtomLoaded efRvalAtom pl)
    (hMemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hNoAlloc : dequeBlockCap elemSize ≤ startIdx → (allocPre ⊢ allocPost))
    (hNewBlkDirect : startIdx < dequeBlockCap elemSize → blocks.length < mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocPost block (dequeBlockBytes elemSize) newStack))
    (hNewMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre allocMid1 block (8 * splitBufGrowCap mapCap) newStack))
    (hNewBlkGrow : startIdx < dequeBlockCap elemSize → blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocMid1 (if mapCap = 0 then allocPost else allocMid2) block
          (dequeBlockBytes elemSize) newStack))
    (hDelMap : startIdx < dequeBlockCap elemSize → blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid2 allocPost block mapFirst (8 * mapCap) delStack))
    (hAddrEbLval : pl.targetBase ebLval = pl.atomAddr ebLvalAtom.id := by rfl)
    (hAddrEbRval : pl.targetBase ebRval = pl.atomAddr ebRvalAtom.id := by rfl)
    (hAddrEfLval : pl.targetBase efLval = pl.atomAddr efLvalAtom.id := by rfl)
    (hAddrEfRval : pl.targetBase efRval = pl.atomAddr efRvalAtom.id := by rfl)
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec block elemSize elemRep allocPre allocPost mapFirst mapCap frontSpare
        startIdx blocks xs memmoveStack newStack delStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_deque_add_back_capacity_std_bundled_fnSpecAt elemSize hStd hMatch
      hMatchEbLval hMatchEbRval hMatchEfLval hMatchEfRval
      block elemRep allocPre allocMid1 allocMid2 allocPost mapFirst mapCap frontSpare startIdx
      blocks xs memmoveStack newStack delStack hCode hVen
      hCodeEbLval hVenEbLval hCodeEbRval hCodeEfLval hCodeEfRval hMemmove
      hNoAlloc hNewBlkDirect hNewMap hNewBlkGrow hDelMap
      hAddrEbLval hAddrEbRval hAddrEfLval hAddrEfRval
      hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Bundled `CxxAbiIface`-specialized `FnSpecAt` contract for
    `std::__1::deque<T>::__add_back_capacity` covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes), discharging `_Znwm`/`_ZdlPvm` from `cxx` and all four
    internal `__split_buffer<T*>` callees from their byte-matched carved `CodeAtom`s. -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type}
    {real ebLvalAtom ebRvalAtom efLvalAtom efRvalAtom : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget
      ebLvalThrow ebRvalThrow efLvalThrow efRvalThrow : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (hMatchEbLval : isSplitBufPtrEmplaceBackAtom ebLvalAtom ebLvalThrow = true)
    (hMatchEbRval : isSplitBufPtrEmplaceBackAtom ebRvalAtom ebRvalThrow = true)
    (hMatchEfLval : isSplitBufPtrEmplaceFrontAtom efLvalAtom efLvalThrow = true)
    (hMatchEfRval : isSplitBufPtrEmplaceFrontAtom efRvalAtom efRvalThrow = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hCodeEbLval : ctx ⊢ CodeAtomLoaded ebLvalAtom pl)
    (hVenEbLval : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded ebLvalAtom pl)
    (hCodeEbRval : ctx ⊢ CodeAtomLoaded ebRvalAtom pl)
    (hCodeEfLval : ctx ⊢ CodeAtomLoaded efLvalAtom pl)
    (hCodeEfRval : ctx ⊢ CodeAtomLoaded efRvalAtom pl)
    (hMemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hAddrEbLval : pl.targetBase ebLval = pl.atomAddr ebLvalAtom.id := by rfl)
    (hAddrEbRval : pl.targetBase ebRval = pl.atomAddr ebRvalAtom.id := by rfl)
    (hAddrEfLval : pl.targetBase efLval = pl.atomAddr efLvalAtom.id := by rfl)
    (hAddrEfRval : pl.targetBase efRval = pl.atomAddr efRvalAtom.id := by rfl)
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed) :=
  libcxx_deque_add_back_capacity_std_cxxAbi_fnSpecAt elemSize hStd hMatch cxx hCxx elemRep
    mapFirst mapCap frontSpare startIdx blocks xs physAvail slotsAvail memmoveStack hFits
    hCode hVen
    (fun fs' bs' blk => by
      rw [hAddrEbLval]
      exact libcxx_splitBufPtr_emplace_back_noRealloc_fnSpecAt hMatchEbLval cxx.Block mapFirst
        mapCap fs' bs' .full blk memmoveStack hCodeEbLval hVenEbLval (fun _ => hMemmove))
    (fun bNew => by
      rw [hAddrEbRval]
      exact libcxx_splitBufPtr_emplace_back_fast_fnSpecAt hMatchEbRval cxx.Block mapFirst mapCap
        frontSpare blocks .full bNew hCodeEbRval)
    (fun bNew => by
      rw [hAddrEfRval]
      exact libcxx_splitBufPtr_emplace_front_fast_fnSpecAt cxx.Block mapFirst mapCap frontSpare
        blocks .full bNew hMatchEfRval hCodeEfRval)
    (fun newFirst bNew k _hk hle => by
      rw [hAddrEfLval]
      exact libcxx_splitBufPtr_emplace_front_fast_fnSpecAt cxx.Block newFirst
        (splitBufGrowCap mapCap) k (blocks.drop k ++ [bNew]) .full (blocks[k - 1]'(by omega))
        hMatchEfLval hCodeEfLval)
    hUwEbLval hUwEbRval hUwEfLval hUwEfRval

/-- Bundled `CxxAbiIface`-specialized `AbiCallOk` contract for
    `std::__1::deque<T>::__add_back_capacity` covering all 7 standard canonical element sizes
    (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type}
    {real ebLvalAtom ebRvalAtom efLvalAtom efRvalAtom : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget
      ebLvalThrow ebRvalThrow efLvalThrow efRvalThrow : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (hMatchEbLval : isSplitBufPtrEmplaceBackAtom ebLvalAtom ebLvalThrow = true)
    (hMatchEbRval : isSplitBufPtrEmplaceBackAtom ebRvalAtom ebRvalThrow = true)
    (hMatchEfLval : isSplitBufPtrEmplaceFrontAtom efLvalAtom efLvalThrow = true)
    (hMatchEfRval : isSplitBufPtrEmplaceFrontAtom efRvalAtom efRvalThrow = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hCodeEbLval : ctx ⊢ CodeAtomLoaded ebLvalAtom pl)
    (hVenEbLval : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded ebLvalAtom pl)
    (hCodeEbRval : ctx ⊢ CodeAtomLoaded ebRvalAtom pl)
    (hCodeEfLval : ctx ⊢ CodeAtomLoaded efLvalAtom pl)
    (hCodeEfRval : ctx ⊢ CodeAtomLoaded efRvalAtom pl)
    (hMemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hAddrEbLval : pl.targetBase ebLval = pl.atomAddr ebLvalAtom.id := by rfl)
    (hAddrEbRval : pl.targetBase ebRval = pl.atomAddr ebRvalAtom.id := by rfl)
    (hAddrEfLval : pl.targetBase efLval = pl.atomAddr efLvalAtom.id := by rfl)
    (hAddrEfRval : pl.targetBase efRval = pl.atomAddr efRvalAtom.id := by rfl)
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (dequeAddBackCapSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_deque_add_back_capacity_std_cxxAbi_bundled_fnSpecAt elemSize hStd hMatch
      hMatchEbLval hMatchEbRval hMatchEfLval hMatchEfRval cxx hCxx elemRep
      mapFirst mapCap frontSpare startIdx blocks xs physAvail slotsAvail memmoveStack hFits
      hCode hVen hCodeEbLval hVenEbLval hCodeEbRval hCodeEfLval hCodeEfRval hMemmove
      hAddrEbLval hAddrEbRval hAddrEfLval hAddrEfRval
      hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

/-- Bundled `CxxAbiIface`-specialized existential `CxxDequeAt` corollary (`dequeAddBackCapAtSpec`)
    covering all 7 standard canonical element sizes (`8, 16, 24, 32, 40, 48, 64` bytes). -/
theorem libcxx_deque_add_back_capacity_std_cxxAbi_bundled_at_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {α : Type}
    {real ebLvalAtom ebRvalAtom efLvalAtom efRvalAtom : CodeAtom}
    {ebLval ebRval efLval efRval throwTarget
      ebLvalThrow ebRvalThrow efLvalThrow efRvalThrow : TargetRef}
    (elemSize : Nat)
    (hStd : elemSize ∈ ([8, 16, 24, 32, 40, 48, 64] : List Nat))
    (hMatch : isDequeAddBackCapAtom (dequeBlockCap elemSize) (dequeBlockBytes elemSize)
      real ebLval ebRval efLval efRval throwTarget = true)
    (hMatchEbLval : isSplitBufPtrEmplaceBackAtom ebLvalAtom ebLvalThrow = true)
    (hMatchEbRval : isSplitBufPtrEmplaceBackAtom ebRvalAtom ebRvalThrow = true)
    (hMatchEfLval : isSplitBufPtrEmplaceFrontAtom efLvalAtom efLvalThrow = true)
    (hMatchEfRval : isSplitBufPtrEmplaceFrontAtom efRvalAtom efRvalThrow = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (elemRep : BitVec 64 → α → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α)
    (physAvail slotsAvail memmoveStack : Nat)
    (hFits : dequeAddBackCapCxxAbiFits elemSize mapCap blocks.length startIdx physAvail slotsAvail)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ DequeAddBackCapLiveVeneersLoaded real pl)
    (hCodeEbLval : ctx ⊢ CodeAtomLoaded ebLvalAtom pl)
    (hVenEbLval : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded ebLvalAtom pl)
    (hCodeEbRval : ctx ⊢ CodeAtomLoaded ebRvalAtom pl)
    (hCodeEfLval : ctx ⊢ CodeAtomLoaded efLvalAtom pl)
    (hCodeEfRval : ctx ⊢ CodeAtomLoaded efRvalAtom pl)
    (hMemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hAddrEbLval : pl.targetBase ebLval = pl.atomAddr ebLvalAtom.id := by rfl)
    (hAddrEbRval : pl.targetBase ebRval = pl.atomAddr ebRvalAtom.id := by rfl)
    (hAddrEfLval : pl.targetBase efLval = pl.atomAddr efLvalAtom.id := by rfl)
    (hAddrEfRval : pl.targetBase efRval = pl.atomAddr efRvalAtom.id := by rfl)
    (hUwEbLval : pl.isUndefWeakTarget ebLval = false := by rfl)
    (hUwEbRval : pl.isUndefWeakTarget ebRval = false := by rfl)
    (hUwEfLval : pl.isUndefWeakTarget efLval = false := by rfl)
    (hUwEfRval : pl.isUndefWeakTarget efRval = false := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (dequeAddBackCapAtSpec cxx.Block elemSize elemRep
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (dequeAddBackCapCxxAbiPhysOut elemSize mapCap blocks.length startIdx physAvail)
          (dequeAddBackCapCxxAbiSlotsOut elemSize mapCap blocks.length startIdx slotsAvail))
        mapFirst mapCap frontSpare startIdx blocks xs
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed) :=
  fnSpecAt_dequeAddBackCapAt_of_raw
    (libcxx_deque_add_back_capacity_std_cxxAbi_bundled_fnSpecAt elemSize hStd hMatch
      hMatchEbLval hMatchEbRval hMatchEfLval hMatchEfRval cxx hCxx elemRep
      mapFirst mapCap frontSpare startIdx blocks xs physAvail slotsAvail memmoveStack hFits
      hCode hVen hCodeEbLval hVenEbLval hCodeEbRval hCodeEfLval hCodeEfRval hMemmove
      hAddrEbLval hAddrEbRval hAddrEfLval hAddrEfRval
      hUwEbLval hUwEbRval hUwEfLval hUwEfRval)

end

end VerifiedLibraries.Libcxx.Deque
