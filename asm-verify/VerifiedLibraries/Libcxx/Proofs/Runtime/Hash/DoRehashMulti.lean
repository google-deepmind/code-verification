/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashMultiLoop

/-!
# LLVM 22 `libc++` `std::__1::__hash_table::__do_rehash<false>(size_t)` Proofs

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** machine-code proofs for LLVM 22 `libc++`
`std::__1::__hash_table::__do_rehash<false>(size_t)` (`hashTableDoRehashMultiCanonAtom`, `94` insns,
`96` B stack frame, `isHashTableDoRehashMultiAtom`).

Because `__do_rehash<false>` only touches header offsets `+0`/`+8`/`+16` and node prefix offsets
`+0` (`next`), `+8` (`hash`), `+16` (`keyPtr`), `+24` (`keyLen`) (calling `bcmp` to keep equal-key
runs contiguous), the contract is formulated over `HashChainSvOwn dqRo (thisPtr + 16#64) nodes`
and is completely value-layout independent (covering `std::unordered_multiset<std::string_view>`
and `std::unordered_multimap<std::string_view, V>` for arbitrary `V`).

Exports:
- Callee contracts (`hashRehashMultiNewSpec`, `hashRehashMultiDeleteSpec`,
  `hashRehashMultiMemsetSpec`, `hashRehashMultiBcmpSpec`) and main contracts
  (`hashTableDoRehashMultiSpec`, `hashTableDoRehashMultiCallSpec`).
- Allocator-parametric theorems (`libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt`,
  `libcxx_hashTable_doRehash_multi_liveVeneers_abi_ok`,
  `libcxx_hashTable_doRehash_multi_fnSpecAt`, `libcxx_hashTable_doRehash_multi_abi_ok`).
- `CxxAbiIface` specializations (`hashTableDoRehashMultiCxxAbiSpec`,
  `hashTableDoRehashMultiCxxAbiCallSpec`,
  `libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_fnSpecAt`,
  `libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_abi_ok`,
  `libcxx_hashTable_doRehash_multi_cxxAbi_fnSpecAt`,
  `libcxx_hashTable_doRehash_multi_cxxAbi_abi_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Parametric Callee & `__do_rehash<false>` Specifications -/

public section

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over `(allocPre, allocMid)` and
    ownership predicate `block`. -/
@[expose] def hashRehashMultiNewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
    ptsToUninit ptr reqBytes ∗
    block ptr reqBytes ∗
    allocMid

#derive_abi_frames hashRehashMultiNewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over
    `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def hashRehashMultiDeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames hashRehashMultiDeleteSpec

/-- `memset(dst, c, n)` into `ptsToUninit` with configurable `stackNeed` (default `0`,
    definitionally equal to `VerifiedLibraries.MuslRust.memsetUninitSpec`). -/
@[expose] def hashRehashMultiMemsetSpec (memsetStack : Nat := 0) : AbiSpec :=
  { VerifiedLibraries.MuslRust.memsetUninitSpec with stackNeed := memsetStack }

#derive_abi_frames hashRehashMultiMemsetSpec

/-- `bcmp(p1, p2, n) -> i32` equality-test contract (`w0 = 0 ↔ bs1 = bs2`, including `n = 0`)
    with configurable `stackNeed` (default `0`, definitionally equal to
    `VerifiedLibraries.MuslRust.bcmpSpec`). -/
@[expose] def hashRehashMultiBcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (bcmpStack : Nat := 0) : AbiSpec :=
  { VerifiedLibraries.MuslRust.bcmpSpec p1 p2 dq1 dq2 bs1 bs2 with stackNeed := bcmpStack }

#derive_abi_frames hashRehashMultiBcmpSpec

/-- Total stack requirement (`96` B frame + maximum callee stack) for `__do_rehash<false>`. -/
@[expose] def hashTableDoRehashMultiStackNeed
    (newStack deleteStack memsetStack bcmpStack : Nat) : Nat :=
  96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)

/-- Value-layout-independent, allocator-parametric AAPCS64 `AbiSpec` for LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<false>(size_t)` over `HashChainSvOwn`.
    Handles both `targetBc = 0#64` and `targetBc ≠ 0#64`, as well as `oldBc = 0#64` and
    `oldBc ≠ 0#64`. -/
@[expose] def hashTableDoRehashMultiSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat) : AbiSpec where
  stackNeed := hashTableDoRehashMultiStackNeed newStack deleteStack memsetStack bcmpStack
  pre := fun rb =>
    ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
      thisPtr + 16#64 ≠ 0#64 ∧
      targetBc.toNat < 2 ^ 61 ∧
      HashConsistent HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
    ptsToU64 thisPtr .full oldBucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full oldBc ∗
    CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
    HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
    allocPre
  post := fun _ _ =>
    let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
      ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
        nodes'.Perm nodes ∧
        (EqualKeysContiguous HashNodeRo.key nodes →
          EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
      ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
      (if oldBc = 0#64 then allocAfterNew else allocPost)

#derive_abi_frames hashTableDoRehashMultiSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `hashTableDoRehashMultiSpec`. -/
@[expose] def hashTableDoRehashMultiCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (hashTableDoRehashMultiStackNeed newStack deleteStack memsetStack bcmpStack) .sysv)
    (hashTableDoRehashMultiSpec block allocPre allocMid allocPost dqRo thisPtr
      oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack)

/-! ## 2. Allocator-Parametric Machine Theorems (Live-Only & Full Veneers) -/

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<false>(size_t)` atom matching
    `hashTableDoRehashMultiCanonAtom`, requiring only live-site veneers
    (`0x38`, `0x5c`, `0x78`, `0x124`; dead throw site `0x174` unconstrained). -/
theorem libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashMultiNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashMultiDeleteSpec (if targetBc = 0#64 then allocPre else allocMid)
        allocPost block oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashMultiCallSpec block allocPre allocMid allocPost dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack) :=
  doRehashMulti_liveVeneers_fnSpecAt_core block allocPre allocMid allocPost dqRo thisPtr
    oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack
    hMatch hCode hVenLive hnew hdel hmemset hbcmp

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<false>(size_t)` atom matching
    `hashTableDoRehashMultiCanonAtom`, requiring only live-site veneers. -/
theorem libcxx_hashTable_doRehash_multi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashMultiNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashMultiDeleteSpec (if targetBc = 0#64 then allocPre else allocMid)
        allocPost block oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashMultiSpec block allocPre allocMid allocPost dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun rb => by
      dsimp only [hashTableDoRehashMultiCallSpec, CallSpec.ofAbiSpec, CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt block allocPre allocMid allocPost dqRo
      thisPtr oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack
      bcmpStack hMatch hCode hVenLive hnew hdel hmemset hbcmp)

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt`. -/
theorem libcxx_hashTable_doRehash_multi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashMultiNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashMultiDeleteSpec (if targetBc = 0#64 then allocPre else allocMid)
        allocPost block oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashMultiCallSpec block allocPre allocMid allocPost dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack) :=
  libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt block allocPre allocMid allocPost dqRo
    thisPtr oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack
    hMatch hCode (Entails.trans hVen hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded)
    hnew hdel hmemset hbcmp

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_hashTable_doRehash_multi_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_doRehash_multi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashMultiNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashMultiDeleteSpec (if targetBc = 0#64 then allocPre else allocMid)
        allocPost block oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashMultiSpec block allocPre allocMid allocPost dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack) :=
  libcxx_hashTable_doRehash_multi_liveVeneers_abi_ok block allocPre allocMid allocPost dqRo
    thisPtr oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack
    hMatch hCode (Entails.trans hVen hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded)
    hnew hdel hmemset hbcmp

/-! ## 3. `CxxAbiIface` Specializations -/

/-- Budgeted `CxxAbiIface` specialization of `hashTableDoRehashMultiSpec`. -/
@[expose] def hashTableDoRehashMultiCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0) : AbiSpec :=
  let reqBytes := targetBc.toNat * 8
  let physMid :=
    if targetBc = 0#64 then physAvail else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid :=
    if targetBc = 0#64 then slotsAvail else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  let physPost := physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)
  hashTableDoRehashMultiSpec cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap physPost slotsMid)
    dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes targetBc
    cxx.newStackNeed cxx.deleteStackNeed memsetStack bcmpStack

/-- V2 `CallSpec` corresponding to `hashTableDoRehashMultiCxxAbiSpec`. -/
@[expose] def hashTableDoRehashMultiCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0
      (hashTableDoRehashMultiStackNeed cxx.newStackNeed cxx.deleteStackNeed memsetStack bcmpStack)
      .sysv)
    (hashTableDoRehashMultiCxxAbiSpec cxx dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes
      targetBc physAvail slotsAvail memsetStack bcmpStack)

end -- public section

private theorem cxxAbi_hashRehashNew_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashMultiNewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [hashRehashMultiNewSpec]
  sym_open_inv as ⟨hx0⟩
  have hReqEq : max rb0.x0.toNat 1 = reqBytes := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact Nat.max_eq_left hPos
  have hCall := hNew rb0 cxx.newStackNeed hsp (Nat.le_refl _)
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hReqEq] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cxx.newStackNeed ∗
         cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    have hvaLt63 : rb'.x0.toNat + reqBytes < 2 ^ 63 := by
      have : USER_VA_LIMIT < 2 ^ 63 := by decide
      omega
    exact pure_sepConj_intro_left ⟨hne, hvaLt63⟩ Entails.rfl

public section

/-- `CxxAbiIface` specialization of `libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt`,
    discharging `_Znwm` and `_ZdlPvm` from `cxx : CxxAbiIface onExit pl`. -/
theorem libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashMultiCxxAbiCallSpec cxx dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes
        targetBc physAvail slotsAvail memsetStack bcmpStack) := by
  let reqBytes := targetBc.toNat * 8
  let physMid :=
    if targetBc = 0#64 then physAvail else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid :=
    if targetBc = 0#64 then slotsAvail else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  let physPost := physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)
  refine libcxx_hashTable_doRehash_multi_liveVeneers_fnSpecAt cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap physPost slotsMid)
    dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes targetBc
    cxx.newStackNeed cxx.deleteStackNeed memsetStack bcmpStack
    hMatch hCode hVenLive ?_ ?_ hmemset hbcmp
  · intro ht0
    have hPos : 1 ≤ reqBytes := by
      have hNat : 0 < targetBc.toNat := by
        cases h0 : targetBc.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) ht0
        | succ _ => omega
      dsimp only [reqBytes]; omega
    have hMidEq : cxx.Heap physMid slotsMid =
        cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes) := by
      simp only [physMid, slotsMid, ht0, ↓reduceIte]
    rw [hMidEq]
    exact cxxAbi_hashRehashNew_ok cxx hCxx reqBytes physAvail slotsAvail hPos
      (hMax ht0) (hPhys ht0) (hSlots ht0)
  · intro _
    have hAfterEq : (if targetBc = 0#64 then cxx.Heap physAvail slotsAvail
        else cxx.Heap physMid slotsMid) = cxx.Heap physMid slotsMid := by
      by_cases ht0 : targetBc = 0#64
      · simp only [ht0, ↓reduceIte, physMid, slotsMid]
      · simp only [ht0, ↓reduceIte]
    rw [hAfterEq]
    have hDel := AbiCallOk.mono_ctx hCxx
      (cxx.delete_sized_block_ok oldBucketsPtr (oldBc.toNat * 8) physMid slotsMid)
    refine AbiCallOk.conseq
      (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBucketsPtr (oldBc.toNat * 8)
        physMid slotsMid cxx.deleteStackNeed)
      (spec' := hashRehashMultiDeleteSpec (cxx.Heap physMid slotsMid)
        (cxx.Heap physPost slotsMid) cxx.Block oldBucketsPtr (oldBc.toNat * 8) cxx.deleteStackNeed)
      (Nat.le_refl _) ?_ ?_ hDel
    · intro rb
      dsimp only [hashRehashMultiDeleteSpec, freeBlockBudgetSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
        pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
    · intro _ _; exact Entails.rfl

/-- `CxxAbiIface` `AbiCallOk` specialization (live-only veneers). -/
theorem libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashMultiCxxAbiSpec cxx dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes
        targetBc physAvail slotsAvail memsetStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun rb => by
      dsimp only [hashTableDoRehashMultiCxxAbiCallSpec, CallSpec.ofAbiSpec, CallSig.c,
        CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_fnSpecAt cxx hCxx dqRo thisPtr
      oldBucketsPtr oldBc oldBuckets nodes targetBc physAvail slotsAvail memsetStack bcmpStack
      hMax hPhys hSlots hMatch hCode hVenLive hmemset hbcmp)

/-- `CxxAbiIface` `FnSpecAt` convenience wrapper over `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_doRehash_multi_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashMultiCxxAbiCallSpec cxx dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes
        targetBc physAvail slotsAvail memsetStack bcmpStack) :=
  libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_fnSpecAt cxx hCxx dqRo thisPtr
    oldBucketsPtr oldBc oldBuckets nodes targetBc physAvail slotsAvail memsetStack bcmpStack
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded)
    hmemset hbcmp

/-- `CxxAbiIface` `AbiCallOk` convenience wrapper over `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_doRehash_multi_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (physAvail slotsAvail : Nat)
    (memsetStack bcmpStack : Nat := 0)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      (hashRehashMultiMemsetSpec memsetStack))
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          (hashRehashMultiBcmpSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashMultiCxxAbiSpec cxx dqRo thisPtr oldBucketsPtr oldBc oldBuckets nodes
        targetBc physAvail slotsAvail memsetStack bcmpStack) :=
  libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_abi_ok cxx hCxx dqRo thisPtr
    oldBucketsPtr oldBc oldBuckets nodes targetBc physAvail slotsAvail memsetStack bcmpStack
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded)
    hmemset hbcmp

end -- public section

end VerifiedLibraries.Libcxx.Hash
