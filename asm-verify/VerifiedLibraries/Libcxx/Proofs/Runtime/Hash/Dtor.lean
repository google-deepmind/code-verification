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
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DeallocateNode

import ProofLib.Core.BV.Bitfield
import ProofLib.Arm64.BV.Regs
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper

/-!
# LLVM 22 `libc++` `<__hash_table>` Destructor (`~__hash_table()`)

Immediate-parametric verified machine-code contracts for the two LLVM 22 `libc++`
`std::__1::__hash_table::~__hash_table()` canonical code atoms in `InsertDtorAtoms.lean`:

1. `hashTableDtorPodCanonAtom nodeSize` (`88` B, `22` insns):
   trivially-destructible node teardown (`16 ≤ nodeSize < 65536`, `nodeSize % 8 = 0`),
   freeing every node via `_ZdlPvm(node, nodeSize)`, zeroing `[this]`, and tail-calling
   `_ZdlPvm(bucketsPtr, bc <<< 3)` when `bucketsPtr ≠ 0`.
2. `hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak` (`112` B, `28` insns):
   non-trivial element teardown (`16 ≤ dtorOff < 256`, `dtorOff + dtorSize ≤ nodeSize < 65536`,
   `nodeSize % 8 = 0`), invoking `dtorSym(node + dtorOff)` and `_ZdlPvm(node, nodeSize)` across
   the node chain, zeroing `[this]`, and tail-calling `_ZdlPvm(bucketsPtr, bc <<< 3)` when
   `bucketsPtr ≠ 0`.

Each template exports:
- Raw low-level (`HashNodeListAt` + `CxxBucketListAt`) theorems.
- Allocator-parametric `CxxHashTableRawAt` theorems (`libcxx_hashTable_dtor_{pod,elem}_*`).
- `CxxAbiIface`-specialized `CxxHashTableRawAt` theorems (`libcxx_hashTable_dtor_{pod,elem}_cxxAbi_*`).
- `CxxAbiIface`-specialized `CxxHashTableAt` theorems (`libcxx_hashTable_dtor_{pod,elem}_table_cxxAbi_*`)
  that collapse the 40-byte table object into `ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE` and
  compose directly as element destructors for nested hash tables.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Shared Teardown Lemmas & Destructor Specifications -/

public section

/-- Pure evaluation of `LSL X1, X8, #3` (`UBFM X1, X8, #61, #60`). -/
theorem evalPureInstr_lsl_x1_x8_3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc (.bitfield .W64 .UBFM .x1 .x8 61 60) rb =
      some (pc + 4#64, { rb with x1 := rb.x8 <<< 3 }) := by
  rw [evalPureInstr?_bitfield]
  change some (pc + 4#64,
    { rb with x1 := AsmCore.evalBitfield .W64 .UBFM rb.x1 rb.x8 61 60 }) = _
  rw [AtomSep.BV.evalBitfield_W64_UBFM_lsl rb.x1 rb.x8 61 60 3 (by omega) rfl rfl]

/-- For `bc.toNat < 2 ^ 61`, `bc <<< 3 = BitVec.ofNat 64 (bc.toNat * 8)`. -/
theorem bc_shl3_eq_ofNat_mul8 {bc : BitVec 64} (hlt : bc.toNat < 2 ^ 61) :
    bc <<< 3 = BitVec.ofNat 64 (bc.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  have hlt64 : bc.toNat * 8 < 2 ^ 64 := by omega
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]

/-- Collapse all 40 bytes of a `std::__1::__hash_table` object header into
    `ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE` via `|==>`. -/
theorem hashTableObj_to_uninit {thisPtr w0 w8 w16 w24 : BitVec 64} {mlf : BitVec 32} :
    (ptsToU64 thisPtr .full w0 ∗
     ptsToU64 (thisPtr + 8#64) .full w8 ∗
     ptsToU64 (thisPtr + 16#64) .full w16 ∗
     ptsToU64 (thisPtr + 24#64) .full w24 ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad)) ⊢
      |==> ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE := by
  ipm enter as [h0, h8, h16, h24, h32, ⟨pad, [pure hpad, h36]⟩]
  ipm update hU0 consuming h0 by AtomSep.ptsToU64_to_uninit thisPtr w0
  ipm update hU8 consuming h8 by AtomSep.ptsToU64_to_uninit (thisPtr + 8#64) w8
  ipm update hU16 consuming h16 by AtomSep.ptsToU64_to_uninit (thisPtr + 16#64) w16
  ipm update hU24 consuming h24 by AtomSep.ptsToU64_to_uninit (thisPtr + 24#64) w24
  ipm update hU32 consuming h32 by AtomSep.ptsToU32_to_uninit (thisPtr + 32#64) mlf
  ipm update hU36 consuming h36 by
    (show ptsTo (thisPtr + 36#64) .full pad ⊢ |==> ptsToUninit (thisPtr + 36#64) 4 by
      simpa only [hpad] using ptsTo_uninit_of_full (thisPtr + 36#64) pad)
  ipm update intro
  ipm have hU0_16 consuming [hU0, hU8] by
    (show (ptsToUninit thisPtr 8 ∗ ptsToUninit (thisPtr + 8#64) 8) ⊢ ptsToUninit thisPtr 16 from
      ptsToUninit_coalesce_entails (addr1 := thisPtr) (addr2 := thisPtr + 8#64) (m := 8) (n := 8) rfl)
  ipm have hU0_24 consuming [hU0_16, hU16] by
    (show (ptsToUninit thisPtr 16 ∗ ptsToUninit (thisPtr + 16#64) 8) ⊢ ptsToUninit thisPtr 24 from
      ptsToUninit_coalesce_entails (addr1 := thisPtr) (addr2 := thisPtr + 16#64) (m := 16) (n := 8) rfl)
  ipm have hU0_32 consuming [hU0_24, hU24] by
    (show (ptsToUninit thisPtr 24 ∗ ptsToUninit (thisPtr + 24#64) 8) ⊢ ptsToUninit thisPtr 32 from
      ptsToUninit_coalesce_entails (addr1 := thisPtr) (addr2 := thisPtr + 24#64) (m := 24) (n := 8) rfl)
  ipm have hU0_36 consuming [hU0_32, hU32] by
    (show (ptsToUninit thisPtr 32 ∗ ptsToUninit (thisPtr + 32#64) 4) ⊢ ptsToUninit thisPtr 36 from
      ptsToUninit_coalesce_entails (addr1 := thisPtr) (addr2 := thisPtr + 32#64) (m := 32) (n := 4) rfl)
  ipm have hU0_40 consuming [hU0_36, hU36] by
    (show (ptsToUninit thisPtr 36 ∗ ptsToUninit (thisPtr + 36#64) 4) ⊢
        ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE from
      ptsToUninit_coalesce_entails (addr1 := thisPtr) (addr2 := thisPtr + 36#64) (m := 36) (n := 4) rfl)
  ipm goal exact hU0_40

/-- Collapse a bucket pointer array `PtsToU64Array bucketsPtr .full buckets` into
    `ptsToUninit bucketsPtr (bc.toNat * 8)` via `|==>`. -/
theorem ptsToU64Array_to_uninit {bucketsPtr bc : BitVec 64} {buckets : List (BitVec 64)}
    (hlen : buckets.length = bc.toNat) (hlt : bc.toNat < 2 ^ 61) :
    PtsToU64Array bucketsPtr .full buckets ⊢ |==> ptsToUninit bucketsPtr (bc.toNat * 8) := by
  have hmul : 8 * buckets.length = bc.toNat * 8 := by rw [hlen]; omega
  simpa only [hmul] using
    (PtsToArray_to_ptsToUninit (α := BitVec 64) (base := bucketsPtr) (stride := 8)
      (encode := Arm64.leBytes64) (xs := buckets)
      (fun x _ => by simp [Arm64.leBytes64]) (by omega))

/-- Low-level `CallSpec` for POD `~__hash_table()` over raw header fields, `CxxBucketListAt`,
    and `HashNodeListAt`. -/
@[expose] def hashTableDtorPodRawCallSpec {α : Type}
    (pay : BitVec 64 → α → SepProp) (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (k deleteStack : Nat) : CallSpec :=
  CallSpec.fn1_void (32 + deleteStack) .sysv
    (fun thisPtr =>
      ptsToU64 thisPtr .full bucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full bc ∗
      ptsToU64 (thisPtr + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
      CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
      HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
      allocState k)
    (fun thisPtr =>
      ptsToU64 thisPtr .full 0#64 ∗
      ptsToU64 (thisPtr + 8#64) .full bc ∗
      ptsToU64 (thisPtr + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
      (if bc = 0#64 then allocState (k + ns.length) else allocAfterBuckets))

@[expose] def hashTableDtorPodRawSpec {α : Type}
    (pay : BitVec 64 → α → SepProp) (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (k deleteStack : Nat) : AbiSpec :=
  (hashTableDtorPodRawCallSpec pay bucketBlock allocState allocAfterBuckets
    bucketsPtr bc buckets ns k deleteStack).toAbiSpec

/-- Allocator-parametric `CallSpec` for POD `~__hash_table()` over `CxxHashTableRawAt`. -/
@[expose] def hashTableDtorPodCallSpec {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp) (nodeSize : Nat)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k deleteStack : Nat) : CallSpec :=
  CallSpec.fn1_void (32 + deleteStack) .sysv
    (fun thisPtr =>
      CxxHashTableRawAt valOff elemRep (fun p => nodeBlock p nodeSize) bucketBlock
        thisPtr bucketsPtr bc buckets ns mlf ∗
      allocState k)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      (if bc = 0#64 then allocState (k + ns.length) else allocAfterBuckets))

@[expose] def hashTableDtorPodSpec {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp) (nodeSize : Nat)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k deleteStack : Nat) : AbiSpec :=
  (hashTableDtorPodCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
    allocState allocAfterBuckets bucketsPtr bc buckets ns mlf k deleteStack).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for POD `~__hash_table()` over `CxxHashTableRawAt`. -/
@[expose] def hashTableDtorPodCxxAbiCallSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.fn1_void (32 + cxx.deleteStackNeed) .sysv
    (fun thisPtr =>
      CxxHashTableRawAt valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block
        thisPtr bucketsPtr bc buckets ns mlf ∗
      cxx.Heap physAvail slotsAvail)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      cxx.Heap
        (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize +
          if bc = 0#64 then 0 else Mallocng.Pure.freePhysRefund (bc.toNat * 8))
        slotsAvail)

@[expose] def hashTableDtorPodCxxAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec :=
  (hashTableDtorPodCxxAbiCallSpec cxx valOff elemRep nodeSize
    bucketsPtr bc buckets ns mlf physAvail slotsAvail).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for POD `~__hash_table()` over existential
    `CxxHashTableAt` (composes directly as an element destructor). -/
@[expose] def hashTableDtorPodTableCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.fn1_void (32 + cxx.deleteStackNeed) .sysv
    (fun thisPtr =>
      CxxHashTableAt valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block thisPtr ns mlf ∗
      cxx.Heap physAvail slotsAvail)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      ∃ₛ phys', ⌜physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize ≤ phys'⌝ ∗
        cxx.Heap phys' slotsAvail)

@[expose] def hashTableDtorPodTableCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec :=
  (hashTableDtorPodTableCxxAbiCallSpec cxx valOff elemRep nodeSize
    ns mlf physAvail slotsAvail).toAbiSpec

/-- Low-level `CallSpec` for non-trivial element `~__hash_table()` over raw header fields,
    `CxxBucketListAt`, and `HashNodeListAt`. -/
@[expose] def hashTableDtorElemRawCallSpec {α S : Type}
    (pay : BitVec 64 → α → SepProp) (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (s0 : S) (dtorStack deleteStack : Nat) : CallSpec :=
  CallSpec.fn1_void (48 + max dtorStack deleteStack) .sysv
    (fun thisPtr =>
      ptsToU64 thisPtr .full bucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full bc ∗
      ptsToU64 (thisPtr + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
      CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
      HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
      allocState s0)
    (fun thisPtr =>
      ptsToU64 thisPtr .full 0#64 ∗
      ptsToU64 (thisPtr + 8#64) .full bc ∗
      ptsToU64 (thisPtr + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
      (if bc = 0#64 then allocState (hashDtorFoldState dtorStep delStep s0 ns)
       else allocAfterBuckets))

@[expose] def hashTableDtorElemRawSpec {α S : Type}
    (pay : BitVec 64 → α → SepProp) (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (s0 : S) (dtorStack deleteStack : Nat) : AbiSpec :=
  (hashTableDtorElemRawCallSpec pay bucketBlock allocState dtorStep delStep allocAfterBuckets
    bucketsPtr bc buckets ns s0 dtorStack deleteStack).toAbiSpec

/-- Allocator-parametric `CallSpec` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt`. -/
@[expose] def hashTableDtorElemCallSpec {α S : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp) (nodeSize : Nat)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (dtorStack deleteStack : Nat) : CallSpec :=
  CallSpec.fn1_void (48 + max dtorStack deleteStack) .sysv
    (fun thisPtr =>
      CxxHashTableRawAt valOff elemRep (fun p => nodeBlock p nodeSize) bucketBlock
        thisPtr bucketsPtr bc buckets ns mlf ∗
      allocState s0)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      (if bc = 0#64 then allocState (hashDtorFoldState dtorStep delStep s0 ns)
       else allocAfterBuckets))

@[expose] def hashTableDtorElemSpec {α S : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp) (nodeSize : Nat)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (dtorStack deleteStack : Nat) : AbiSpec :=
  (hashTableDtorElemCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
    allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets ns mlf s0
    dtorStack deleteStack).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt`. -/
@[expose] def hashTableDtorElemCxxAbiCallSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail dtorStack : Nat) : CallSpec :=
  CallSpec.fn1_void (48 + max dtorStack cxx.deleteStackNeed) .sysv
    (fun thisPtr =>
      CxxHashTableRawAt valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block
        thisPtr bucketsPtr bc buckets ns mlf ∗
      cxx.Heap physAvail slotsAvail)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      ∃ₛ phys',
        ⌜physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize +
          (if bc = 0#64 then 0 else Mallocng.Pure.freePhysRefund (bc.toNat * 8)) ≤ phys'⌝ ∗
        cxx.Heap phys' slotsAvail)

@[expose] def hashTableDtorElemCxxAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail dtorStack : Nat) : AbiSpec :=
  (hashTableDtorElemCxxAbiCallSpec cxx valOff elemRep nodeSize
    bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for non-trivial element `~__hash_table()` over
    existential `CxxHashTableAt` (composes directly as an element destructor). -/
@[expose] def hashTableDtorElemTableCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail dtorStack : Nat) : CallSpec :=
  CallSpec.fn1_void (48 + max dtorStack cxx.deleteStackNeed) .sysv
    (fun thisPtr =>
      CxxHashTableAt valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block thisPtr ns mlf ∗
      cxx.Heap physAvail slotsAvail)
    (fun thisPtr =>
      ptsToUninit thisPtr HASH_TABLE_OBJ_SIZE ∗
      ∃ₛ phys', ⌜physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize ≤ phys'⌝ ∗
        cxx.Heap phys' slotsAvail)

@[expose] def hashTableDtorElemTableCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp) (nodeSize : Nat)
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail dtorStack : Nat) : AbiSpec :=
  (hashTableDtorElemTableCxxAbiCallSpec cxx valOff elemRep nodeSize
    ns mlf physAvail slotsAvail dtorStack).toAbiSpec

end

/-! ## 2. Canonical Proof: POD `~__hash_table()` (`88` B, `22` insns) -/

private theorem dtorPod_align (nodeSize : Nat) :
    Nat.max (hashTableDtorPodCanonAtom nodeSize).align 4 % 4 = 0 := by
  simp [hashTableDtorPodCanonAtom]

private theorem dtorPod_id (nodeSize : Nat) :
    (hashTableDtorPodCanonAtom nodeSize).id = canonHashTableDtorPodId := rfl

private theorem dtorPod_reloc_none (nodeSize off : Nat) (h20 : off ≠ 0x20) (h48 : off ≠ 0x48) :
    relocSiteAt (hashTableDtorPodCanonAtom nodeSize).relocs off = none := by
  have h1 : (0x20 == off) = false := by
    cases heq : (0x20 == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h20
  have h2 : (0x48 == off) = false := by
    cases heq : (0x48 == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h48
  simp [hashTableDtorPodCanonAtom, relocSiteAt, h1, h2]

private theorem dtorPod_word_prefix (nodeSize off : Nat) (h : off + 4 ≤ 28) :
    Arm64.word32OfBytesLE (hashTableDtorPodCanonAtom nodeSize).bytes off =
      Arm64.word32OfBytesLE hashTableDtorPodPrefixBytes off := by
  unfold hashTableDtorPodCanonAtom
  simp only [List.append_assoc]
  exact word32OfBytesLE_append_left hashTableDtorPodPrefixBytes _ off
    (by simp [hashTableDtorPodPrefixBytes]; omega)

private theorem dtorPod_word_mov (nodeSize : Nat) :
    Arm64.word32OfBytesLE (hashTableDtorPodCanonAtom nodeSize).bytes 0x1c =
      hashTableMovW1Word nodeSize := by
  unfold hashTableDtorPodCanonAtom
  rw [List.append_assoc, word32OfBytesLE_append_right _ _ 0x1c
    (by simp [hashTableDtorPodPrefixBytes])]
  simp only [hashTableDtorPodPrefixBytes, List.length_cons, List.length_nil]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem dtorPod_word_suffix (nodeSize off : Nat) (h : 0x20 ≤ off) :
    Arm64.word32OfBytesLE (hashTableDtorPodCanonAtom nodeSize).bytes off =
      Arm64.word32OfBytesLE hashTableDtorPodSuffixBytes (off - 0x20) := by
  unfold hashTableDtorPodCanonAtom
  have hlen : (hashTableDtorPodPrefixBytes ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize)).length = 0x20 := by
    simp [hashTableDtorPodPrefixBytes, Arm64.leBytes32]
  rw [word32OfBytesLE_append_right _ _ off (by omega), hlen]

/-- Bucket-array teardown (`+0x2c..+0x54`) for POD `~__hash_table()`. -/
private theorem dtorPod_buckets_canon {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock allocPre allocAfterBuckets
          bucketsPtr (bc.toNat * 8) deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {R : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 32 + deleteStack ≤ cap)
    (hf32 : 32 ≤ rb0.sp.toNat)
    (hx19 : rb.x19 = rb0.x0) (hsp : rb.sp = rb0.sp - 32#64)
    (hcs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x29 := rb0.x29 }) :
    Reaches onExit (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x2c)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
        ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
        ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗
        ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
        allocPre ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp cap ∗
          ptsToU64 rb0.x0 .full 0#64 ∗
          ptsToU64 (rb0.x0 + 8#64) .full bc ∗
          (if bc = 0#64 then allocPre else allocAfterBuckets) ∗ R) := by
  have hlen := hashTableDtorPodCanonAtom_bytes_length nodeSize
  have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  -- Unpack pure facts from CxxBucketListAt
  refine Reaches.mono_pre (P' :=
    ⌜buckets.length = bc.toNat ∧ bc.toNat < 2 ^ 61 ∧ (bc = 0#64 ↔ bucketsPtr = 0#64)⌝ ∗
    (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (leBytes64 bucketsPtr) ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
       ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       (if bc = 0#64 then emp
        else PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8)) ∗
       allocPre ∗ R)))
    (by
      simp only [CxxBucketListAt]
      ipm enter as [hC, hR, hSb, h29, h30, h20, h19, hB0, hB8, [pure hP, hArr], hAl, hRest]
      ipm frame!) ?_
  refine Reaches.pure_left fun ⟨hblen, hblt, hbc_iff⟩ => ?_
  -- +0x2c: ldr x0, [x19]
  refine step_atom_memRead_noReloc hCode
    (off := 0x2c) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x2c (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .ldr .W64 .X64 false .x0 (.Offset .x19 0#64))
    (by rw [dtorPod_word_suffix nodeSize 0x2c (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x19 + 0#64, 8) = _; rw [hx19, BitVec.add_zero])
    (by simp [leBytes64])
    (rb' := { rb with x0 := bucketsPtr })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x30: str xzr, [x19]
  have hpc30 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x2c) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x30 := by bv_omega
  rw [dtorPod_id, hpc30]
  refine step_atom_memWrite_ptsTo_noReloc hCode
    (off := 0x30) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x30 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .str .X64 .xzr (.Offset .x19 0#64))
    (by rw [dtorPod_word_suffix nodeSize 0x30 (by omega)]; decide)
    rfl
    (rb' := { rb with x0 := bucketsPtr })
    (newBs := leBytes64 0#64)
    (by rw [evalMemWrite?_str64_offset]; change some (rb.x19 + 0#64, leBytes64 0#64, _, _) = _; rw [hx19, BitVec.add_zero])
    (by simp [leBytes64])
    ?_
  -- +0x34: cbz x0, #24 -> +0x4c
  have hpc34 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x30) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x34 := by bv_omega
  rw [dtorPod_id, hpc34]
  have hPair2019 : (ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
      ptsToU64 (rb0.sp - 8#64) .full rb0.x19) =
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) := by
    have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
    rw [← h8]; exact (ptsToU64_pair_eq (rb0.sp - 16#64) .full rb0.x20 rb0.x19).symm
  have hPair2930 : (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
      ptsToU64 (rb0.sp - 24#64) .full rb0.x30) =
      ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) := by
    have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
    rw [← h24]; exact (ptsToU64_pair_eq (rb0.sp - 32#64) .full rb0.x29 rb0.x30).symm
  have haddr16 : rb.sp + 16#64 = rb0.sp - 16#64 := by rw [hsp]; bv_omega
  have hspBack : rb.sp + 32#64 = rb0.sp := by rw [hsp]; bv_omega
  by_cases hbc0 : bc = 0#64
  · have hbp0 : bucketsPtr = 0#64 := hbc_iff.mp hbc0
    simp only [hbc0, ↓reduceIte]
    refine step_atom_pure_noReloc hCode
      (off := 0x34) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x34 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 false .x0 24#64)
      (by rw [dtorPod_word_suffix nodeSize 0x34 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ hbp0)
      ?_
    -- +0x4c: ldp x20, x19, [sp, #16]
    have hpc4c : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x34) + 24#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x4c := by bv_omega
    rw [dtorPod_id, hpc4c]
    refine Reaches.mono_pre (by
      rw [← hPair2019]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr } ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x4c) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x4c (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ldp .W64 false .x20 .x19 (.Offset .sp 16#64))
      (by rw [dtorPod_word_suffix nodeSize 0x4c (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_offset]; change some (rb.sp + 16#64, 16) = _; rw [haddr16])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20 })
      (by rw [evalMemReadFinish?_ldp64_offset]; rfl)
      ?_
    -- +0x50: ldp x29, x30, [sp], #32
    have hpc50 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x4c) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x50 := by bv_omega
    rw [dtorPod_id, hpc50]
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x50) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x50 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 32#64))
      (by rw [dtorPod_word_suffix nodeSize 0x50 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; change some (rb.sp, 16) = _; rw [hsp])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x54: ret
    have hpc54 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x50) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x54 := by bv_omega
    rw [dtorPod_id, hpc54]
    refine step_atom_pure_noReloc hCode
      (off := 0x54) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x54 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ret .x30)
      (by rw [dtorPod_word_suffix nodeSize 0x54 (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    let rbEnd : MachineRegs :=
      { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbEnd ∗ StackBelow rb0.sp cap ∗
        ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R) ?_ ?_
    · ipm enter as [hC, hR, hP1, hSb, hP2, hB0, hB8, hAl, hRest]
      ipm update hU1 consuming hP1 by ptsTo_pair_to_uninit16 (rb0.sp - 32#64) rb0.x29 rb0.x30
      ipm update hU2 consuming hP2 by ptsTo_pair_to_uninit16 (rb0.sp - 16#64) rb0.x20 rb0.x19
      ipm update intro
      ipm have hU32 consuming [hU1, hU2] by
        (show (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16) ⊢
            ptsToUninit (rb0.sp - 32#64) 32 from
          ptsToUninit_coalesce_entails (addr1 := rb0.sp - 32#64) (addr2 := rb0.sp - 16#64)
            (m := 16) (n := 16) (by bv_omega))
      ipm have hStk consuming [hSb, hU32] by
        stackBelow_remerge (cap := cap) (frameSz := 32) (by omega) hf32
      ipm frame!
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
      ipm enter as [_, hR, hStk, hB0, hB8, hAl, hRest]
      ipm goal split; · ipm goal pure; rfl
      ipm goal exists rbEnd
      ipm goal split
      · ipm goal pure
        exact {
          x19_eq := rfl, x20_eq := rfl, x21_eq := hcs.x21_eq, x22_eq := hcs.x22_eq,
          x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
          x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq
        }
      · ipm frame!
  · have hbpNe : bucketsPtr ≠ 0#64 := fun h => hbc0 (hbc_iff.mpr h)
    simp only [hbc0, ↓reduceIte]
    refine step_atom_pure_noReloc hCode
      (off := 0x34) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x34 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 false .x0 24#64)
      (by rw [dtorPod_word_suffix nodeSize 0x34 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ hbpNe)
      ?_
    -- +0x38: ldr x8, [x19, #8]
    have hpc38 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x34) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x38 := by bv_omega
    rw [dtorPod_id, hpc38]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr } ∗ ptsTo (rb0.x0 + 8#64) .full (leBytes64 bc) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
         ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x38) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x38 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ldr .W64 .X64 false .x8 (.Offset .x19 8#64))
      (by rw [dtorPod_word_suffix nodeSize 0x38 (by omega)]; decide)
      rfl
      (width := 8)
      (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x19 + 8#64, 8) = _; rw [hx19])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x8 := bc })
      (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
      ?_
    -- +0x3c: ldp x20, x19, [sp, #16]
    have hpc3c : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x38) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x3c := by bv_omega
    rw [dtorPod_id, hpc3c]
    refine Reaches.mono_pre (by
      rw [← hPair2019]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x8 := bc } ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x3c) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x3c (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ldp .W64 false .x20 .x19 (.Offset .sp 16#64))
      (by rw [dtorPod_word_suffix nodeSize 0x3c (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_offset]; change some (rb.sp + 16#64, 16) = _; rw [haddr16])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x8 := bc, x19 := rb0.x19, x20 := rb0.x20 })
      (by rw [evalMemReadFinish?_ldp64_offset]; rfl)
      ?_
    -- +0x40: lsl x1, x8, #3
    have hpc40 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x3c) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x40 := by bv_omega
    rw [dtorPod_id, hpc40]
    refine step_atom_pure_noReloc hCode
      (off := 0x40) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x40 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .bitfield .W64 .UBFM .x1 .x8 61 60)
      (by rw [dtorPod_word_suffix nodeSize 0x40 (by omega)]; decide)
      (evalPureInstr_lsl_x1_x8_3 _ _)
      ?_
    -- +0x44: ldp x29, x30, [sp], #32
    have hpc44 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x40) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x44 := by bv_omega
    rw [dtorPod_id, hpc44]
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc, x19 := rb0.x19, x20 := rb0.x20 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x44) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x44 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 32#64))
      (by rw [dtorPod_word_suffix nodeSize 0x44 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; change some (rb.sp, 16) = _; rw [hsp])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc, x19 := rb0.x19, x20 := rb0.x20,
                        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x48: b _ZdlPvm (tail call)
    have hpc48 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x44) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x48 := by bv_omega
    rw [dtorPod_id, hpc48]
    let rbTail : MachineRegs :=
      { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc, x19 := rb0.x19, x20 := rb0.x20,
                sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    let delBSpec := hashDeleteSizedCallSpec bucketBlock allocPre allocAfterBuckets
      bucketsPtr (bc.toNat * 8) deleteStack
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp cap ∗ delBSpec.toAbiSpec.pre rbTail ∗
        (ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗ R)) ?_ ?_
    · ipm enter as [hC, hR, hP1, hSb, hP2, hB0, hB8, hArr, hBlk, hAl, hRest]
      ipm update hU1 consuming hP1 by ptsTo_pair_to_uninit16 (rb0.sp - 32#64) rb0.x29 rb0.x30
      ipm update hU2 consuming hP2 by ptsTo_pair_to_uninit16 (rb0.sp - 16#64) rb0.x20 rb0.x19
      ipm update hUArr consuming hArr by ptsToU64Array_to_uninit hblen hblt
      ipm update intro
      ipm have hU32 consuming [hU1, hU2] by
        (show (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16) ⊢
            ptsToUninit (rb0.sp - 32#64) 32 from
          ptsToUninit_coalesce_entails (addr1 := rb0.sp - 32#64) (addr2 := rb0.sp - 16#64)
            (m := 16) (n := 16) (by bv_omega))
      ipm have hStk consuming [hSb, hU32] by
        stackBelow_remerge (cap := cap) (frameSz := 32) (by omega) hf32
      dsimp only [delBSpec]
      rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
      simp only [rbTail, bc_shl3_eq_ofNat_mul8 hblt]
      ipm frame!
    let rJump : RelocSite :=
      { offset := 0x48, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
    have hJumpCall : AbiCallOk onExit
        (pl.callTarget canonHashTableDtorPodId 0x48 rJump.target) ctx
        delBSpec.toAbiSpec .sysv :=
      abiCallOk_callTarget_of_liveVeneer (r := rJump) rfl (hDelBuckets hbc0)
        (fun v hv => Entails.trans hVenLive (HashTableDtorPodLiveVeneersLoaded.get
          (by simp [hashTableDtorPodCanonAtom, rJump]) (Or.inr rfl) (Or.inr rfl) hv))
    refine step_atom_tail_jump26_conseq (r := rJump) (rb0 := rb0) (rb := rbTail) hCode
      (off := 0x48)
      (by simp [hashTableDtorPodCanonAtom, relocSiteAt, rJump])
      rfl rfl rfl
      (by rw [dtorPod_word_suffix nodeSize 0x48 (by omega)]; decide)
      (dtorPod_align nodeSize)
      rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := hcs.x21_eq, x22_eq := hcs.x22_eq,
        x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
        x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
      hsp0
      (by dsimp only [delBSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
            CallSig.c]; omega)
      hJumpCall
      (fun _ _ => by
        dsimp only [delBSpec]
        rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post]
        sep_perm)

/-- Single-iteration step (`+0x18..+0x28`) for POD `~__hash_table()`. -/
private theorem dtorPod_iter_canon {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1))
          p nodeSize deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {n0 : CxxHashEntry α} {nextPtr : BitVec 64} {k : Nat}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 32 + deleteStack ≤ cap)
    (hne0 : n0.ptr ≠ 0#64) (hx0 : rb.x0 = n0.ptr) (hsp : rb.sp = rb0.sp - 32#64)
    (hcont : ∀ rb1 : MachineRegs,
      CalleeSavedPreserved { rb with x20 := nextPtr, x1 := BitVec.ofNat 64 nodeSize } rb1 →
      Reaches onExit
        (if nextPtr = 0#64 then pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x2c
         else pl.atomAddr canonHashTableDtorPodId + 0x18#64)
        (ctx ∗ regsOwn { rb1 with x0 := nextPtr } ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          allocState (k + 1) ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr canonHashTableDtorPodId + 0x18#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        ptsToU64 n0.ptr .full nextPtr ∗
        ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
        pay n0.ptr n0.val ∗
        allocState k ∗ Frame)
      post := by
  have hlen := hashTableDtorPodCanonAtom_bytes_length nodeSize
  -- +0x18: ldr x20, [x0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ ptsTo n0.ptr .full (leBytes64 nextPtr) ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗ pay n0.ptr n0.val ∗ allocState k ∗ Frame)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x18) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x18 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .ldr .W64 .X64 false .x20 (.Offset .x0 0#64))
    (by rw [dtorPod_word_prefix nodeSize 0x18 (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x0 + 0#64, 8) = _; rw [hx0, BitVec.add_zero])
    (by simp [leBytes64])
    (rb' := { rb with x20 := nextPtr })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x1c: mov w1, #nodeSize
  have hpc1c : (pl.atomAddr canonHashTableDtorPodId + 0x18#64) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x1c := by bv_omega
  rw [dtorPod_id, hpc1c]
  refine step_atom_pure_noReloc hCode
    (off := 0x1c) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x1c (by decide) (by decide))
    (dtorPod_align nodeSize)
    (by rw [dtorPod_word_mov]; exact decode_hashTableMovW1Word hlt)
    (evalPureInstr_movz_w1 _ hlt _)
    ?_
  -- +0x20: bl _ZdlPvm
  have hpc20 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x1c) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x20 := by bv_omega
  rw [dtorPod_id, hpc20]
  let delSpec := hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1))
    n0.ptr nodeSize deleteStack
  let rbDel : MachineRegs := { rb with x20 := nextPtr, x1 := BitVec.ofNat 64 nodeSize }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbDel ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
      delSpec.toAbiSpec.pre rbDel ∗ Frame) ?_ ?_
  · ipm enter as [hC, hR, hN0, hS, hN8, hPay, hAlloc, hF]
    ipm update [hTail, hBlk] consuming hPay by hpay n0.ptr n0.val hne0
    ipm update hU consuming [hN0, hN8, hTail] by
      hashNodePod_to_uninit (p := n0.ptr) (next := nextPtr) (hash := n0.hash) hge
    ipm update intro
    dsimp only [delSpec]
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
    simp only [rbDel, hx0]
    ipm frame!
  have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  let rDel : RelocSite :=
    { offset := 0x20, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  have hDelCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDtorPodId 0x20 rDel.target) ctx
      delSpec.toAbiSpec delSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDel) rfl (hDel n0.ptr k)
      (fun v hv => Entails.trans hVenLive (HashTableDtorPodLiveVeneersLoaded.get
        (by simp [hashTableDtorPodCanonAtom, rDel]) (Or.inl rfl) (Or.inl rfl) hv))
  have hSpCur : rbDel.sp = rb0.sp - 32#64 := hsp
  rw [← hSpCur]
  refine step_atom_call26_frameX30 delSpec.toAbiSpec_frameX30 hCode
    (off := 0x20) (r := rDel)
    (by simp [hashTableDtorPodCanonAtom, relocSiteAt, rDel])
    rfl rfl rfl
    (by rw [dtorPod_word_suffix nodeSize 0x20 (by omega)]; decide)
    (dtorPod_align nodeSize)
    (by rw [hSpCur]; exact hsp32)
    (by dsimp only [delSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
          CallSig.c]; omega)
    hDelCall
    (fun rb1 hcs1 => ?_)
  -- +0x24: mov x0, x20
  have hpc24 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x20) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x24 := by bv_omega
  rw [dtorPod_id, hpc24]
  have h20_eq : rb1.x20 = nextPtr := hcs1.x20_eq
  refine step_atom_pure_noReloc hCode
    (off := 0x24) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x24 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0)
    (by rw [dtorPod_word_suffix nodeSize 0x24 (by omega)]; decide)
    (rb' := { rb1 with x0 := nextPtr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb1 with x0 := rb1.x20 }) = _; rw [h20_eq])
    ?_
  -- +0x28: cbnz x20, #-16
  have hpc28 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x24) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x28 := by bv_omega
  rw [dtorPod_id, hpc28]
  by_cases hNext0 : nextPtr = 0#64
  · refine step_atom_pure_noReloc hCode
      (off := 0x28) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x28 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 true .x20 (-16#64))
      (by rw [dtorPod_word_suffix nodeSize 0x28 (by omega)]; decide)
      (evalPureInstr_cbnz64_eq _ _ (show rb1.x20 = 0#64 by rw [h20_eq, hNext0]))
      ?_
    have hpc2c : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x28) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x2c := by bv_omega
    rw [dtorPod_id, hpc2c]
    have hc := hcont rb1 hcs1
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpCur, hNext0]; sep_perm) hc
  · refine step_atom_pure_noReloc hCode
      (off := 0x28) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x28 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 true .x20 (-16#64))
      (by rw [dtorPod_word_suffix nodeSize 0x28 (by omega)]; decide)
      (evalPureInstr_cbnz64_ne _ _ (show rb1.x20 ≠ 0#64 by rw [h20_eq]; exact hNext0))
      ?_
    have hpcBack : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x28) + (-16#64) =
        pl.atomAddr canonHashTableDtorPodId + 0x18#64 := by bv_omega
    rw [dtorPod_id, hpcBack]
    have hc := hcont rb1 hcs1
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpCur]; sep_perm) hc

/-- Loop induction (`+0x18..+0x54`) for POD `~__hash_table()`. -/
private theorem dtorPod_loop_canon {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1))
          p nodeSize deleteStack))
    (rb0 : MachineRegs) (cap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 32 + deleteStack ≤ cap) (hf32 : 32 ≤ rb0.sp.toNat) :
    ∀ (ns : List (CxxHashEntry α)) (n0 : CxxHashEntry α) (k : Nat) (rb : MachineRegs)
      (R : SepProp),
      (bc ≠ 0#64 →
        ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
          (hashDeleteSizedCallSpec bucketBlock (allocState (k + (n0 :: ns).length))
            allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) →
      rb.x0 = n0.ptr →
      rb.x19 = rb0.x0 →
      rb.sp = rb0.sp - 32#64 →
      CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x29 := rb0.x29 } →
      Reaches onExit (pl.atomAddr canonHashTableDtorPodId + 0x18#64)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
          ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
          ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
          ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
          ptsToU64 rb0.x0 .full bucketsPtr ∗
          ptsToU64 (rb0.x0 + 8#64) .full bc ∗
          CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
          HashNodeListAt pay n0.ptr (n0 :: ns) ∗
          allocState k ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp cap ∗
            ptsToU64 rb0.x0 .full 0#64 ∗
            ptsToU64 (rb0.x0 + 8#64) .full bc ∗
            (if bc = 0#64 then allocState (k + (n0 :: ns).length) else allocAfterBuckets) ∗ R) := by
  intro ns
  induction ns with
  | nil =>
    intro n0 k rb R hDelB hx0 hx19 hsp hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_nil]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full 0#64 ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState k ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h20, h19, hB0, hB8, hArr,
          [pure hP, hN0, hN8, hPay, pure _], hAl, hRest]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne => ?_
    refine dtorPod_iter_canon hge hlt pay nodeBlock allocState hpay hCode hVenLive hDel
      hsp0 hcap hne hx0 hsp fun rb1 hcs1 => ?_
    simp only [↓reduceIte]
    have hBuk := dtorPod_buckets_canon bucketBlock (allocState (k + 1)) allocAfterBuckets
      bucketsPtr bc buckets hCode hVenLive hDelB (rb0 := rb0) (rb := { rb1 with x0 := 0#64 })
      (cap := cap) (R := R) hsp0 hcap hf32
      (by rw [hcs1.x19_eq]; exact hx19)
      (by rw [hcs1.sp_eq]; exact hsp)
      { x19_eq := rfl, x20_eq := rfl,
        x21_eq := hcs1.x21_eq.trans hcs.x21_eq,
        x22_eq := hcs1.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs1.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs1.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs1.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs1.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs1.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs1.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs1.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs1.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs1.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs1.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs1.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs1.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs1.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs1.d15_eq.trans hcs.d15_eq }
    exact Reaches.mono_pre (by sep_perm) hBuk
  | cons n1 rest ih =>
    intro n0 k rb R hDelB hx0 hx19 hsp hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_cons]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64 ∧ n1.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full n1.ptr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState k ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
        HashNodeListAt pay n1.ptr (n1 :: rest) ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h20, h19, hB0, hB8, hArr,
          [pure hP0, hN0, hN8, hPay, [pure hP1, hT1, hT2, hT3, hT4]], hAl, hRest]
        rcases hP0 with ⟨_, hne0⟩
        rcases hP1 with ⟨_, hne1⟩
        simp only [hashNodeListAt_cons]
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hne0, hne1⟩ => ?_
    refine dtorPod_iter_canon hge hlt pay nodeBlock allocState hpay hCode hVenLive hDel
      hsp0 hcap hne0 hx0 hsp fun rb1 hcs1 => ?_
    simp only [hne1, ↓reduceIte]
    have hlenEq : k + 1 + (n1 :: rest).length = k + (n0 :: n1 :: rest).length := by
      simp only [List.length_cons]; omega
    have hDelB' : bc ≠ 0#64 →
        ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
          (hashDeleteSizedCallSpec bucketBlock (allocState (k + 1 + (n1 :: rest).length))
            allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack) := by
      rw [hlenEq]; exact hDelB
    have hRec := ih n1 (k + 1) { rb1 with x0 := n1.ptr } R hDelB' rfl
      (by rw [hcs1.x19_eq]; exact hx19)
      (by rw [hcs1.sp_eq]; exact hsp)
      { x19_eq := rfl, x20_eq := rfl,
        x21_eq := hcs1.x21_eq.trans hcs.x21_eq,
        x22_eq := hcs1.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs1.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs1.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs1.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs1.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs1.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs1.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs1.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs1.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs1.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs1.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs1.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs1.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs1.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs1.d15_eq.trans hcs.d15_eq }
    rw [hlenEq] at hRec
    exact Reaches.mono_pre (by sep_perm) hRec

/-- Canonical `AbiCallOk` for POD `~__hash_table()` (`hashTableDtorPodCanonAtom nodeSize`). -/
private theorem dtorPod_canon_abiCallOk {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr canonHashTableDtorPodId) ctx
      (hashTableDtorPodRawSpec pay bucketBlock allocState allocAfterBuckets
        bucketsPtr bc buckets ns k deleteStack) .sysv := by
  have hlen := hashTableDtorPodCanonAtom_bytes_length nodeSize
  intro rb0 cap hsp0 hcap
  rw [hashTableDtorPodRawSpec, hashTableDtorPodRawCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  have hcap' : 32 + deleteStack ≤ cap := hcap
  have hpc0 : pl.atomAddr canonHashTableDtorPodId =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0 := by bv_omega
  rw [hpc0]
  have hStkSplit := stackBelow_split32_16_16 (sp0 := rb0.sp) (cap := cap) (by omega)
  -- +0x00: stp x29, x30, [sp, #-32]!
  refine Reaches.mono_pre (P' := ⌜32 ≤ rb0.sp.toNat⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 32#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToUninit (rb0.sp - 16#64) 16 ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       ptsToU64 (rb0.x0 + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState k))) (by
    ipm enter as [hC, hR, hSb, [hB0, hB8, hH, hArr, hList, hAl]]
    ipm have [pure hf32, hRem, h16a, h16b] consuming hSb by hStkSplit
    have hl16 : (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length = 16 := by simp [leBytes64]
    rw [hl16]
    ipm frame!) ?_
  refine Reaches.pure_left fun hf32 => ?_
  refine step_atom_memWrite_uninit_noReloc hCode
    (off := 0x00) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x00 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .stp .W64 .x29 .x30 (.PreIndex .sp (-32#64)))
    (by rw [dtorPod_word_prefix nodeSize 0x00 (by omega)]; decide)
    (checkRegSPAlignedPure_sp_of_mod16 hsp0)
    (rb' := { rb0 with sp := rb0.sp - 32#64 })
    (by rw [evalMemWrite?_stp64_pre_sp, show rb0.sp + (-32#64) = rb0.sp - 32#64 by bv_omega]; rfl)
    ?_
  -- +0x04: stp x20, x19, [sp, #16]
  have hpc04 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x04 := by bv_omega
  rw [dtorPod_id, hpc04]
  have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  have haddr16 : (rb0.sp - 32#64) + 16#64 = rb0.sp - 16#64 := by bv_omega
  refine Reaches.mono_pre (by
    have hl16 : (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length = 16 := by simp [leBytes64]
    rw [hl16]; sep_perm : _ ⊢
    ctx ∗ regsOwn { rb0 with sp := rb0.sp - 32#64 } ∗
      ptsToUninit (rb0.sp - 16#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length ∗
      (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       ptsToU64 (rb0.x0 + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState k)) ?_
  refine step_atom_memWrite_uninit_noReloc hCode
    (off := 0x04) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x04 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .stp .W64 .x20 .x19 (.Offset .sp 16#64))
    (by rw [dtorPod_word_prefix nodeSize 0x04 (by omega)]; decide)
    (checkRegSPAlignedPure_sp_of_mod16 hsp32)
    (rb' := { rb0 with sp := rb0.sp - 32#64 })
    (by rw [evalMemWrite?_stp64_offset_sp]; simp only [haddr16]; rfl)
    ?_
  -- +0x08: mov x19, x0
  have hpc08 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x04) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x08 := by bv_omega
  rw [dtorPod_id, hpc08]
  refine step_atom_pure_noReloc hCode
    (off := 0x08) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x08 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0)
    (by rw [dtorPod_word_prefix nodeSize 0x08 (by omega)]; decide)
    (rb' := { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0 })
    (by rw [evalPureInstr_mov64_reg]; rfl)
    ?_
  -- +0x0c: ldr x0, [x0, #16]
  have hpc0c : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x08) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x0c := by bv_omega
  rw [dtorPod_id, hpc0c]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0 } ∗
      ptsTo (rb0.x0 + 16#64) .full (leBytes64 (hashHeadPtr CxxHashEntry.ptr ns)) ∗
      (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState k)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x0c) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x0c (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .ldr .W64 .X64 false .x0 (.Offset .x0 16#64))
    (by rw [dtorPod_word_prefix nodeSize 0x0c (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; rfl)
    (by simp [leBytes64])
    (rb' := { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0, x0 := hashHeadPtr CxxHashEntry.ptr ns })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x10: mov x29, sp
  have hpc10 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x0c) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x10 := by bv_omega
  rw [dtorPod_id, hpc10]
  refine step_atom_pure_noReloc hCode
    (off := 0x10) (by decide) (by omega)
    (dtorPod_reloc_none nodeSize 0x10 (by decide) (by decide))
    (dtorPod_align nodeSize)
    (inst := .addSubImm .W64 .ADD .x29 .sp 0#12 false)
    (by rw [dtorPod_word_prefix nodeSize 0x10 (by omega)]; decide)
    (evalPureInstr_mov_x29_sp _ _)
    ?_
  -- +0x14: cbz x0, #24 -> +0x2c
  have hpc14 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x10) + 4#64 =
      pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x14 := by bv_omega
  rw [dtorPod_id, hpc14]
  have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
  have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
  cases ns with
  | nil =>
    simp only [hashHeadPtr_nil, hashNodeListAt_nil, List.length_nil, Nat.add_zero] at hDelBuckets ⊢
    refine step_atom_pure_noReloc hCode
      (off := 0x14) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x14 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 false .x0 24#64)
      (by rw [dtorPod_word_prefix nodeSize 0x14 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ rfl)
      ?_
    have hpc2c : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x14) + 24#64 =
        pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x2c := by bv_omega
    rw [dtorPod_id, hpc2c]
    have hBuk := dtorPod_buckets_canon bucketBlock (allocState k) allocAfterBuckets
      bucketsPtr bc buckets hCode hVenLive hDelBuckets (rb0 := rb0)
      (rb := { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0, x0 := 0#64, x29 := rb0.sp - 32#64 })
      (cap := cap) (R := ptsToU64 (rb0.x0 + 16#64) .full 0#64) hsp0 hcap' hf32 rfl rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
        d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hBuk)
    · rw [ptsToU64_pair_eq (rb0.sp - 32#64), ptsToU64_pair_eq (rb0.sp - 16#64), h24, h8]
      ipm enter as [hC, hR, hH, [h29, h30], [h20, h19], hSb, hB0, hB8, hArr, pure _, hAl]
      ipm frame!
    · intro pc'
      ipm enter as [pure hpc, ⟨rb', [pure hcs', hR, hSb, hB0, hB8, hAl, hH]⟩]
      ipm goal split; · ipm goal pure; exact hpc
      ipm goal exists rb'
      ipm frame!
  | cons n0 rest =>
    simp only [hashHeadPtr_cons] at hDelBuckets ⊢
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0, x0 := n0.ptr, x29 := rb0.sp - 32#64 } ∗
        ptsTo (rb0.x0 + 16#64) .full (leBytes64 n0.ptr) ∗
        (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToU64 rb0.x0 .full bucketsPtr ∗
         ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗
         allocState k)))
      (by
        simp only [hashNodeListAt_cons]
        ipm enter as [hC, hR, hH, hP1, hP2, hSb, hB0, hB8, hArr,
          [pure hP, hN0, hN8, hPay, hRest], hAl]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne => ?_
    refine step_atom_pure_noReloc hCode
      (off := 0x14) (by decide) (by omega)
      (dtorPod_reloc_none nodeSize 0x14 (by decide) (by decide))
      (dtorPod_align nodeSize)
      (inst := .cbz .W64 false .x0 24#64)
      (by rw [dtorPod_word_prefix nodeSize 0x14 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ hne)
      ?_
    have hpc18 : (pl.atomAddr canonHashTableDtorPodId + BitVec.ofNat 64 0x14) + 4#64 =
        pl.atomAddr canonHashTableDtorPodId + 0x18#64 := by bv_omega
    rw [dtorPod_id, hpc18]
    have hLoop := dtorPod_loop_canon hge hlt pay nodeBlock bucketBlock allocState allocAfterBuckets
      bucketsPtr bc buckets hpay hCode hVenLive hDel rb0 cap hsp0 hcap' hf32
      rest n0 k
      { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x0, x0 := n0.ptr, x29 := rb0.sp - 32#64 }
      (ptsToU64 (rb0.x0 + 16#64) .full n0.ptr) hDelBuckets rfl rfl rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
        d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hLoop)
    · rw [ptsToU64_pair_eq (rb0.sp - 32#64), ptsToU64_pair_eq (rb0.sp - 16#64), h24, h8]
      sep_perm
    · intro pc'
      ipm enter as [pure hpc, ⟨rb', [pure hcs', hR, hSb, hB0, hB8, hAl, hH]⟩]
      ipm goal split; · ipm goal pure; exact hpc
      ipm goal exists rb'
      ipm frame!

/-! ## 3. Canonical Proof: Non-Trivial Element `~__hash_table()` (`112` B, `28` insns) -/

private theorem dtorElem_align (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Nat.max (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).align 4 % 4 = 0 := by
  simp [hashTableDtorElemCanonAtom]

private theorem dtorElem_id (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).id = canonHashTableDtorElemId := rfl

private theorem dtorElem_reloc_none (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (h24 : off ≠ 0x24) (h30 : off ≠ 0x30) (h5c : off ≠ 0x5c) :
    relocSiteAt (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).relocs off = none := by
  have h1 : (0x24 == off) = false := by
    cases heq : (0x24 == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h24
  have h2 : (0x30 == off) = false := by
    cases heq : (0x30 == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h30
  have h3 : (0x5c == off) = false := by
    cases heq : (0x5c == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h5c
  simp [hashTableDtorElemCanonAtom, relocSiteAt, h1, h2, h3]

private theorem dtorElem_word_prefix (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (h : off + 4 ≤ 32) :
    Arm64.word32OfBytesLE (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDtorElemPrefixBytes off := by
  unfold hashTableDtorElemCanonAtom
  simp only [List.append_assoc]
  exact word32OfBytesLE_append_left hashTableDtorElemPrefixBytes _ off
    (by simp [hashTableDtorElemPrefixBytes]; omega)

private theorem dtorElem_word_ldr (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Arm64.word32OfBytesLE (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes 0x20 =
      hashTableLdrX21PostWord dtorOff := by
  unfold hashTableDtorElemCanonAtom
  simp only [List.append_assoc]
  rw [word32OfBytesLE_append_right _ _ 0x20 (by simp [hashTableDtorElemPrefixBytes])]
  simp only [hashTableDtorElemPrefixBytes, List.length_cons, List.length_nil]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem dtorElem_word_mid (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (hlo : 0x24 ≤ off) (hhi : off + 4 ≤ 0x2c) :
    Arm64.word32OfBytesLE (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDtorElemMidBytes (off - 0x24) := by
  unfold hashTableDtorElemCanonAtom
  have hlen1 : (hashTableDtorElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff)).length = 0x24 := by
    simp [hashTableDtorElemPrefixBytes, Arm64.leBytes32]
  have hreassoc :
      (((hashTableDtorElemPrefixBytes ++ Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff)) ++
        hashTableDtorElemMidBytes) ++ Arm64.leBytes32 (hashTableMovW1Word nodeSize)) ++
        hashTableDtorElemSuffixBytes =
      (hashTableDtorElemPrefixBytes ++ Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff)) ++
        (hashTableDtorElemMidBytes ++
          (Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++ hashTableDtorElemSuffixBytes)) := by
    simp only [List.append_assoc]
  rw [hreassoc, word32OfBytesLE_append_right _ _ off (by omega), hlen1]
  exact word32OfBytesLE_append_left hashTableDtorElemMidBytes _ (off - 0x24)
    (by simp [hashTableDtorElemMidBytes]; omega)

private theorem dtorElem_word_mov (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Arm64.word32OfBytesLE (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes 0x2c =
      hashTableMovW1Word nodeSize := by
  unfold hashTableDtorElemCanonAtom
  have hlen1 : ((hashTableDtorElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff)) ++
      hashTableDtorElemMidBytes).length = 0x2c := by
    simp [hashTableDtorElemPrefixBytes, Arm64.leBytes32, hashTableDtorElemMidBytes]
  rw [List.append_assoc, word32OfBytesLE_append_right _ _ 0x2c (by omega), hlen1]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem dtorElem_word_suffix (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (h : 0x30 ≤ off) :
    Arm64.word32OfBytesLE (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDtorElemSuffixBytes (off - 0x30) := by
  unfold hashTableDtorElemCanonAtom
  have hlen : (((hashTableDtorElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff)) ++
      hashTableDtorElemMidBytes) ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize)).length = 0x30 := by
    simp [hashTableDtorElemPrefixBytes, Arm64.leBytes32, hashTableDtorElemMidBytes]
  rw [word32OfBytesLE_append_right _ _ off (by omega), hlen]

/-- Bucket-array teardown (`+0x3c..+0x6c`) for non-trivial element `~__hash_table()`. -/
private theorem dtorElem_buckets_canon {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded
      (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock allocPre allocAfterBuckets
          bucketsPtr (bc.toNat * 8) deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {R : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 48 + max dtorStack deleteStack ≤ cap)
    (hf48 : 48 ≤ rb0.sp.toNat)
    (hx19 : rb.x19 = rb0.x0) (hsp : rb.sp = rb0.sp - 48#64)
    (hcs : CalleeSavedPreserved rb0
      { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29 }) :
    Reaches onExit (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x3c)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) (cap - 48) ∗
        ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗
        ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗
        ptsToUninit (rb0.sp - 24#64) 8 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
        ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗
        ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
        allocPre ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp cap ∗
          ptsToU64 rb0.x0 .full 0#64 ∗
          ptsToU64 (rb0.x0 + 8#64) .full bc ∗
          (if bc = 0#64 then allocPre else allocAfterBuckets) ∗ R) := by
  have hlen := hashTableDtorElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  have hsp48 : (rb0.sp - 48#64).toNat % 16 = 0 := by bv_omega
  refine Reaches.mono_pre (P' :=
    ⌜buckets.length = bc.toNat ∧ bc.toNat < 2 ^ 61 ∧ (bc = 0#64 ↔ bucketsPtr = 0#64)⌝ ∗
    (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (leBytes64 bucketsPtr) ∗
      (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
       ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       (if bc = 0#64 then emp
        else PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8)) ∗
       allocPre ∗ R)))
    (by
      simp only [CxxBucketListAt]
      ipm enter as [hC, hR, hSb, h29, h30, h21, hPad, h20, h19, hB0, hB8, [pure hP, hArr], hAl, hRest]
      ipm frame!) ?_
  refine Reaches.pure_left fun ⟨hblen, hblt, hbc_iff⟩ => ?_
  -- +0x3c: ldr x0, [x19]
  refine step_atom_memRead_noReloc hCode
    (off := 0x3c) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x3c (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .ldr .W64 .X64 false .x0 (.Offset .x19 0#64))
    (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x3c (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x19 + 0#64, 8) = _; rw [hx19, BitVec.add_zero])
    (by simp [leBytes64])
    (rb' := { rb with x0 := bucketsPtr })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x40: str xzr, [x19]
  have hpc40 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x3c) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x40 := by bv_omega
  rw [dtorElem_id, hpc40]
  refine step_atom_memWrite_ptsTo_noReloc hCode
    (off := 0x40) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x40 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .str .X64 .xzr (.Offset .x19 0#64))
    (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x40 (by omega)]; decide)
    rfl
    (rb' := { rb with x0 := bucketsPtr })
    (newBs := leBytes64 0#64)
    (by rw [evalMemWrite?_str64_offset]; change some (rb.x19 + 0#64, leBytes64 0#64, _, _) = _; rw [hx19, BitVec.add_zero])
    (by simp [leBytes64])
    ?_
  -- +0x44: cbz x0, #28 -> +0x60
  have hpc44 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x40) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x44 := by bv_omega
  rw [dtorElem_id, hpc44]
  have hPair2019 : (ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
      ptsToU64 (rb0.sp - 8#64) .full rb0.x19) =
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) := by
    have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
    rw [← h8]; exact (ptsToU64_pair_eq (rb0.sp - 16#64) .full rb0.x20 rb0.x19).symm
  have hPair2930 : (ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗
      ptsToU64 (rb0.sp - 40#64) .full rb0.x30) =
      ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) := by
    have h40 : (rb0.sp - 48#64) + 8#64 = rb0.sp - 40#64 := by bv_omega
    rw [← h40]; exact (ptsToU64_pair_eq (rb0.sp - 48#64) .full rb0.x29 rb0.x30).symm
  have haddr32 : rb.sp + 32#64 = rb0.sp - 16#64 := by rw [hsp]; bv_omega
  have haddr16 : rb.sp + 16#64 = rb0.sp - 32#64 := by rw [hsp]; bv_omega
  have hspBack : rb.sp + 48#64 = rb0.sp := by rw [hsp]; bv_omega
  have hFrameMerge :
      (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗
       ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
        |==> StackBelow rb0.sp cap := by
    ipm enter as [hSb, hP1, h21, hPad, hP2]
    ipm update hU1 consuming hP1 by ptsTo_pair_to_uninit16 (rb0.sp - 48#64) rb0.x29 rb0.x30
    ipm update hU21 consuming h21 by AtomSep.ptsToU64_to_uninit (rb0.sp - 32#64) rb0.x21
    ipm update hU2 consuming hP2 by ptsTo_pair_to_uninit16 (rb0.sp - 16#64) rb0.x20 rb0.x19
    ipm update intro
    ipm have hU24 consuming [hU1, hU21] by
      (show (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 32#64) 8) ⊢
          ptsToUninit (rb0.sp - 48#64) 24 from
        ptsToUninit_coalesce_entails (addr1 := rb0.sp - 48#64) (addr2 := rb0.sp - 32#64)
          (m := 16) (n := 8) (by bv_omega))
    ipm have hU32 consuming [hU24, hPad] by
      (show (ptsToUninit (rb0.sp - 48#64) 24 ∗ ptsToUninit (rb0.sp - 24#64) 8) ⊢
          ptsToUninit (rb0.sp - 48#64) 32 from
        ptsToUninit_coalesce_entails (addr1 := rb0.sp - 48#64) (addr2 := rb0.sp - 24#64)
          (m := 24) (n := 8) (by bv_omega))
    ipm have hU48 consuming [hU32, hU2] by
      (show (ptsToUninit (rb0.sp - 48#64) 32 ∗ ptsToUninit (rb0.sp - 16#64) 16) ⊢
          ptsToUninit (rb0.sp - 48#64) 48 from
        ptsToUninit_coalesce_entails (addr1 := rb0.sp - 48#64) (addr2 := rb0.sp - 16#64)
          (m := 32) (n := 16) (by bv_omega))
    ipm have hStk consuming [hSb, hU48] by
      stackBelow_remerge (cap := cap) (frameSz := 48) (by omega) hf48
    ipm goal exact hStk
  by_cases hbc0 : bc = 0#64
  · have hbp0 : bucketsPtr = 0#64 := hbc_iff.mp hbc0
    simp only [hbc0, ↓reduceIte]
    refine step_atom_pure_noReloc hCode
      (off := 0x44) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x44 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x0 28#64)
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x44 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ hbp0)
      ?_
    -- +0x60: ldp x20, x19, [sp, #32]
    have hpc60 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x44) + 28#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x60 := by bv_omega
    rw [dtorElem_id, hpc60]
    refine Reaches.mono_pre (by
      rw [← hPair2019]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr } ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x60) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x60 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x20 .x19 (.Offset .sp 32#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x60 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_offset]; change some (rb.sp + 32#64, 16) = _; rw [haddr32])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20 })
      (by rw [evalMemReadFinish?_ldp64_offset]; rfl)
      ?_
    -- +0x64: ldr x21, [sp, #16]
    have hpc64 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x60) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x64 := by bv_omega
    rw [dtorElem_id, hpc64]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x21) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
         ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x64) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x64 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldr .W64 .X64 false .x21 (.Offset .sp 16#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x64 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 8)
      (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.sp + 16#64, 8) = _; rw [haddr16])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21 })
      (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
      ?_
    -- +0x68: ldp x29, x30, [sp], #48
    have hpc68 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x64) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x68 := by bv_omega
    rw [dtorElem_id, hpc68]
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21 } ∗
        ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x68) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x68 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 48#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x68 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; change some (rb.sp, 16) = _; rw [hsp])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
                        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x6c: ret
    have hpc6c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x68) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x6c := by bv_omega
    rw [dtorElem_id, hpc6c]
    refine step_atom_pure_noReloc hCode
      (off := 0x6c) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x6c (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ret .x30)
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x6c (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    let rbEnd : MachineRegs :=
      { rb with x0 := bucketsPtr, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
                sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbEnd ∗ StackBelow rb0.sp cap ∗
        ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗ allocPre ∗ R) ?_ ?_
    · ipm enter as [hC, hR, hP1, hSb, h21, hPad, hP2, hB0, hB8, hAl, hRest]
      ipm update hStk consuming [hSb, hP1, h21, hPad, hP2] by hFrameMerge
      ipm update intro
      ipm frame!
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
      ipm enter as [_, hR, hStk, hB0, hB8, hAl, hRest]
      ipm goal split; · ipm goal pure; rfl
      ipm goal exists rbEnd
      ipm goal split
      · ipm goal pure
        exact {
          x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := hcs.x22_eq,
          x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
          x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq
        }
      · ipm frame!
  · have hbpNe : bucketsPtr ≠ 0#64 := fun h => hbc0 (hbc_iff.mpr h)
    simp only [hbc0, ↓reduceIte]
    refine step_atom_pure_noReloc hCode
      (off := 0x44) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x44 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x0 28#64)
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x44 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ hbpNe)
      ?_
    -- +0x48: ldr x8, [x19, #8]
    have hpc48 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x44) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x48 := by bv_omega
    rw [dtorElem_id, hpc48]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr } ∗ ptsTo (rb0.x0 + 8#64) .full (leBytes64 bc) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x48) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x48 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldr .W64 .X64 false .x8 (.Offset .x19 8#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x48 (by omega)]; decide)
      rfl
      (width := 8)
      (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x19 + 8#64, 8) = _; rw [hx19])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x8 := bc })
      (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
      ?_
    -- +0x4c: ldp x20, x19, [sp, #32]
    have hpc4c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x48) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x4c := by bv_omega
    rw [dtorElem_id, hpc4c]
    refine Reaches.mono_pre (by
      rw [← hPair2019]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x8 := bc } ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x4c) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x4c (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x20 .x19 (.Offset .sp 32#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x4c (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_offset]; change some (rb.sp + 32#64, 16) = _; rw [haddr32])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x8 := bc, x19 := rb0.x19, x20 := rb0.x20 })
      (by rw [evalMemReadFinish?_ldp64_offset]; rfl)
      ?_
    -- +0x50: ldr x21, [sp, #16]
    have hpc50 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x4c) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x50 := by bv_omega
    rw [dtorElem_id, hpc50]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x8 := bc, x19 := rb0.x19, x20 := rb0.x20 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x21) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
         ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x50) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x50 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldr .W64 .X64 false .x21 (.Offset .sp 16#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x50 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 8)
      (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.sp + 16#64, 8) = _; rw [haddr16])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x8 := bc, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21 })
      (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
      ?_
    -- +0x54: lsl x1, x8, #3
    have hpc54 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x50) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x54 := by bv_omega
    rw [dtorElem_id, hpc54]
    refine step_atom_pure_noReloc hCode
      (off := 0x54) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x54 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .bitfield .W64 .UBFM .x1 .x8 61 60)
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x54 (by omega)]; decide)
      (evalPureInstr_lsl_x1_x8_3 _ _)
      ?_
    -- +0x58: ldp x29, x30, [sp], #48
    have hpc58 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x54) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x58 := by bv_omega
    rw [dtorElem_id, hpc58]
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc,
                              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21 } ∗
        ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8) ∗
         allocPre ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x58) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x58 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 48#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x58 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp] using hsp48))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; change some (rb.sp, 16) = _; rw [hsp])
      (by simp [leBytes64])
      (rb' := { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc,
                        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
                        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x5c: b _ZdlPvm (tail call)
    have hpc5c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x58) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x5c := by bv_omega
    rw [dtorElem_id, hpc5c]
    let rbTail : MachineRegs :=
      { rb with x0 := bucketsPtr, x1 := bc <<< 3, x8 := bc,
                x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
                sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    let delBSpec := hashDeleteSizedCallSpec bucketBlock allocPre allocAfterBuckets
      bucketsPtr (bc.toNat * 8) deleteStack
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp cap ∗ delBSpec.toAbiSpec.pre rbTail ∗
        (ptsToU64 rb0.x0 .full 0#64 ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗ R)) ?_ ?_
    · ipm enter as [hC, hR, hP1, hSb, h21, hPad, hP2, hB0, hB8, hArr, hBlk, hAl, hRest]
      ipm update hStk consuming [hSb, hP1, h21, hPad, hP2] by hFrameMerge
      ipm update hUArr consuming hArr by ptsToU64Array_to_uninit hblen hblt
      ipm update intro
      dsimp only [delBSpec]
      rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
      simp only [rbTail, bc_shl3_eq_ofNat_mul8 hblt]
      ipm frame!
    let rJump : RelocSite :=
      { offset := 0x5c, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
    have hJumpCall : AbiCallOk onExit
        (pl.callTarget canonHashTableDtorElemId 0x5c rJump.target) ctx
        delBSpec.toAbiSpec .sysv :=
      abiCallOk_callTarget_of_liveVeneer (r := rJump) rfl (hDelBuckets hbc0)
        (fun v hv => Entails.trans hVenLive (HashTableDtorElemLiveVeneersLoaded.get
          (by simp [hashTableDtorElemCanonAtom, rJump]) (Or.inr rfl) (Or.inr (Or.inr rfl)) hv))
    refine step_atom_tail_jump26_conseq (r := rJump) (rb0 := rb0) (rb := rbTail) hCode
      (off := 0x5c)
      (by simp [hashTableDtorElemCanonAtom, relocSiteAt, rJump])
      rfl rfl rfl
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x5c (by omega)]; decide)
      (dtorElem_align dtorOff nodeSize dtorWeak)
      rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := hcs.x22_eq,
        x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
        x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
      hsp0
      (by dsimp only [delBSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
            CallSig.c]; omega)
      hJumpCall
      (fun _ _ => by
        dsimp only [delBSpec]
        rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post]
        sep_perm)

/-- Single-iteration step (`+0x1c..+0x38`) for non-trivial element `~__hash_table()`. -/
private theorem dtorElem_iter_canon {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded
      (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {n0 : CxxHashEntry α} {nextPtr : BitVec 64} {s : S}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 48 + max dtorStack deleteStack ≤ cap)
    (hne0 : n0.ptr ≠ 0#64) (hx20 : rb.x20 = n0.ptr) (hsp : rb.sp = rb0.sp - 48#64)
    (hcont : ∀ rb2 : MachineRegs,
      CalleeSavedPreserved { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x21 := nextPtr } rb2 →
      Reaches onExit
        (if nextPtr = 0#64 then pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x3c
         else pl.atomAddr canonHashTableDtorElemId + 0x1c#64)
        (ctx ∗ regsOwn { rb2 with x20 := nextPtr } ∗
          StackBelow (rb0.sp - 48#64) (cap - 48) ∗
          allocState (delStep (dtorStep s n0.val)) ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr canonHashTableDtorElemId + 0x1c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) (cap - 48) ∗
        ptsToU64 n0.ptr .full nextPtr ∗
        ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
        pay n0.ptr n0.val ∗
        allocState s ∗ Frame)
      post := by
  have hlen := hashTableDtorElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  -- +0x1c: mov x0, x20
  refine step_atom_pure_noReloc hCode
    (off := 0x1c) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x1c (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0)
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x1c (by omega)]; decide)
    (rb' := { rb with x0 := n0.ptr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb with x0 := rb.x20 }) = _; rw [hx20])
    ?_
  -- +0x20: ldr x21, [x0], #dtorOff
  have hpc20 : (pl.atomAddr canonHashTableDtorElemId + 0x1c#64) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x20 := by bv_omega
  rw [dtorElem_id, hpc20]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn { rb with x0 := n0.ptr } ∗ ptsTo n0.ptr .full (leBytes64 nextPtr) ∗
      (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗ pay n0.ptr n0.val ∗ allocState s ∗ Frame)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x20) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x20 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (by rw [dtorElem_word_ldr]; exact decode_hashTableLdrX21PostWord hOffLt)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_post]; rfl)
    (by simp [leBytes64])
    (rb' := { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x21 := nextPtr })
    (by rw [evalMemReadFinish?_ldr64_post]; rfl)
    ?_
  -- +0x24: bl elemDtor
  have hpc24 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x20) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x24 := by bv_omega
  rw [dtorElem_id, hpc24]
  let dtorSpec := hashElemDtorCallSpec elemRep dtorSize (allocState s)
    (allocState (dtorStep s n0.val)) (n0.ptr + BitVec.ofNat 64 dtorOff) n0.val dtorStack
  let rbAfterLdr : MachineRegs :=
    { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x21 := nextPtr }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbAfterLdr ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
      dtorSpec.toAbiSpec.pre rbAfterLdr ∗
      (ptsToU64 n0.ptr .full nextPtr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       ptsToUninit (n0.ptr + 16#64) (dtorOff - 16) ∗
       ptsToUninit (n0.ptr + BitVec.ofNat 64 (dtorOff + dtorSize))
         (nodeSize - (dtorOff + dtorSize)) ∗
       nodeBlock n0.ptr nodeSize ∗ Frame)) ?_ ?_
  · ipm enter as [hC, hR, hN0, hSb, hN8, hPay, hAl, hF]
    ipm update [hElem, hPre, hSuf, hBlk] consuming hPay by hpay n0.ptr n0.val hne0
    ipm update intro
    dsimp only [dtorSpec]
    rw [hashElemDtorCallSpec, callSpec_fn1_void_pre]
    simp only [rbAfterLdr]
    ipm frame!
  have hsp48 : (rb0.sp - 48#64).toNat % 16 = 0 := by bv_omega
  let rDtor : RelocSite :=
    { offset := 0x24, kind := .call26, target := .sym stdHashTableElemDtorSym dtorWeak, addend := 0 }
  have hDtorCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDtorElemId 0x24 rDtor.target) ctx
      dtorSpec.toAbiSpec dtorSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDtor) rfl
      (hDtor (n0.ptr + BitVec.ofNat 64 dtorOff) n0.val s)
      (fun v hv => Entails.trans hVenLive (HashTableDtorElemLiveVeneersLoaded.get
        (by simp [hashTableDtorElemCanonAtom, rDtor]) (Or.inl rfl) (Or.inl rfl) hv))
  have hSpCur : rbAfterLdr.sp = rb0.sp - 48#64 := hsp
  rw [← hSpCur]
  refine step_atom_call26_frameX30 dtorSpec.toAbiSpec_frameX30 hCode
    (off := 0x24) (r := rDtor)
    (by simp [hashTableDtorElemCanonAtom, relocSiteAt, rDtor])
    rfl rfl hDtorDef
    (by rw [dtorElem_word_mid dtorOff nodeSize dtorWeak 0x24 (by omega) (by omega)]; decide)
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (by rw [hSpCur]; exact hsp48)
    (by dsimp only [dtorSpec, CallSpec.toAbiSpec, hashElemDtorCallSpec, CallSpec.fn1_void,
          CallSig.c]; omega)
    hDtorCall
    (fun rb1 hcs1 => ?_)
  -- +0x28: mov x0, x20
  have hpc28 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x24) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x28 := by bv_omega
  rw [dtorElem_id, hpc28]
  have h20_1 : rb1.x20 = n0.ptr := by rw [hcs1.x20_eq]; exact hx20
  have h21_1 : rb1.x21 = nextPtr := hcs1.x21_eq
  have hsp_1 : rb1.sp = rb0.sp - 48#64 := by rw [hcs1.sp_eq, hSpCur]
  refine step_atom_pure_noReloc hCode
    (off := 0x28) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x28 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0)
    (by rw [dtorElem_word_mid dtorOff nodeSize dtorWeak 0x28 (by omega) (by omega)]; decide)
    (rb' := { rb1 with x0 := n0.ptr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb1 with x0 := rb1.x20 }) = _; rw [h20_1])
    ?_
  -- +0x2c: mov w1, #nodeSize
  have hpc2c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x28) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x2c := by bv_omega
  rw [dtorElem_id, hpc2c]
  refine step_atom_pure_noReloc hCode
    (off := 0x2c) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x2c (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (by rw [dtorElem_word_mov]; exact decode_hashTableMovW1Word hSizeLt)
    (evalPureInstr_movz_w1 _ hSizeLt _)
    ?_
  -- +0x30: bl _ZdlPvm
  have hpc30 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x2c) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x30 := by bv_omega
  rw [dtorElem_id, hpc30]
  let delSpec := hashDeleteSizedCallSpec nodeBlock (allocState (dtorStep s n0.val))
    (allocState (delStep (dtorStep s n0.val))) n0.ptr nodeSize deleteStack
  let rbDel : MachineRegs := { rb1 with x0 := n0.ptr, x1 := BitVec.ofNat 64 nodeSize }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbDel ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
      delSpec.toAbiSpec.pre rbDel ∗ Frame) ?_ ?_
  · dsimp only [dtorSpec]
    rw [hashElemDtorCallSpec, callSpec_fn1_void_post, hSpCur]
    ipm enter as [hC, hR, hSb, [hUmid, hAl], hN0, hN8, hPre, hSuf, hBlk, hF]
    ipm update hU consuming [hN0, hN8, hPre, hUmid, hSuf] by
      hashNodeElem_to_uninit (p := n0.ptr) (next := nextPtr) (hash := n0.hash) hOffGe hEnd
    ipm update intro
    dsimp only [delSpec]
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
    simp only [rbDel]
    ipm frame!
  let rDel : RelocSite :=
    { offset := 0x30, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  have hDelCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDtorElemId 0x30 rDel.target) ctx
      delSpec.toAbiSpec delSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDel) rfl
      (hDel n0.ptr (dtorStep s n0.val))
      (fun v hv => Entails.trans hVenLive (HashTableDtorElemLiveVeneersLoaded.get
        (by simp [hashTableDtorElemCanonAtom, rDel]) (Or.inl rfl) (Or.inr (Or.inl rfl)) hv))
  have hSpDel : rbDel.sp = rb0.sp - 48#64 := hsp_1
  rw [← hSpDel]
  refine step_atom_call26_frameX30 delSpec.toAbiSpec_frameX30 hCode
    (off := 0x30) (r := rDel)
    (by simp [hashTableDtorElemCanonAtom, relocSiteAt, rDel])
    rfl rfl rfl
    (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x30 (by omega)]; decide)
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (by rw [hSpDel]; exact hsp48)
    (by dsimp only [delSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
          CallSig.c]; omega)
    hDelCall
    (fun rb2 hcs2 => ?_)
  -- +0x34: mov x20, x21
  have hpc34 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x30) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x34 := by bv_omega
  rw [dtorElem_id, hpc34]
  have h21_2 : rb2.x21 = nextPtr := by rw [hcs2.x21_eq]; exact h21_1
  refine step_atom_pure_noReloc hCode
    (off := 0x34) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x34 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x20 .xzr .x21 .LSL 0)
    (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x34 (by omega)]; decide)
    (rb' := { rb2 with x20 := nextPtr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb2 with x20 := rb2.x21 }) = _; rw [h21_2])
    ?_
  -- +0x38: cbnz x21, #-28
  have hpc38 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x34) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x38 := by bv_omega
  rw [dtorElem_id, hpc38]
  have hcs12 : CalleeSavedPreserved rbAfterLdr rb2 :=
    { x19_eq := hcs2.x19_eq.trans hcs1.x19_eq,
      x20_eq := hcs2.x20_eq.trans hcs1.x20_eq,
      x21_eq := hcs2.x21_eq.trans hcs1.x21_eq,
      x22_eq := hcs2.x22_eq.trans hcs1.x22_eq,
      x23_eq := hcs2.x23_eq.trans hcs1.x23_eq,
      x24_eq := hcs2.x24_eq.trans hcs1.x24_eq,
      x25_eq := hcs2.x25_eq.trans hcs1.x25_eq,
      x26_eq := hcs2.x26_eq.trans hcs1.x26_eq,
      x27_eq := hcs2.x27_eq.trans hcs1.x27_eq,
      x28_eq := hcs2.x28_eq.trans hcs1.x28_eq,
      x29_eq := hcs2.x29_eq.trans hcs1.x29_eq,
      sp_eq := hcs2.sp_eq.trans hcs1.sp_eq,
      d8_eq := hcs2.d8_eq.trans hcs1.d8_eq,
      d9_eq := hcs2.d9_eq.trans hcs1.d9_eq,
      d10_eq := hcs2.d10_eq.trans hcs1.d10_eq,
      d11_eq := hcs2.d11_eq.trans hcs1.d11_eq,
      d12_eq := hcs2.d12_eq.trans hcs1.d12_eq,
      d13_eq := hcs2.d13_eq.trans hcs1.d13_eq,
      d14_eq := hcs2.d14_eq.trans hcs1.d14_eq,
      d15_eq := hcs2.d15_eq.trans hcs1.d15_eq }
  by_cases hNext0 : nextPtr = 0#64
  · refine step_atom_pure_noReloc hCode
      (off := 0x38) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x38 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 true .x21 (-28#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x38 (by omega)]; decide)
      (evalPureInstr_cbnz64_eq _ _ (show rb2.x21 = 0#64 by rw [h21_2, hNext0]))
      ?_
    have hpc3c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x38) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x3c := by bv_omega
    rw [dtorElem_id, hpc3c]
    have hc := hcont rb2 hcs12
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpDel, hNext0]; sep_perm) hc
  · refine step_atom_pure_noReloc hCode
      (off := 0x38) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x38 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 true .x21 (-28#64))
      (by rw [dtorElem_word_suffix dtorOff nodeSize dtorWeak 0x38 (by omega)]; decide)
      (evalPureInstr_cbnz64_ne _ _ (show rb2.x21 ≠ 0#64 by rw [h21_2]; exact hNext0))
      ?_
    have hpcBack : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x38) + (-28#64) =
        pl.atomAddr canonHashTableDtorElemId + 0x1c#64 := by bv_omega
    rw [dtorElem_id, hpcBack]
    have hc := hcont rb2 hcs12
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpDel]; sep_perm) hc

/-- Loop induction (`+0x1c..+0x6c`) for non-trivial element `~__hash_table()`. -/
private theorem dtorElem_loop_canon {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded
      (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (rb0 : MachineRegs) (cap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 48 + max dtorStack deleteStack ≤ cap) (hf48 : 48 ≤ rb0.sp.toNat) :
    ∀ (ns : List (CxxHashEntry α)) (n0 : CxxHashEntry α) (s : S) (rb : MachineRegs)
      (R : SepProp),
      (bc ≠ 0#64 →
        ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
          (hashDeleteSizedCallSpec bucketBlock
            (allocState (hashDtorFoldState dtorStep delStep s (n0 :: ns)))
            allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) →
      rb.x20 = n0.ptr →
      rb.x19 = rb0.x0 →
      rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved rb0
        { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29 } →
      Reaches onExit (pl.atomAddr canonHashTableDtorElemId + 0x1c#64)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 48#64) (cap - 48) ∗
          ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗
          ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
          ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗
          ptsToUninit (rb0.sp - 24#64) 8 ∗
          ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
          ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
          ptsToU64 rb0.x0 .full bucketsPtr ∗
          ptsToU64 (rb0.x0 + 8#64) .full bc ∗
          CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
          HashNodeListAt pay n0.ptr (n0 :: ns) ∗
          allocState s ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp cap ∗
            ptsToU64 rb0.x0 .full 0#64 ∗
            ptsToU64 (rb0.x0 + 8#64) .full bc ∗
            (if bc = 0#64 then allocState (hashDtorFoldState dtorStep delStep s (n0 :: ns))
             else allocAfterBuckets) ∗ R) := by
  intro ns
  induction ns with
  | nil =>
    intro n0 s rb R hDelB hx20 hx19 hsp hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_nil, hashDtorFoldState_cons, hashDtorFoldState_nil]
      at hDelB ⊢
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToU64 n0.ptr .full 0#64 ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState s ∗
       (ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h21, hPad, h20, h19, hB0, hB8, hArr,
          [pure hP, hN0, hN8, hPay, pure _], hAl, hRest]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne => ?_
    refine dtorElem_iter_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock allocState
      dtorStep delStep hpay hCode hVenLive hDtorDef hDtor hDel hsp0 hcap hne hx20 hsp
      fun rb2 hcs12 => ?_
    simp only [↓reduceIte]
    have hBuk := dtorElem_buckets_canon (dtorStack := dtorStack) bucketBlock
      (allocState (delStep (dtorStep s n0.val))) allocAfterBuckets bucketsPtr bc buckets
      hCode hVenLive hDelB (rb0 := rb0) (rb := { rb2 with x20 := 0#64 }) (cap := cap) (R := R)
      hsp0 hcap hf48
      (by rw [hcs12.x19_eq]; exact hx19)
      (by rw [hcs12.sp_eq]; exact hsp)
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
        x22_eq := hcs12.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs12.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs12.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs12.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs12.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs12.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs12.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs12.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs12.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs12.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs12.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs12.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs12.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs12.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs12.d15_eq.trans hcs.d15_eq }
    exact Reaches.mono_pre (by sep_perm) hBuk
  | cons n1 rest ih =>
    intro n0 s rb R hDelB hx20 hx19 hsp hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_cons]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64 ∧ n1.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToU64 n0.ptr .full n1.ptr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState s ∗
       (ptsToU64 (rb0.sp - 48#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 40#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 32#64) .full rb0.x21 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        ptsToU64 rb0.x0 .full bucketsPtr ∗ ptsToU64 (rb0.x0 + 8#64) .full bc ∗
        CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
        HashNodeListAt pay n1.ptr (n1 :: rest) ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h21, hPad, h20, h19, hB0, hB8, hArr,
          [pure hP0, hN0, hN8, hPay, [pure hP1, hT1, hT2, hT3, hT4]], hAl, hRest]
        rcases hP0 with ⟨_, hne0⟩
        rcases hP1 with ⟨_, hne1⟩
        simp only [hashNodeListAt_cons]
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hne0, hne1⟩ => ?_
    refine dtorElem_iter_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock allocState
      dtorStep delStep hpay hCode hVenLive hDtorDef hDtor hDel hsp0 hcap hne0 hx20 hsp
      fun rb2 hcs12 => ?_
    simp only [hne1, ↓reduceIte]
    have hRec := ih n1 (delStep (dtorStep s n0.val)) { rb2 with x20 := n1.ptr } R hDelB rfl
      (by rw [hcs12.x19_eq]; exact hx19)
      (by rw [hcs12.sp_eq]; exact hsp)
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
        x22_eq := hcs12.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs12.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs12.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs12.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs12.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs12.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs12.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs12.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs12.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs12.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs12.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs12.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs12.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs12.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs12.d15_eq.trans hcs.d15_eq }
    exact Reaches.mono_pre (by sep_perm) hRec

/-- Canonical `AbiCallOk` for non-trivial element `~__hash_table()`. -/
private theorem dtorElem_canon_abiCallOk {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded
      (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr canonHashTableDtorElemId) ctx
      (hashTableDtorElemRawSpec pay bucketBlock allocState dtorStep delStep allocAfterBuckets
        bucketsPtr bc buckets ns s0 dtorStack deleteStack) .sysv := by
  have hlen := hashTableDtorElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  intro rb0 cap hsp0 hcap
  rw [hashTableDtorElemRawSpec, hashTableDtorElemRawCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  have hcap' : 48 + max dtorStack deleteStack ≤ cap := hcap
  have hpc0 : pl.atomAddr canonHashTableDtorElemId =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0 := by bv_omega
  rw [hpc0]
  have hStkSplit := stackBelow_split48_16_8_8_16 (sp0 := rb0.sp) (cap := cap) (by omega)
  -- +0x00: stp x29, x30, [sp, #-48]!
  refine Reaches.mono_pre (P' := ⌜48 ≤ rb0.sp.toNat⌝ ∗
    (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 48#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
      (StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToUninit (rb0.sp - 32#64) 8 ∗
       ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsToUninit (rb0.sp - 16#64) 16 ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       ptsToU64 (rb0.x0 + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState s0))) (by
    ipm enter as [hC, hR, hSb, [hB0, hB8, hH, hArr, hList, hAl]]
    ipm have [pure hf48, hRem, h16a, h8a, h8b, h16b] consuming hSb by hStkSplit
    have hl16 : (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length = 16 := by simp [leBytes64]
    rw [hl16]
    ipm frame!) ?_
  refine Reaches.pure_left fun hf48 => ?_
  refine step_atom_memWrite_uninit_noReloc hCode
    (off := 0x00) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x00 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .stp .W64 .x29 .x30 (.PreIndex .sp (-48#64)))
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x00 (by omega)]; decide)
    (checkRegSPAlignedPure_sp_of_mod16 hsp0)
    (rb' := { rb0 with sp := rb0.sp - 48#64 })
    (by rw [evalMemWrite?_stp64_pre_sp, show rb0.sp + (-48#64) = rb0.sp - 48#64 by bv_omega]; rfl)
    ?_
  -- +0x04: stp x20, x19, [sp, #32]
  have hpc04 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x04 := by bv_omega
  rw [dtorElem_id, hpc04]
  have hsp48 : (rb0.sp - 48#64).toNat % 16 = 0 := by bv_omega
  have haddr32 : (rb0.sp - 48#64) + 32#64 = rb0.sp - 16#64 := by bv_omega
  refine Reaches.mono_pre (by
    have hl16 : (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length = 16 := by simp [leBytes64]
    rw [hl16]; sep_perm : _ ⊢
    ctx ∗ regsOwn { rb0 with sp := rb0.sp - 48#64 } ∗
      ptsToUninit (rb0.sp - 16#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length ∗
      (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToUninit (rb0.sp - 32#64) 8 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       ptsToU64 (rb0.x0 + 16#64) .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState s0)) ?_
  refine step_atom_memWrite_uninit_noReloc hCode
    (off := 0x04) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x04 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .stp .W64 .x20 .x19 (.Offset .sp 32#64))
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x04 (by omega)]; decide)
    (checkRegSPAlignedPure_sp_of_mod16 hsp48)
    (rb' := { rb0 with sp := rb0.sp - 48#64 })
    (by rw [evalMemWrite?_stp64_offset_sp]; simp only [haddr32]; rfl)
    ?_
  -- +0x08: ldr x20, [x0, #16]
  have hpc08 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x04) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x08 := by bv_omega
  rw [dtorElem_id, hpc08]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn { rb0 with sp := rb0.sp - 48#64 } ∗
      ptsTo (rb0.x0 + 16#64) .full (leBytes64 (hashHeadPtr CxxHashEntry.ptr ns)) ∗
      (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToUninit (rb0.sp - 32#64) 8 ∗ ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState s0)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x08) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x08 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .ldr .W64 .X64 false .x20 (.Offset .x0 16#64))
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x08 (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; rfl)
    (by simp [leBytes64])
    (rb' := { rb0 with sp := rb0.sp - 48#64, x20 := hashHeadPtr CxxHashEntry.ptr ns })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x0c: mov x19, x0
  have hpc0c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x08) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x0c := by bv_omega
  rw [dtorElem_id, hpc0c]
  refine step_atom_pure_noReloc hCode
    (off := 0x0c) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x0c (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0)
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x0c (by omega)]; decide)
    (rb' := { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := hashHeadPtr CxxHashEntry.ptr ns })
    (by rw [evalPureInstr_mov64_reg]; rfl)
    ?_
  -- +0x10: str x21, [sp, #16]
  have hpc10 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x0c) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x10 := by bv_omega
  rw [dtorElem_id, hpc10]
  have haddr16 : (rb0.sp - 48#64) + 16#64 = rb0.sp - 32#64 := by bv_omega
  refine Reaches.mono_pre (by
    have hl8 : (leBytes64 rb0.x21).length = 8 := by simp [leBytes64]
    rw [hl8]; sep_perm : _ ⊢
    ctx ∗ regsOwn { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := hashHeadPtr CxxHashEntry.ptr ns } ∗
      ptsToUninit (rb0.sp - 32#64) (leBytes64 rb0.x21).length ∗
      (ptsTo (rb0.x0 + 16#64) .full (leBytes64 (hashHeadPtr CxxHashEntry.ptr ns)) ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       StackBelow (rb0.sp - 48#64) (cap - 48) ∗
       ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsToU64 rb0.x0 .full bucketsPtr ∗
       ptsToU64 (rb0.x0 + 8#64) .full bc ∗
       CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr ns) ns ∗
       allocState s0)) ?_
  refine step_atom_memWrite_uninit_noReloc hCode
    (off := 0x10) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x10 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .str .X64 .x21 (.Offset .sp 16#64))
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x10 (by omega)]; decide)
    (checkRegSPAlignedPure_sp_of_mod16 hsp48)
    (rb' := { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := hashHeadPtr CxxHashEntry.ptr ns })
    (by rw [evalMemWrite?_str64_offset]; simp only [MachineRegs.readReg64, haddr16]; rfl)
    ?_
  -- +0x14: mov x29, sp
  have hpc14 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x10) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x14 := by bv_omega
  rw [dtorElem_id, hpc14]
  refine step_atom_pure_noReloc hCode
    (off := 0x14) (by decide) (by omega)
    (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x14 (by decide) (by decide) (by decide))
    (dtorElem_align dtorOff nodeSize dtorWeak)
    (inst := .addSubImm .W64 .ADD .x29 .sp 0#12 false)
    (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x14 (by omega)]; decide)
    (evalPureInstr_mov_x29_sp _ _)
    ?_
  -- +0x18: cbz x20, #36 -> +0x3c
  have hpc18 : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x14) + 4#64 =
      pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x18 := by bv_omega
  rw [dtorElem_id, hpc18]
  have h40 : (rb0.sp - 48#64) + 8#64 = rb0.sp - 40#64 := by bv_omega
  have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
  cases ns with
  | nil =>
    simp only [hashHeadPtr_nil, hashNodeListAt_nil, hashDtorFoldState_nil] at hDelBuckets ⊢
    refine step_atom_pure_noReloc hCode
      (off := 0x18) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x18 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x20 36#64)
      (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x18 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ rfl)
      ?_
    have hpc3c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x18) + 36#64 =
        pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x3c := by bv_omega
    rw [dtorElem_id, hpc3c]
    have hBuk := dtorElem_buckets_canon (dtorStack := dtorStack) bucketBlock (allocState s0)
      allocAfterBuckets bucketsPtr bc buckets hCode hVenLive hDelBuckets (rb0 := rb0)
      (rb := { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := 0#64, x29 := rb0.sp - 48#64 })
      (cap := cap) (R := ptsToU64 (rb0.x0 + 16#64) .full 0#64) hsp0 hcap' hf48 rfl rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
        d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hBuk)
    · rw [ptsToU64_pair_eq (rb0.sp - 48#64), ptsToU64_pair_eq (rb0.sp - 16#64), h40, h8]
      ipm enter as [hC, hR, h21, hH, [h29, h30], [h20, h19], hSb, hPad, hB0, hB8, hArr, pure _, hAl]
      ipm frame!
    · intro pc'
      ipm enter as [pure hpc, ⟨rb', [pure hcs', hR, hSb, hB0, hB8, hAl, hH]⟩]
      ipm goal split; · ipm goal pure; exact hpc
      ipm goal exists rb'
      ipm frame!
  | cons n0 rest =>
    simp only [hashHeadPtr_cons] at hDelBuckets ⊢
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := n0.ptr, x29 := rb0.sp - 48#64 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x21) ∗
        (ptsTo (rb0.x0 + 16#64) .full (leBytes64 n0.ptr) ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsToUninit (rb0.sp - 24#64) 8 ∗
         ptsToU64 rb0.x0 .full bucketsPtr ∗
         ptsToU64 (rb0.x0 + 8#64) .full bc ∗
         CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗
         allocState s0)))
      (by
        simp only [hashNodeListAt_cons]
        ipm enter as [hC, hR, h21, hH, hP1, hP2, hSb, hPad, hB0, hB8, hArr,
          [pure hP, hN0, hN8, hPay, hRest], hAl]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne => ?_
    refine step_atom_pure_noReloc hCode
      (off := 0x18) (by decide) (by omega)
      (dtorElem_reloc_none dtorOff nodeSize dtorWeak 0x18 (by decide) (by decide) (by decide))
      (dtorElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x20 36#64)
      (by rw [dtorElem_word_prefix dtorOff nodeSize dtorWeak 0x18 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ hne)
      ?_
    have hpc1c : (pl.atomAddr canonHashTableDtorElemId + BitVec.ofNat 64 0x18) + 4#64 =
        pl.atomAddr canonHashTableDtorElemId + 0x1c#64 := by bv_omega
    rw [dtorElem_id, hpc1c]
    have hLoop := dtorElem_loop_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock bucketBlock
      allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets hpay hCode hVenLive
      hDtorDef hDtor hDel rb0 cap hsp0 hcap' hf48 rest n0 s0
      { rb0 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := n0.ptr, x29 := rb0.sp - 48#64 }
      (ptsToU64 (rb0.x0 + 16#64) .full n0.ptr) hDelBuckets rfl rfl rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
        d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hLoop)
    · rw [ptsToU64_pair_eq (rb0.sp - 48#64), ptsToU64_pair_eq (rb0.sp - 16#64), h40, h8]
      sep_perm
    · intro pc'
      ipm enter as [pure hpc, ⟨rb', [pure hcs', hR, hSb, hB0, hB8, hAl, hH]⟩]
      ipm goal split; · ipm goal pure; exact hpc
      ipm goal exists rb'
      ipm frame!

/-! ## 4. Public Exported `~__hash_table()` Theorems (POD & Non-Trivial Element) -/

public section

/-- Raw live-veneer `AbiCallOk` for POD `~__hash_table()` over `HashNodeListAt` and
    `CxxBucketListAt`. -/
theorem libcxx_hashTable_dtor_pod_raw_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (_halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodRawSpec pay bucketBlock allocState allocAfterBuckets
        bucketsPtr bc buckets ns k deleteStack) .sysv := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableDtorPodId real.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize) pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDtorPod_match hMatch)
  have hVen' : ctx ⊢ HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize) pl' :=
    Entails.trans hVenLive (hashTableDtorPodLiveVeneersLoaded_of_match hMatch)
  have hAddr : pl'.atomAddr canonHashTableDtorPodId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, hashAtomIdMap1]
  have hDel' : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack) := by
    intro p k'; simpa [pl', pullPlacement0] using hDel p k'
  have hDelB' : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack) := by
    intro hne; simpa [pl', pullPlacement0] using hDelBuckets hne
  rw [← hAddr]
  exact dtorPod_canon_abiCallOk hge hlt pay nodeBlock bucketBlock allocState allocAfterBuckets
    hpay bucketsPtr bc buckets ns k hCode' hVen' hDel' hDelB'

/-- Raw live-veneer `FnSpecAt` for POD `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_pod_raw_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodRawCallSpec pay bucketBlock allocState allocAfterBuckets
        bucketsPtr bc buckets ns k deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_raw_liveVeneers_abi_ok hge hlt halign8 pay
    nodeBlock bucketBlock allocState allocAfterBuckets hpay bucketsPtr bc buckets ns k hMatch
    hCode hVenLive hDel hDelBuckets)

/-- Allocator-parametric `AbiCallOk` for POD `~__hash_table()` over `CxxHashTableRawAt`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState allocAfterBuckets bucketsPtr bc buckets ns mlf k deleteStack) .sysv := by
  let pay : BitVec 64 → α → SepProp := fun p v => elemRep (p + valOff) v ∗ nodeBlock p nodeSize
  have hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize) := by
    intro p a hne
    ipm enter as [hE, hB]
    ipm update hU consuming hE by helem p a hne
    ipm update intro
    ipm frame!
  have hRaw := libcxx_hashTable_dtor_pod_raw_liveVeneers_abi_ok hge hlt halign8 pay
    nodeBlock bucketBlock allocState allocAfterBuckets hpay bucketsPtr bc buckets ns k
    hMatch hCode hVenLive hDel hDelBuckets
  intro rb cap hsp hcap
  rw [hashTableDtorPodSpec, hashTableDtorPodCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  let F : SepProp :=
    ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 ns.length) ∗
    ptsToU32 (rb.x0 + 32#64) .full mlf ∗
    (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (rb.x0 + 36#64) .full pad)
  have hStep := Reaches.frame F (hRaw rb cap hsp hcap)
  refine Reaches.bupd_post (Reaches.mono_pre ?_ (Reaches.mono_post ?_ hStep))
  · dsimp only [F]
    rw [hashTableDtorPodRawSpec, hashTableDtorPodRawCallSpec, callSpec_fn1_void_pre]
    simp only [CxxHashTableRawAt]
    ipm enter as [hC, hR, hSb, [[pure _, hB0, hB8, h24, h32, h36, hArr, hChain], hAl]]
    ipm have [hSent, hList] consuming hChain by
      cxxHashChainAt_to_hashNodeListAt valOff elemRep (fun p => nodeBlock p nodeSize)
        (rb.x0 + 16#64) ns
    ipm frame!
  · intro pc'
    simp only [hashTableDtorPodRawSpec, hashTableDtorPodRawCallSpec, callSpec_fn1_void_post]
    ipm enter as [[pure hpc, ⟨rb', [pure hcs, hR, hSb, [hB0, hB8, hSent, hAl]]⟩], [h24, h32, h36]]
    ipm update hObj consuming [hB0, hB8, hSent, h24, h32, h36] by
      hashTableObj_to_uninit (thisPtr := rb.x0) (w0 := 0#64) (w8 := bc)
        (w16 := hashHeadPtr CxxHashEntry.ptr ns) (w24 := BitVec.ofNat 64 ns.length) (mlf := mlf)
    ipm update intro
    ipm goal split; · ipm goal pure; exact hpc
    ipm goal exists rb'
    ipm goal split; · ipm goal pure; exact hcs
    ipm frame!

/-- Allocator-parametric `FnSpecAt` for POD `~__hash_table()` over `CxxHashTableRawAt`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState allocAfterBuckets bucketsPtr bc buckets ns mlf k deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_liveVeneers_abi_ok hge hlt halign8 valOff
    elemRep nodeBlock bucketBlock allocState allocAfterBuckets helem bucketsPtr bc buckets ns mlf k
    hMatch hCode hVenLive hDel hDelBuckets)

/-- Full-`AtomVeneersLoaded` `AbiCallOk` for POD `~__hash_table()` over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_pod_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState allocAfterBuckets bucketsPtr bc buckets ns mlf k deleteStack) .sysv :=
  libcxx_hashTable_dtor_pod_liveVeneers_abi_ok hge hlt halign8 valOff elemRep nodeBlock
    bucketBlock allocState allocAfterBuckets helem bucketsPtr bc buckets ns mlf k hMatch hCode
    (Entails.trans hVen hashTableDtorPod_liveVeneers_of_atomVeneersLoaded) hDel hDelBuckets

/-- Full-`AtomVeneersLoaded` `FnSpecAt` for POD `~__hash_table()` over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_pod_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (k : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock (allocState (k + ns.length))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState allocAfterBuckets bucketsPtr bc buckets ns mlf k deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_abi_ok hge hlt halign8 valOff elemRep nodeBlock
    bucketBlock allocState allocAfterBuckets helem bucketsPtr bc buckets ns mlf k hMatch hCode hVen
    hDel hDelBuckets)

/-- `CxxAbiIface`-specialized `AbiCallOk` for POD `~__hash_table()` over `CxxHashTableRawAt`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodCxxAbiSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail) .sysv := by
  let allocState : Nat → SepProp := fun k =>
    cxx.Heap (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  let allocAfterB : SepProp :=
    cxx.Heap (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize +
      Mallocng.Pure.freePhysRefund (bc.toNat * 8)) slotsAvail
  have hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block (allocState k') (allocState (k' + 1))
          p nodeSize cxx.deleteStackNeed) := by
    intro p k'
    have hstep : physAvail + k' * Mallocng.Pure.freePhysRefund nodeSize +
        Mallocng.Pure.freePhysRefund nodeSize =
        physAvail + (k' + 1) * Mallocng.Pure.freePhysRefund nodeSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    simpa only [allocState, hstep] using
      fnSpecAt_hashDeleteSized_of_cxxAbi cxx hCxx p nodeSize
        (physAvail + k' * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hDelB : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block (allocState (0 + ns.length)) allocAfterB
          bucketsPtr (bc.toNat * 8) cxx.deleteStackNeed) := by
    intro _
    simpa only [allocState, allocAfterB, Nat.zero_add] using
      fnSpecAt_hashDeleteSized_of_cxxAbi cxx hCxx bucketsPtr (bc.toNat * 8)
        (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hOk := libcxx_hashTable_dtor_pod_liveVeneers_abi_ok hge hlt halign8 valOff elemRep
    cxx.Block cxx.Block allocState allocAfterB helem bucketsPtr bc buckets ns mlf 0
    hMatch hCode hVenLive hDel hDelB
  refine hOk.conseq
    (hneed := by
      dsimp only [hashTableDtorPodSpec, hashTableDtorPodCallSpec,
        hashTableDtorPodCxxAbiSpec, hashTableDtorPodCxxAbiCallSpec,
        CallSpec.fn1_void, CallSpec.toAbiSpec, CallSig.c]
      exact Nat.le_refl _) ?_ ?_
  · intro rb
    rw [hashTableDtorPodCxxAbiSpec, hashTableDtorPodCxxAbiCallSpec,
      hashTableDtorPodSpec, hashTableDtorPodCallSpec,
      callSpec_fn1_void_pre, callSpec_fn1_void_pre]
    simp only [allocState, Nat.zero_mul, Nat.add_zero]
    exact Entails.rfl
  · intro rb rb'
    rw [hashTableDtorPodCxxAbiSpec, hashTableDtorPodCxxAbiCallSpec,
      hashTableDtorPodSpec, hashTableDtorPodCallSpec,
      callSpec_fn1_void_post, callSpec_fn1_void_post]
    by_cases hbc0 : bc = 0#64
    · simp only [hbc0, ↓reduceIte, allocState, Nat.zero_add, Nat.add_zero]
      exact Entails.rfl
    · simp only [hbc0, ↓reduceIte, allocAfterB]
      exact Entails.rfl

/-- `CxxAbiIface`-specialized `FnSpecAt` for POD `~__hash_table()` over `CxxHashTableRawAt`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodCxxAbiCallSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt
    halign8 valOff elemRep helem bucketsPtr bc buckets ns mlf physAvail slotsAvail hMatch hCode
    hVenLive)

/-- Full-`AtomVeneersLoaded` `CxxAbiIface`-specialized `AbiCallOk` for POD `~__hash_table()`
    over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_pod_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodCxxAbiSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail) .sysv :=
  libcxx_hashTable_dtor_pod_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt halign8 valOff elemRep
    helem bucketsPtr bc buckets ns mlf physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDtorPod_liveVeneers_of_atomVeneersLoaded)

/-- Full-`AtomVeneersLoaded` `CxxAbiIface`-specialized `FnSpecAt` for POD `~__hash_table()`
    over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_pod_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodCxxAbiCallSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_cxxAbi_abi_ok cxx hCxx hge hlt halign8 valOff
    elemRep helem bucketsPtr bc buckets ns mlf physAvail slotsAvail hMatch hCode hVen)

/-- High-level `CxxHashTableAt` + `CxxAbiIface` `AbiCallOk` for POD `~__hash_table()`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_table_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodTableCxxAbiSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail)
      .sysv := by
  intro rb cap hsp hcap
  rw [hashTableDtorPodTableCxxAbiSpec, hashTableDtorPodTableCxxAbiCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  refine Reaches.mono_pre (P' :=
    ∃ₛ bucketsPtr : BitVec 64, ∃ₛ bc : BitVec 64, ∃ₛ buckets : List (BitVec 64),
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (hashTableDtorPodCxxAbiSpec cxx valOff elemRep nodeSize
          bucketsPtr bc buckets ns mlf physAvail slotsAvail).pre rb)
    (by
      ipm enter as [hC, hR, hSb, [hTbl, hH]]
      ipm have ⟨bp, ⟨bc, ⟨bs, hRaw⟩⟩⟩ consuming hTbl by
        cxxHashTableAt_to_raw valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block rb.x0 ns mlf
      ipm goal exists bp
      ipm goal exists bc
      ipm goal exists bs
      rw [hashTableDtorPodCxxAbiSpec, hashTableDtorPodCxxAbiCallSpec, callSpec_fn1_void_pre]
      ipm frame!) ?_
  refine Reaches.exists_left fun bp => Reaches.exists_left fun bc => Reaches.exists_left fun bs => ?_
  have hOk := libcxx_hashTable_dtor_pod_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt halign8 valOff
    elemRep helem bp bc bs ns mlf physAvail slotsAvail hMatch hCode hVenLive rb cap hsp hcap
  refine Reaches.mono_post ?_ hOk
  intro pc'
  simp only [hashTableDtorPodCxxAbiSpec, hashTableDtorPodCxxAbiCallSpec, callSpec_fn1_void_post]
  ipm enter as [pure hpc, ⟨rb', [pure hcs, hR, hSb, [hObj, hH]]⟩]
  ipm goal split; · ipm goal pure; exact hpc
  ipm goal exists rb'
  ipm goal split; · ipm goal pure; exact hcs
  ipm frame [hR, hSb, hObj]
  ipm goal exists (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize +
    if bc = 0#64 then 0 else Mallocng.Pure.freePhysRefund (bc.toNat * 8))
  ipm goal split; · ipm goal pure; omega
  ipm goal exact hH

/-- High-level `CxxHashTableAt` + `CxxAbiIface` `FnSpecAt` for POD `~__hash_table()`
    (live-site veneers). -/
theorem libcxx_hashTable_dtor_pod_table_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorPodLiveVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodTableCxxAbiCallSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_table_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt
    halign8 valOff elemRep helem ns mlf physAvail slotsAvail hMatch hCode hVenLive)

/-- Full-`AtomVeneersLoaded` high-level `CxxHashTableAt` + `CxxAbiIface` `AbiCallOk` for POD
    `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_pod_table_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorPodTableCxxAbiSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail)
      .sysv :=
  libcxx_hashTable_dtor_pod_table_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt halign8 valOff elemRep
    helem ns mlf physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDtorPod_liveVeneers_of_atomVeneersLoaded)

/-- Full-`AtomVeneersLoaded` high-level `CxxHashTableAt` + `CxxAbiIface` `FnSpecAt` for POD
    `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_pod_table_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 → elemRep (p + valOff) v ⊢ |==> ptsToUninit (p + 16#64) (nodeSize - 16))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorPodTableCxxAbiCallSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_pod_table_cxxAbi_abi_ok cxx hCxx hge hlt halign8
    valOff elemRep helem ns mlf physAvail slotsAvail hMatch hCode hVen)

/-- Raw live-veneer `AbiCallOk` for non-trivial element `~__hash_table()` over `HashNodeListAt`
    and `CxxBucketListAt`. -/
theorem libcxx_hashTable_dtor_elem_raw_liveVeneers_abi_ok {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (_halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemRawSpec pay bucketBlock allocState dtorStep delStep allocAfterBuckets
        bucketsPtr bc buckets ns s0 dtorStack deleteStack) .sysv := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableDtorElemId real.id)
    (hashElemDtorSymMap dtorSym)
  have hCode' : ctx ⊢ CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDtorElem_match hMatch)
  have hVen' : ctx ⊢ HashTableDtorElemLiveVeneersLoaded
      (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak) pl' :=
    Entails.trans hVenLive (hashTableDtorElemLiveVeneersLoaded_of_match hMatch)
  have hAddr : pl'.atomAddr canonHashTableDtorElemId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, hashAtomIdMap1]
  have hDef' : pl'.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false := by
    simpa [pl', pullPlacement0_isUndefWeakTarget, remapTarget, hashElemDtorSymMap] using hDtorDef
  have hDtor' : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack) := by
    intro p v s; simpa [pl', pullPlacement0, hashElemDtorSymMap] using hDtor p v s
  have hne : "_ZdlPvm" ≠ stdHashTableElemDtorSym := by decide
  have hDel' : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack) := by
    intro p s; simpa [pl', pullPlacement0, hashElemDtorSymMap, hne] using hDel p s
  have hDelB' : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack) := by
    intro hbc; simpa [pl', pullPlacement0, hashElemDtorSymMap, hne] using hDelBuckets hbc
  rw [← hAddr]
  exact dtorElem_canon_abiCallOk hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock bucketBlock
    allocState dtorStep delStep allocAfterBuckets hpay bucketsPtr bc buckets ns s0
    hCode' hVen' hDef' hDtor' hDel' hDelB'

/-- Raw live-veneer `FnSpecAt` for non-trivial element `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_elem_raw_liveVeneers_fnSpecAt {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemRawCallSpec pay bucketBlock allocState dtorStep delStep allocAfterBuckets
        bucketsPtr bc buckets ns s0 dtorStack deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_raw_liveVeneers_abi_ok hOffGe hOffLt hEnd
    hSizeLt halign8 pay elemRep nodeBlock bucketBlock allocState dtorStep delStep allocAfterBuckets
    hpay bucketsPtr bc buckets ns s0 hMatch hCode hVenLive hDtorDef hDtor hDel hDelBuckets)

/-- Allocator-parametric `AbiCallOk` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_liveVeneers_abi_ok {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec dtorRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets ns mlf s0
        dtorStack deleteStack) .sysv := by
  let pay : BitVec 64 → α → SepProp := fun p v => elemRep (p + valOff) v ∗ nodeBlock p nodeSize
  have hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize) := by
    intro p a hne
    ipm enter as [hE, hB]
    ipm update [hD, hPre, hSuf] consuming hE by helem p a hne
    ipm update intro
    ipm frame!
  have hRaw := libcxx_hashTable_dtor_elem_raw_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt
    halign8 pay dtorRep nodeBlock bucketBlock allocState dtorStep delStep allocAfterBuckets hpay
    bucketsPtr bc buckets ns s0 hMatch hCode hVenLive hDtorDef hDtor hDel hDelBuckets
  intro rb cap hsp hcap
  rw [hashTableDtorElemSpec, hashTableDtorElemCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  let F : SepProp :=
    ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 ns.length) ∗
    ptsToU32 (rb.x0 + 32#64) .full mlf ∗
    (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (rb.x0 + 36#64) .full pad)
  have hStep := Reaches.frame F (hRaw rb cap hsp hcap)
  refine Reaches.bupd_post (Reaches.mono_pre ?_ (Reaches.mono_post ?_ hStep))
  · dsimp only [F]
    rw [hashTableDtorElemRawSpec, hashTableDtorElemRawCallSpec, callSpec_fn1_void_pre]
    simp only [CxxHashTableRawAt]
    ipm enter as [hC, hR, hSb, [[pure _, hB0, hB8, h24, h32, h36, hArr, hChain], hAl]]
    ipm have [hSent, hList] consuming hChain by
      cxxHashChainAt_to_hashNodeListAt valOff elemRep (fun p => nodeBlock p nodeSize)
        (rb.x0 + 16#64) ns
    ipm frame!
  · intro pc'
    simp only [hashTableDtorElemRawSpec, hashTableDtorElemRawCallSpec, callSpec_fn1_void_post]
    ipm enter as [[pure hpc, ⟨rb', [pure hcs, hR, hSb, [hB0, hB8, hSent, hAl]]⟩], [h24, h32, h36]]
    ipm update hObj consuming [hB0, hB8, hSent, h24, h32, h36] by
      hashTableObj_to_uninit (thisPtr := rb.x0) (w0 := 0#64) (w8 := bc)
        (w16 := hashHeadPtr CxxHashEntry.ptr ns) (w24 := BitVec.ofNat 64 ns.length) (mlf := mlf)
    ipm update intro
    ipm goal split; · ipm goal pure; exact hpc
    ipm goal exists rb'
    ipm goal split; · ipm goal pure; exact hcs
    ipm frame!

/-- Allocator-parametric `FnSpecAt` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_liveVeneers_fnSpecAt {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec dtorRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets ns mlf s0
        dtorStack deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt
    halign8 valOff elemRep dtorRep nodeBlock bucketBlock allocState dtorStep delStep
    allocAfterBuckets helem bucketsPtr bc buckets ns mlf s0 hMatch hCode hVenLive hDtorDef hDtor
    hDel hDelBuckets)

/-- Full-`AtomVeneersLoaded` `AbiCallOk` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_elem_abi_ok {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec dtorRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets ns mlf s0
        dtorStack deleteStack) .sysv :=
  libcxx_hashTable_dtor_elem_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt halign8 valOff elemRep
    dtorRep nodeBlock bucketBlock allocState dtorStep delStep allocAfterBuckets helem bucketsPtr bc
    buckets ns mlf s0 hMatch hCode
    (Entails.trans hVen hashTableDtorElem_liveVeneers_of_atomVeneersLoaded) hDtorDef hDtor hDel
    hDelBuckets

/-- Full-`AtomVeneersLoaded` `FnSpecAt` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_elem_fnSpecAt {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (nodeBlock bucketBlock : BitVec 64 → Nat → SepProp)
    (allocState : S → SepProp) (dtorStep : S → α → S) (delStep : S → S)
    (allocAfterBuckets : SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (s0 : S)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec dtorRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (hDelBuckets : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec bucketBlock
          (allocState (hashDtorFoldState dtorStep delStep s0 ns))
          allocAfterBuckets bucketsPtr (bc.toNat * 8) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemCallSpec valOff elemRep nodeBlock bucketBlock nodeSize
        allocState dtorStep delStep allocAfterBuckets bucketsPtr bc buckets ns mlf s0
        dtorStack deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_abi_ok hOffGe hOffLt hEnd hSizeLt halign8
    valOff elemRep dtorRep nodeBlock bucketBlock allocState dtorStep delStep allocAfterBuckets
    helem bucketsPtr bc buckets ns mlf s0 hMatch hCode hVen hDtorDef hDtor hDel hDelBuckets)

/-- `CxxAbiIface`-specialized `AbiCallOk` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemCxxAbiSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack) .sysv := by
  let allocState : Nat → SepProp := fun k =>
    ∃ₛ phys', ⌜physAvail + k * Mallocng.Pure.freePhysRefund nodeSize ≤ phys'⌝ ∗
      cxx.Heap phys' slotsAvail
  let allocAfterB : SepProp :=
    ∃ₛ phys',
      ⌜physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize +
        Mallocng.Pure.freePhysRefund (bc.toNat * 8) ≤ phys'⌝ ∗
      cxx.Heap phys' slotsAvail
  have hDtor' : ∀ (p : BitVec 64) (v : α) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec dtorRep dtorSize (allocState k) (allocState k) p v dtorStack) :=
    fun p v k => fnSpecAt_hashElemDtor_of_cxxAbi_exists cxx (pl.symAddr dtorSym) dtorRep dtorSize
      p v physAvail (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail dtorStack
      (Nat.le_add_right _ _) (hDtor p v)
  have hDel' : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block (allocState k) (allocState (k + 1))
          p nodeSize cxx.deleteStackNeed) := by
    intro p k
    have hstep : physAvail + k * Mallocng.Pure.freePhysRefund nodeSize +
        Mallocng.Pure.freePhysRefund nodeSize =
        physAvail + (k + 1) * Mallocng.Pure.freePhysRefund nodeSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    simpa only [allocState, hstep] using
      fnSpecAt_hashDeleteSized_of_cxxAbi_exists cxx hCxx p nodeSize
        (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hDelB' : bc ≠ 0#64 →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block
          (allocState (hashDtorFoldState (fun k _ => k) (fun k => k + 1) 0 ns))
          allocAfterB bucketsPtr (bc.toNat * 8) cxx.deleteStackNeed) := by
    intro _
    simpa only [allocState, allocAfterB, hashDtorFoldState_succ, Nat.zero_add] using
      fnSpecAt_hashDeleteSized_of_cxxAbi_exists cxx hCxx bucketsPtr (bc.toNat * 8)
        (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hOk := libcxx_hashTable_dtor_elem_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt halign8
    valOff elemRep dtorRep cxx.Block cxx.Block allocState (fun k _ => k) (fun k => k + 1)
    allocAfterB helem bucketsPtr bc buckets ns mlf 0 hMatch hCode hVenLive hDtorDef hDtor' hDel'
    hDelB'
  refine hOk.conseq
    (hneed := by
      dsimp only [hashTableDtorElemSpec, hashTableDtorElemCallSpec,
        hashTableDtorElemCxxAbiSpec, hashTableDtorElemCxxAbiCallSpec,
        CallSpec.fn1_void, CallSpec.toAbiSpec, CallSig.c]
      exact Nat.le_refl _) ?_ ?_
  · intro rb
    rw [hashTableDtorElemCxxAbiSpec, hashTableDtorElemCxxAbiCallSpec,
      hashTableDtorElemSpec, hashTableDtorElemCallSpec,
      callSpec_fn1_void_pre, callSpec_fn1_void_pre]
    simp only [allocState, Nat.zero_mul, Nat.add_zero]
    ipm enter as [hTbl, hH]
    ipm frame [hTbl]
    ipm goal exists physAvail
    ipm frame!
  · intro rb rb'
    rw [hashTableDtorElemCxxAbiSpec, hashTableDtorElemCxxAbiCallSpec,
      hashTableDtorElemSpec, hashTableDtorElemCallSpec,
      callSpec_fn1_void_post, callSpec_fn1_void_post, hashDtorFoldState_succ, Nat.zero_add]
    by_cases hbc0 : bc = 0#64
    · simp only [hbc0, ↓reduceIte, allocState, Nat.add_zero]
      exact Entails.rfl
    · simp only [hbc0, ↓reduceIte, allocAfterB]
      exact Entails.rfl

/-- `CxxAbiIface`-specialized `FnSpecAt` for non-trivial element `~__hash_table()` over
    `CxxHashTableRawAt` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemCxxAbiCallSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe hOffLt
    hEnd hSizeLt halign8 valOff elemRep dtorRep helem bucketsPtr bc buckets ns mlf physAvail
    slotsAvail hMatch hCode hVenLive hDtorDef hDtor)

/-- Full-`AtomVeneersLoaded` `CxxAbiIface`-specialized `AbiCallOk` for non-trivial element
    `~__hash_table()` over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_elem_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemCxxAbiSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack) .sysv :=
  libcxx_hashTable_dtor_elem_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe hOffLt hEnd hSizeLt halign8
    valOff elemRep dtorRep helem bucketsPtr bc buckets ns mlf physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDtorElem_liveVeneers_of_atomVeneersLoaded) hDtorDef hDtor

/-- Full-`AtomVeneersLoaded` `CxxAbiIface`-specialized `FnSpecAt` for non-trivial element
    `~__hash_table()` over `CxxHashTableRawAt`. -/
theorem libcxx_hashTable_dtor_elem_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemCxxAbiCallSpec cxx valOff elemRep nodeSize
        bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_cxxAbi_abi_ok cxx hCxx hOffGe hOffLt hEnd
    hSizeLt halign8 valOff elemRep dtorRep helem bucketsPtr bc buckets ns mlf physAvail slotsAvail
    hMatch hCode hVen hDtorDef hDtor)

/-- High-level `CxxHashTableAt` + `CxxAbiIface` `AbiCallOk` for non-trivial element
    `~__hash_table()` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_table_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemTableCxxAbiSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail
        dtorStack) .sysv := by
  intro rb cap hsp hcap
  rw [hashTableDtorElemTableCxxAbiSpec, hashTableDtorElemTableCxxAbiCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  refine Reaches.mono_pre (P' :=
    ∃ₛ bucketsPtr : BitVec 64, ∃ₛ bc : BitVec 64, ∃ₛ buckets : List (BitVec 64),
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (hashTableDtorElemCxxAbiSpec cxx valOff elemRep nodeSize
          bucketsPtr bc buckets ns mlf physAvail slotsAvail dtorStack).pre rb)
    (by
      ipm enter as [hC, hR, hSb, [hTbl, hH]]
      ipm have ⟨bp, ⟨bc, ⟨bs, hRaw⟩⟩⟩ consuming hTbl by
        cxxHashTableAt_to_raw valOff elemRep (fun p => cxx.Block p nodeSize) cxx.Block rb.x0 ns mlf
      ipm goal exists bp
      ipm goal exists bc
      ipm goal exists bs
      rw [hashTableDtorElemCxxAbiSpec, hashTableDtorElemCxxAbiCallSpec, callSpec_fn1_void_pre]
      ipm frame!) ?_
  refine Reaches.exists_left fun bp => Reaches.exists_left fun bc => Reaches.exists_left fun bs => ?_
  have hOk := libcxx_hashTable_dtor_elem_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe hOffLt hEnd
    hSizeLt halign8 valOff elemRep dtorRep helem bp bc bs ns mlf physAvail slotsAvail
    hMatch hCode hVenLive hDtorDef hDtor rb cap hsp hcap
  refine Reaches.mono_post ?_ hOk
  intro pc'
  simp only [hashTableDtorElemCxxAbiSpec, hashTableDtorElemCxxAbiCallSpec, callSpec_fn1_void_post]
  ipm enter as [pure hpc, ⟨rb', [pure hcs, hR, hSb, [hObj, ⟨phys', [pure hphys, hH]⟩]]⟩]
  ipm goal split; · ipm goal pure; exact hpc
  ipm goal exists rb'
  ipm goal split; · ipm goal pure; exact hcs
  ipm frame [hR, hSb, hObj]
  ipm goal exists phys'
  ipm goal split; · ipm goal pure; omega
  ipm goal exact hH

/-- High-level `CxxHashTableAt` + `CxxAbiIface` `FnSpecAt` for non-trivial element
    `~__hash_table()` (live-site veneers). -/
theorem libcxx_hashTable_dtor_elem_table_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDtorElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemTableCxxAbiCallSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail
        dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_table_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe
    hOffLt hEnd hSizeLt halign8 valOff elemRep dtorRep helem ns mlf physAvail slotsAvail hMatch
    hCode hVenLive hDtorDef hDtor)

/-- Full-`AtomVeneersLoaded` high-level `CxxHashTableAt` + `CxxAbiIface` `AbiCallOk` for
    non-trivial element `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_elem_table_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDtorElemTableCxxAbiSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail
        dtorStack) .sysv :=
  libcxx_hashTable_dtor_elem_table_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe hOffLt hEnd hSizeLt
    halign8 valOff elemRep dtorRep helem ns mlf physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDtorElem_liveVeneers_of_atomVeneersLoaded) hDtorDef hDtor

/-- Full-`AtomVeneersLoaded` high-level `CxxHashTableAt` + `CxxAbiIface` `FnSpecAt` for
    non-trivial element `~__hash_table()`. -/
theorem libcxx_hashTable_dtor_elem_table_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (valOff : BitVec 64) (elemRep dtorRep : BitVec 64 → α → SepProp)
    (helem : ∀ p v, p ≠ 0#64 →
      elemRep (p + valOff) v ⊢ |==> (dtorRep (p + BitVec.ofNat 64 dtorOff) v ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize))))
    (ns : List (CxxHashEntry α)) (mlf : BitVec 32) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx dtorRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDtorElemTableCxxAbiCallSpec cxx valOff elemRep nodeSize ns mlf physAvail slotsAvail
        dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_dtor_elem_table_cxxAbi_abi_ok cxx hCxx hOffGe hOffLt hEnd
    hSizeLt halign8 valOff elemRep dtorRep helem ns mlf physAvail slotsAvail hMatch hCode hVen
    hDtorDef hDtor)

end

end VerifiedLibraries.Libcxx.Hash
